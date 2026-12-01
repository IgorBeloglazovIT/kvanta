
"""
Естественный русский ввод для «Кванты».

normalize(запрос) переводит русские слова в математическую запись,
не трогая команды (реши, производная, интеграл, предел, график…),
которые дальше разбирает engine.py.

    «икс в квадрате минус пять икс плюс шесть равно нулю»  →  «x^2 -5 x +6 = 0»
    «синус пи на шесть»                                    →  «sin (pi/6)»
    «корень из восьми»                                     →  «sqrt 8»
    «Нл(икс) + тнг икс»                                    →  «ln(x) + tan x»
"""
import re





def _forms_at(base):
    """«пятнадцать» → пятнадцать, пятнадцати, пятнадцатью."""
    return [base, base[:-1] + 'и', base[:-1] + 'ью']


NUM_WORDS = {}


def _add(value, place, *words):
    for w in words:
        NUM_WORDS[w] = (value, place)


_add(0, 1, 'ноль', 'нуль', 'нуля', 'нулю', 'нулем', 'нуле')
_add(1, 1, 'один', 'одна', 'одно', 'одного', 'одной', 'одному', 'одним', 'одном', 'одну',
     'единица', 'единицы', 'единице', 'единицу', 'единицей')
_add(2, 1, 'два', 'две', 'двух', 'двум', 'двумя', 'двойка', 'двойки')
_add(3, 1, 'три', 'трех', 'трем', 'тремя', 'тройка', 'тройки')
_add(4, 1, 'четыре', 'четырех', 'четырем', 'четырьмя')
_add(5, 1, 'пять', 'пяти', 'пятью')
_add(6, 1, 'шесть', 'шести', 'шестью')
_add(7, 1, 'семь', 'семи', 'семью')
_add(8, 1, 'восемь', 'восьми', 'восемью', 'восьмью')
_add(9, 1, 'девять', 'девяти', 'девятью')
for v, w in [(10, 'десять'), (11, 'одиннадцать'), (12, 'двенадцать'), (13, 'тринадцать'),
             (14, 'четырнадцать'), (15, 'пятнадцать'), (16, 'шестнадцать'),
             (17, 'семнадцать'), (18, 'восемнадцать'), (19, 'девятнадцать')]:
    _add(v, 1, *_forms_at(w))
_add(20, 10, *_forms_at('двадцать'))
_add(30, 10, *_forms_at('тридцать'))
_add(40, 10, 'сорок', 'сорока')
_add(50, 10, 'пятьдесят', 'пятидесяти', 'пятьюдесятью')
_add(60, 10, 'шестьдесят', 'шестидесяти', 'шестьюдесятью')
_add(70, 10, 'семьдесят', 'семидесяти', 'семьюдесятью')
_add(80, 10, 'восемьдесят', 'восьмидесяти', 'восемьюдесятью')
_add(90, 10, 'девяносто', 'девяноста')
_add(100, 100, 'сто', 'ста', 'сотня', 'сотни')
_add(200, 100, 'двести', 'двухсот', 'двумстам', 'двумястами', 'двухстах')
_add(300, 100, 'триста', 'трехсот', 'тремстам', 'тремястами', 'трехстах')
_add(400, 100, 'четыреста', 'четырехсот', 'четыремстам', 'четырьмястами', 'четырехстах')
for v, base in [(500, 'пят'), (600, 'шест'), (700, 'сем'), (800, 'восем'), (900, 'девят')]:
    gen = ('восьм' if v == 800 else base) + 'исот'
    _add(v, 100, base + 'ьсот', gen, gen[:-3] + 'стам', base + 'ьюстами', gen[:-3] + 'стах')

SCALES = {}
for w in ('тысяча', 'тысячи', 'тысяч', 'тысяче', 'тысячу', 'тысячей', 'тысячам', 'тысячами'):
    SCALES[w] = 1000
for w in ('миллион', 'миллиона', 'миллионов', 'миллиону', 'миллионом', 'миллионами'):
    SCALES[w] = 10 ** 6
for w in ('миллиард', 'миллиарда', 'миллиардов', 'миллиарду', 'миллиардом'):
    SCALES[w] = 10 ** 9


DENOM = {}
for v, stem in [(2, 'втор'), (3, 'трет'), (4, 'четверт'), (5, 'пят'), (6, 'шест'), (7, 'седьм'),
                (8, 'восьм'), (9, 'девят'), (10, 'десят'), (100, 'сот'), (1000, 'тысячн')]:
    ends = ['ая', 'ых', 'ые', 'ой', 'ую'] if v != 3 else ['ья', 'ьих', 'ьи', 'ьей', 'ью']
    for e in ends:
        DENOM[stem + e] = v
WHOLE = {'целая', 'целых', 'целые', 'целой', 'целую'}
FRACT_WORDS = {'половина': '(1/2)', 'половину': '(1/2)', 'половины': '(1/2)',
               'треть': '(1/3)', 'трети': '(1/3)', 'четверть': '(1/4)', 'четверти': '(1/4)'}


ORD = {}
for v, stems in [(2, ['втор']), (3, ['трет']), (4, ['четверт']), (5, ['пят']), (6, ['шест']),
                 (7, ['седьм']), (8, ['восьм']), (9, ['девят']), (10, ['десят'])]:
    for st in stems:
        ends = (['ья', 'ьей', 'ьего', 'ий', 'ью', 'ьем'] if v == 3 else
                ['ая', 'ой', 'ого', 'ую', 'ом'])
        for e in ends:
            ORD[st + e] = v





def _decl(stem, ends=('', 'а', 'у', 'ом', 'е')):
    return {stem + e for e in ends}



FUNCS = {}
for name, words in [
    ('asin', _decl('арксинус') | {'арксин'}),
    ('acos', _decl('арккосинус') | {'арккос'}),
    ('acot', _decl('арккотангенс') | {'аркктнг', 'арккотг', 'арcctg'}),
    ('atan', _decl('арктангенс') | {'арктнг', 'арктг'}),
    ('sinh', {'гпсин', 'шинус'}),
    ('cosh', {'гпкос'}),
    ('tanh', {'гптнг'}),
    ('sin', _decl('синус') | {'син'}),
    ('cos', _decl('косинус') | {'кос'}),
    ('cot', _decl('котангенс') | {'ктнг', 'ктг', 'котг'}),
    ('tan', _decl('тангенс') | {'тнг', 'тг'}),
    ('exp', _decl('экспонент', ('а', 'ы', 'е', 'у', 'ой')) | {'эксп'}),
    ('ln', {'нл'}),
    ('lg', {'лг'}),
    ('log', {'лог'}),
    ('sqrt', {'кор'}),
    ('Abs', _decl('модул', ('ь', 'я', 'ю', 'ем', 'е'))),
]:
    for w in words:
        FUNCS[w] = name

LOG_WORDS = _decl('логарифм')
ROOT_WORDS = _decl('кор', ('ень', 'ня', 'ню', 'нем', 'не'))
NATURAL = _decl('натуральн', ('ый', 'ого', 'ому', 'ым', 'ом'))
DECIMAL = _decl('десятичн', ('ый', 'ого', 'ому', 'ым', 'ом'))
SQUARE_ADJ = _decl('квадратн', ('ый', 'ого', 'ому', 'ым', 'ом'))
CUBE_ADJ = _decl('кубическ', ('ий', 'ого', 'ому', 'им', 'ом'))
HYPER_ADJ = _decl('гиперболическ', ('ий', 'ого', 'ому', 'им', 'ом'))
POWER_WORDS = {'степени', 'степень', 'степенью'}

VARS = {}
for w in ('икс', 'икса', 'иксу', 'иксом', 'иксе', 'х'):
    VARS[w] = 'x'
for w in ('игрек', 'игрека', 'игреку', 'игреком', 'игреке'):
    VARS[w] = 'y'
for w in ('зет', 'зета', 'зэт', 'зэта'):
    VARS[w] = 'z'
for w in ('эн', 'эна'):
    VARS[w] = 'n'
VARS['тэ'] = 't'

CONSTS = {'пи': 'pi', 'е': 'e', 'бесконечность': 'oo', 'бесконечности': 'oo',
          'бесконечностью': 'oo', 'истина': '1', 'ложь': '0'}


PHRASES = [
    (({'больше', 'более'}, {'или', 'либо'}, {'равно', 'равен', 'равна', 'равняется'}), '>='),
    (({'меньше', 'менее'}, {'или', 'либо'}, {'равно', 'равен', 'равна', 'равняется'}), '<='),
    (({'не'}, {'равно', 'равен', 'равна', 'равняется'}), '!='),
    (({'не'}, {'меньше', 'менее'}), '>='),
    (({'не'}, {'больше', 'более'}), '<='),
    (({'больше', 'более'}, {'чем'}), '>'),
    (({'меньше', 'менее'}, {'чем'}), '<'),
    (({'больше', 'более'},), '>'),
    (({'меньше', 'менее'},), '<'),
    (({'равно', 'равен', 'равна', 'равняется', 'равны'},), '='),
    (({'тогда'}, {'и'}, {'только'}, {'тогда'}, {'когда'}), '<->'),
    (({'исключающее', 'исключающим'}, {'или'}), ' xor '),
    (({'штрих'}, {'шеффера'}), ' ↑ '),
    (({'стрелка'}, {'пирса'}), ' ↓ '),
    (({'эквивалентно', 'равносильно', 'эквивалентность'},), ' <-> '),
    (({'следует', 'влечет', 'импликация'},), ' -> '),
    (({'умножить', 'умножим', 'умноженное', 'умноженный', 'умножаем', 'помножить', 'помноженное'},
      {'на'}), '*'),
    (({'умножить', 'умноженное', 'помножить', 'умножение', 'times'},), '*'),
    (({'разделить', 'делить', 'деленное', 'поделить', 'поделенное', 'разделенное', 'делим'},
      {'на'}), '/'),
    (({'разделить', 'делить', 'деленное', 'поделить', 'деление'},), '/'),
    (({'плюс', 'прибавить', 'сложить'},), '+'),
    (({'в'}, {'квадрате'}), '^2'),
    (({'в'}, {'кубе'}), '^3'),
    (({'в'}, POWER_WORDS), '^'),
    (({'открыть', 'открываем', 'открывается', 'открывающая'}, {'скобку', 'скобка', 'скобки'}), ' ( '),
    (({'скобка'}, {'открывается'}), ' ( '),
    (({'закрыть', 'закрываем', 'закрывается', 'закрывающая'}, {'скобку', 'скобка', 'скобки'}), ' ) '),
    (({'скобка'}, {'закрывается'}), ' ) '),
    (({'мнимая'}, {'единица'}), 'i'),
    (({'число'}, {'пи'}), 'pi'),
    (({'число'}, {'е'}), 'e'),
]

_TOKEN = re.compile(r'[А-Яа-яЁё]+|[A-Za-z_]+\d*|\d+(?:\.\d+)?|\s+|.', re.S)
_ATOM_END = re.compile(r'[0-9A-Za-z)\]!]$')


def _is_word(t):
    return bool(t) and t[0].isalpha() and re.match(r'[А-Яа-я]', t[0]) is not None


class _Normalizer:
    def __init__(self, text):
        self.toks = _TOKEN.findall(text)
        self.low = [t.lower().replace('ё', 'е') for t in self.toks]
        self.out = []
        self.i = 0
        self.close_at_end = 0


    def words_from(self, i, n):
        """Следующие n русских слов с позиции i (разделённых только пробелами)."""
        res, j = [], i
        while len(res) < n and j < len(self.toks):
            if self.toks[j].isspace():
                j += 1
                continue
            if not _is_word(self.toks[j]):
                break
            res.append((self.low[j], j))
            j += 1
        return res

    def next_tok_index(self, j):
        while j < len(self.toks) and self.toks[j].isspace():
            j += 1
        return j

    def last_out(self):
        s = ''.join(self.out).rstrip()
        return s

    def prev_is_atom(self):
        return bool(_ATOM_END.search(self.last_out()))

    def prev_word(self):
        j = self.i - 1
        while j >= 0 and self.toks[j].isspace():
            j -= 1
        return self.low[j] if j >= 0 and _is_word(self.toks[j]) else None

    def emit(self, s):
        self.out.append(s)


    def try_number(self):
        i = self.i
        w = self.low[i]
        if w not in NUM_WORDS:
            return False
        total, cur, prev_place = 0, 0, None
        j, end = i, i
        while j < len(self.toks):
            if self.toks[j].isspace():
                j += 1
                continue
            lw = self.low[j]
            if lw in NUM_WORDS:
                v, place = NUM_WORDS[lw]
                if v == 0 and (cur or total):
                    break
                if cur and (prev_place is None or place >= prev_place):
                    break
                if cur == 0 and total and prev_place is not None and place >= prev_place:
                    break
                cur += v
                prev_place = place
                end = j
                j += 1
            elif lw in SCALES and (cur or total == 0):
                cur = max(cur, 1) * SCALES[lw]
                total += cur
                cur, prev_place = 0, SCALES[lw]
                end = j
                j += 1
            else:
                break
        value = total + cur
        self.i = end + 1

        nxt = self.words_from(self.i, 3)
        if nxt and nxt[0][0] in DENOM:
            self.emit(' (%d/%d) ' % (value, DENOM[nxt[0][0]]))
            self.i = nxt[0][1] + 1
            return True
        if nxt and nxt[0][0] in WHOLE:
            save_i, save_out = self.i, list(self.out)
            self.i = nxt[0][1] + 1
            k = self.next_tok_index(self.i)
            if k < len(self.toks) and self.low[k] in NUM_WORDS:
                self.i = k
                self.out = []
                self.try_number()
                frac = ''.join(self.out).strip()
                self.out = save_out
                m = re.match(r'^\((\d+)/(\d+)\)$', frac)
                if m:
                    self.emit(' (%d + %s/%s) ' % (value, m.group(1), m.group(2)))
                    return True
            self.i, self.out = save_i, save_out
        self.emit(' %d ' % value)
        return True


    def run(self):
        while self.i < len(self.toks):
            t, lw = self.toks[self.i], self.low[self.i]
            if not _is_word(t):
                self.emit(t)
                self.i += 1
                continue
            if self.try_phrase():
                continue
            if self.try_number():
                continue
            self.emit(t)
            self.i += 1
        s = ''.join(self.out) + ' )' * self.close_at_end
        return _post(s)

    def try_phrase(self):
        i = self.i
        lw = self.low[i]
        ws = self.words_from(i, 6)
        words = [w for w, _ in ws]

        def done(n_words, repl):
            self.emit(repl)
            self.i = ws[n_words - 1][1] + 1
            return True


        if lw in ('минус', 'вычесть', 'отнять'):
            self.emit(' -')
            self.i = self.next_tok_index(i + 1)
            return True

        if lw == 'если':
            self.close_at_end += 1
            return done(1, ' ( ')
        if lw == 'то' and self.close_at_end:
            return done(1, ' ) -> ( ')

        if words and (words[0] in SQUARE_ADJ or words[0] in CUBE_ADJ) and len(words) > 1 \
                and words[1] in ROOT_WORDS:
            fn = 'cbrt' if words[0] in CUBE_ADJ else 'sqrt'
            n = 3 if len(words) > 2 and words[2] == 'из' else 2
            return done(n, ' %s ' % fn)
        if words and words[0] in ROOT_WORDS:
            if len(words) > 2 and words[1] in ORD and words[2] in POWER_WORDS:
                n = 4 if len(words) > 3 and words[3] == 'из' else 3
                return done(n, ' root%d ' % ORD[words[1]])
            n = 2 if len(words) > 1 and words[1] == 'из' else 1
            return done(n, ' sqrt ')

        if words and words[0] in ROOT_WORDS:
            pass

        if words and (words[0] in NATURAL or words[0] in DECIMAL) and len(words) > 1 \
                and words[1] in LOG_WORDS:
            n = 3 if len(words) > 2 and words[2] == 'от' else 2
            return done(n, ' ln ' if words[0] in NATURAL else ' lg ')
        if words and words[0] in LOG_WORDS:
            if len(words) > 2 and words[1] == 'по' and words[2] == 'основанию':
                return done(1, ' log ')
            n = 2 if len(words) > 1 and words[1] == 'от' else 1
            return done(n, ' log ')

        if words and words[0] in HYPER_ADJ and len(words) > 1 and words[1] in FUNCS \
                and FUNCS[words[1]] in ('sin', 'cos', 'tan'):
            n = 3 if len(words) > 2 and words[2] == 'от' else 2
            return done(n, ' %sh ' % FUNCS[words[1]])

        if lw in FUNCS and not (FUNCS[lw] == 'Abs' and self.prev_word() == 'по'):
            fn = FUNCS[lw]
            n = 1
            if len(words) > 1 and words[1] in ('от', 'числа'):
                n = 2
            k = self.next_tok_index(ws[n - 1][1] + 1)
            glued = k == ws[n - 1][1] + 1
            return done(n, fn if (glued or self.toks[k:k + 1] == ['(']) else ' %s ' % fn)

        if lw == 'ост':
            k = self.next_tok_index(i + 1)
            return done(1, 'Mod' if self.toks[k:k + 1] == ['('] else ' % ')

        if lw == 'факториал' and self.prev_is_atom():
            return done(1, '!')

        if lw in ('квадрат', 'квадрате', 'куб', 'кубе') and re.search(r'\b(%s)\s*$' % _TRIG_NAMES, self.last_out()):
            return done(1, '^2 ' if lw.startswith('квадрат') else '^3 ')

        if lw in ('квадрат', 'куб') and self.prev_is_atom():
            return done(1, '^2' if lw == 'квадрат' else '^3')

        if lw == 'в' and len(words) > 2 and words[1] in ORD and words[2] in POWER_WORDS:
            return done(3, '^%d' % ORD[words[1]])

        if lw in ORD and len(words) > 1 and words[1] == 'порядка':
            return done(1, ' %d ' % ORD[lw])

        if lw in FRACT_WORDS:
            return done(1, ' %s ' % FRACT_WORDS[lw])

        for pats, repl in PHRASES:
            if len(words) >= len(pats) and all(words[k] in pats[k] for k in range(len(pats))):
                return done(len(pats), ' %s ' % repl.strip() if repl.strip() not in ('^2', '^3', '^')
                            else repl)
        if lw in VARS:
            return done(1, ' %s ' % VARS[lw])
        if lw in CONSTS:
            return done(1, ' %s ' % CONSTS[lw])
        return False


_TRIG = r'(?:sin|cos|tan|cot|asin|acos|atan|acot|sinh|cosh|tanh)'
_TRIG_NAMES = r'sin|cos|tan|cot|sinh|cosh|tanh|ln|lg'


def _post(s):

    s = re.sub(r'\blog\s+по\s+основанию\s+(\S+)\s+(?:от\s+)?(\S+)', r'log(\2, \1)', s)
    s = re.sub(r'\blog\s+(\S+)\s+по\s+основанию\s+(\S+)', r'log(\1, \2)', s)

    s = re.sub(r'остат\w*\s+от\s+деления\s+(.+?)\s+на\s+(.+?)\s*$', r'(\1) % (\2)', s)

    s = re.sub(r'(?<![А-Яа-яЁё])в\s+(\d+)\s*-?\s*(?:й|ой|ей|ую)?\s+степени', r'^\1', s)

    s = re.sub(r'\bsqrt\s+(\d+)\s*-?\s*(?:й|ой|ей)?\s+степени(?:\s+из)?', r'root\1', s)

    s = re.sub(r'(?<=[0-9A-Za-z)])\s+на\s+(?=[-0-9A-Za-z(])', ' / ', s)

    s = re.sub(r'\b(' + _TRIG + r')\s+(-?\s*(?:\d+\s*)?pi\s*/\s*\d+|-?\s*\d+\s*/\s*\d+)',
               lambda m: '%s(%s)' % (m.group(1), re.sub(r'\s+', '', m.group(2))), s)

    def unary(m):
        before = s_[:m.start()].rstrip()
        if before and re.search(r'[0-9A-Za-z)\]!]$', before):
            return m.group(0)
        return '-'
    s_ = s
    s = re.sub(r'-\s+(?=[0-9A-Za-z(])', unary, s_)

    s = re.sub(r'\b(sin|cos|tan|cot|sinh|cosh|tanh|ln|lg)\s+(\d*\s*(?:pi)?\s*[A-Za-z]|\d+)\s*\^\s*(\d+)',
               lambda m: '%s(%s)^%s' % (m.group(1), m.group(2).replace(' ', ''), m.group(3)), s)

    s = re.sub(r'[ \t]{2,}', ' ', s).strip()
    s = re.sub(r'\(\s+', '(', s)
    s = re.sub(r'\s+\)', ')', s)
    s = re.sub(r'\s+([\^!])', r'\1', s)
    return s


_CYR = re.compile(r'[А-Яа-яЁё]')
_LOOKALIKE = re.compile(r'(?<![А-Яа-яЁё])([хХуУ])(?![А-Яа-яЁё])')


def normalize(text):
    """Русский естественный язык и русские обозначения → математическая запись."""
    if not text or not _CYR.search(text):
        return text

    def look(m):
        ch = m.group(1).lower()
        if ch == 'у' and not re.search(r'[0-9=+\-*/^()<>]', text):
            return m.group(1)
        return 'x' if ch == 'х' else 'y'
    text = _LOOKALIKE.sub(look, text)
    return _Normalizer(text).run()






OUT_NAMES = [('arcsin', 'арксин'), ('arccos', 'арккос'), ('arctan', 'арктнг'), ('arccot', 'аркктнг'),
             ('asin', 'арксин'), ('acos', 'арккос'), ('atan', 'арктнг'), ('acot', 'аркктнг'),
             ('sinh', 'гпсин'), ('cosh', 'гпкос'), ('tanh', 'гптнг'),
             ('sin', 'син'), ('cos', 'кос'), ('tan', 'тнг'), ('cot', 'ктнг'),
             ('ln', 'Нл'), ('log', 'Лог'), ('exp', 'эксп')]
_OUT_MAP = dict(OUT_NAMES)


def rus_mathml(s):
    s = re.sub(r'<mi>(%s)</mi>' % '|'.join(n for n, _ in OUT_NAMES),
               lambda m: '<mi>%s</mi>' % _OUT_MAP[m.group(1)], s)
    s = s.replace('<mo>mod</mo>', '<mo>ост</mo>')
    return s


def rus_plain(s):
    s = re.sub(r'\b(%s)\(' % '|'.join(n for n, _ in OUT_NAMES),
               lambda m: _OUT_MAP[m.group(1)] + '(', s)
    s = re.sub(r'\bAbs\(', 'модуль(', s)
    s = re.sub(r'\bMod\(', 'ост(', s)
    return s
