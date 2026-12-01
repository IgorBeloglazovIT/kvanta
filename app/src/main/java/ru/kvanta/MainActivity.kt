package ru.kvanta

import android.annotation.SuppressLint
import android.content.ClipData
import android.content.ClipboardManager
import android.content.Context
import android.content.Intent
import android.content.pm.ActivityInfo
import android.net.Uri
import android.os.Bundle
import android.text.Editable
import android.text.TextWatcher
import android.view.KeyEvent
import android.view.View
import android.view.animation.OvershootInterpolator
import android.view.inputmethod.EditorInfo
import android.view.inputmethod.InputMethodManager
import android.webkit.JavascriptInterface
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.EditText
import android.widget.ImageButton
import android.widget.LinearLayout
import android.widget.Toast
import androidx.activity.OnBackPressedCallback
import androidx.appcompat.app.AppCompatActivity
import androidx.core.view.ViewCompat
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import androidx.core.view.WindowInsetsControllerCompat
import androidx.lifecycle.lifecycleScope
import com.chaquo.python.PyObject
import com.chaquo.python.Python
import com.chaquo.python.android.AndroidPlatform
import com.google.android.material.button.MaterialButton
import com.google.android.material.tabs.TabLayout
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import org.json.JSONArray
import org.json.JSONObject






class MainActivity : AppCompatActivity() {

    private lateinit var web: WebView
    private lateinit var input: EditText
    private lateinit var topArea: View

    private var engine: PyObject? = null
    private var pageReady = false
    private val pendingJs = mutableListOf<String>()
    private var job: Job? = null


    private val keyTabs = linkedMapOf(
        "Базовое" to listOf(
            "^" to "^", "√" to "кор(", "π" to "пи", "e" to "e", "(" to "(", ")" to ")",
            "=" to "=", "x" to "x", "y" to "y", "/" to "/", "*" to "*", "!" to "!",
            "<" to "<", ">" to ">", "∞" to "бесконечность", "ост" to " ост ", "|x|" to "модуль("
        ),
        "Функции" to listOf(
            "син" to "син(", "кос" to "кос(", "тнг" to "тнг(", "ктнг" to "ктнг(",
            "Нл" to "Нл(", "Лг" to "Лг(", "Лог" to "Лог(", "эксп" to "эксп(",
            "инт" to "инт(", "инт[ ]" to "инт[", "арксин" to "арксин(", "арккос" to "арккос(",
            "арктнг" to "арктнг(", "гпсин" to "гпсин(", "гпкос" to "гпкос("
        ),
        "Логика" to listOf(
            "и" to " и ", "или" to " или ", "не" to "не ", "xor" to " xor ",
            "→" to " -> ", "↔" to " <-> ", "↑" to " ↑ ", "↓" to " ↓ ",
            "≡" to " ≡ ", "mod" to " (mod ", "0" to "0", "1" to "1", "(" to "(", ")" to ")"
        ),
        "Матрицы" to listOf(
            "[[" to "[[", "]]" to "]]", "[" to "[", "]" to "]", "," to ", ", ";" to "; ",
            "^-1" to "^-1", "*" to "*", "det" to "определитель ", "статистика" to "статистика "
        ),
        "Лин. алгебра" to listOf(
            "[[" to "[[", "]]" to "]]", "," to ", ", ";" to "; ", "|" to " | ", "( )" to "(",
            "трмат" to "трмат(", "обрмат" to "обрмат(", "опр" to "опр(", "ранг" to "ранг(",
            "E" to "E", "X" to "X", "λ" to "λ", "i" to "i", "сопр" to "сопр(", "кор[n]" to "кор[",
            "гаусс" to "гаусс ", "крамер" to "крамер ", "фср" to "фср ", "A =" to "A = ", "B =" to "B = "
        )
    )

    @SuppressLint("SetJavaScriptEnabled")
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        WindowCompat.setDecorFitsSystemWindows(window, false)
        setContentView(R.layout.activity_main)

        val root = findViewById<LinearLayout>(R.id.root)
        ViewCompat.setOnApplyWindowInsetsListener(root) { v, insets ->
            val bars = insets.getInsets(WindowInsetsCompat.Type.systemBars())
            val ime = insets.getInsets(WindowInsetsCompat.Type.ime())
            v.setPadding(bars.left, bars.top, bars.right, maxOf(bars.bottom, ime.bottom))
            WindowInsetsCompat.CONSUMED
        }

        topArea = findViewById(R.id.topArea)
        input = findViewById(R.id.input)
        web = findViewById(R.id.web)

        web.settings.javaScriptEnabled = true
        web.settings.allowFileAccess = false
        web.setBackgroundColor(0)
        web.isVerticalScrollBarEnabled = false
        web.addJavascriptInterface(Bridge(), "Android")
        web.webViewClient = object : WebViewClient() {
            override fun onPageFinished(view: WebView?, url: String?) {
                pageReady = true
                pendingJs.forEach { web.evaluateJavascript(it, null) }
                pendingJs.clear()
            }
        }
        web.loadUrl("file:///android_asset/index.html")

        val computeBtn = findViewById<MaterialButton>(R.id.computeBtn)
        computeBtn.setOnClickListener { bounce(it); compute() }
        input.setOnEditorActionListener { _, actionId, event ->
            val enter = event?.keyCode == KeyEvent.KEYCODE_ENTER && event.action == KeyEvent.ACTION_DOWN
            if (actionId == EditorInfo.IME_ACTION_SEARCH || enter) { compute(); true } else false
        }
        val clearBtn = findViewById<ImageButton>(R.id.clearBtn)
        clearBtn.setOnClickListener { input.setText(""); input.requestFocus() }
        input.addTextChangedListener(object : TextWatcher {
            override fun beforeTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
            override fun onTextChanged(s: CharSequence?, a: Int, b: Int, c: Int) {}
            override fun afterTextChanged(s: Editable?) {
                clearBtn.visibility = if (s.isNullOrEmpty()) View.GONE else View.VISIBLE
            }
        })
        findViewById<ImageButton>(R.id.homeBtn).setOnClickListener { bounce(it); js("showHome()") }
        findViewById<View>(R.id.logo).setOnClickListener { bounce(it); js("showHome()") }

        buildTabs()


        onBackPressedDispatcher.addCallback(this, object : OnBackPressedCallback(true) {
            override fun handleOnBackPressed() {
                web.evaluateJavascript("handleBack()") { handled ->
                    if (handled != "true") {
                        isEnabled = false
                        onBackPressedDispatcher.onBackPressed()
                        isEnabled = true
                    }
                }
            }
        })

        startEngine()
    }


    private fun bounce(v: View) {
        v.animate().scaleX(0.88f).scaleY(0.88f).setDuration(70).withEndAction {
            v.animate().scaleX(1f).scaleY(1f).setDuration(260)
                .setInterpolator(OvershootInterpolator(3f)).start()
        }.start()
    }

    private fun buildTabs() {
        val tabs = findViewById<TabLayout>(R.id.tabs)
        keyTabs.keys.forEach { tabs.addTab(tabs.newTab().setText(it)) }
        tabs.addOnTabSelectedListener(object : TabLayout.OnTabSelectedListener {
            override fun onTabSelected(tab: TabLayout.Tab) = showKeys(tab.text.toString())
            override fun onTabUnselected(tab: TabLayout.Tab) {}
            override fun onTabReselected(tab: TabLayout.Tab) {}
        })
        showKeys(keyTabs.keys.first())
    }

    private fun showKeys(tab: String) {
        val bar = findViewById<LinearLayout>(R.id.symbols)
        bar.removeAllViews()
        val dp = resources.displayMetrics.density
        keyTabs[tab].orEmpty().forEachIndexed { i, (label, text) ->
            val b = MaterialButton(this)
            b.text = label
            b.isAllCaps = false
            b.textSize = 16f
            b.minWidth = (48 * dp).toInt()
            b.minimumWidth = (48 * dp).toInt()
            b.minHeight = (44 * dp).toInt()
            b.cornerRadius = (14 * dp).toInt()
            b.setPadding((12 * dp).toInt(), 0, (12 * dp).toInt(), 0)
            b.setBackgroundColor(getColor(R.color.soft))
            b.setTextColor(getColor(R.color.brand))
            b.stateListAnimator = null
            val lp = LinearLayout.LayoutParams(LinearLayout.LayoutParams.WRAP_CONTENT, (44 * dp).toInt())
            lp.marginEnd = (6 * dp).toInt()
            b.layoutParams = lp
            b.setOnClickListener { bounce(it); insertText(text) }

            b.alpha = 0f
            b.translationY = 12 * dp
            b.animate().alpha(1f).translationY(0f).setStartDelay(i * 18L).setDuration(220)
                .setInterpolator(OvershootInterpolator(1.6f)).start()
            bar.addView(b)
        }
    }

    private fun insertText(text: String) {
        val start = input.selectionStart.coerceAtLeast(0)
        val end = input.selectionEnd.coerceAtLeast(0)
        input.text?.replace(minOf(start, end), maxOf(start, end), text)
        input.requestFocus()
    }


    private fun startEngine() {
        js("showStatus('Загружаю математическое ядро…')")
        lifecycleScope.launch {
            try {
                val homeJson = withContext(Dispatchers.Default) {
                    if (!Python.isStarted()) Python.start(AndroidPlatform(applicationContext))
                    val module = Python.getInstance().getModule("engine")
                    engine = module
                    module.callAttr("warmup")
                    module.callAttr("home").toString()
                }
                js("showHome(" + JSONObject.quote(homeJson) + ")")
            } catch (e: Throwable) {
                js("showStatus(" + JSONObject.quote("Не удалось запустить ядро: ${e.message}") + ")")
            }
        }
    }

    private fun compute(query: String = input.text?.toString().orEmpty()) {
        val q = query.trim()
        if (q.isEmpty()) return
        val module = engine
        if (module == null) {
            Toast.makeText(this, R.string.engine_loading, Toast.LENGTH_SHORT).show()
            return
        }
        hideKeyboard()
        job?.cancel()
        js("showLoading(" + JSONObject.quote(q) + ")")
        job = lifecycleScope.launch {
            val result = withContext(Dispatchers.Default) {
                try {
                    module.callAttr("compute", q).toString()
                } catch (e: Throwable) {
                    errorJson("Внутренняя ошибка: ${e.message}")
                }
            }
            js("render(" + JSONObject.quote(result) + ")")
        }
    }

    private fun errorJson(msg: String): String {
        val block = JSONObject().put("t", "text").put("v", msg)
        val pod = JSONObject().put("title", "Ошибка").put("error", true).put("role", "error")
            .put("plain", msg).put("blocks", JSONArray().put(block))
        return JSONObject().put("ok", false).put("pods", JSONArray().put(pod)).toString()
    }

    private fun js(code: String) {
        if (pageReady) web.evaluateJavascript(code, null) else pendingJs.add(code)
    }

    private fun hideKeyboard() {
        val imm = getSystemService(Context.INPUT_METHOD_SERVICE) as InputMethodManager
        imm.hideSoftInputFromWindow(input.windowToken, 0)
        input.clearFocus()
    }


    private fun setFullscreen(on: Boolean) {
        topArea.visibility = if (on) View.GONE else View.VISIBLE
        val ctl = WindowInsetsControllerCompat(window, window.decorView)
        if (on) {
            hideKeyboard()
            requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_SENSOR_LANDSCAPE
            ctl.hide(WindowInsetsCompat.Type.systemBars())
            ctl.systemBarsBehavior = WindowInsetsControllerCompat.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
        } else {
            requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_UNSPECIFIED
            ctl.show(WindowInsetsCompat.Type.systemBars())
        }
    }


    inner class Bridge {
        @JavascriptInterface
        fun run(query: String) = runOnUiThread {
            input.setText(query)
            input.setSelection(query.length)
            compute(query)
        }

        @JavascriptInterface
        fun copy(text: String) = runOnUiThread {
            val cm = getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
            cm.setPrimaryClip(ClipData.newPlainText("Кванта", text))
            Toast.makeText(this@MainActivity, R.string.copied, Toast.LENGTH_SHORT).show()
        }


        @JavascriptInterface
        fun use(text: String) = runOnUiThread {
            input.setText(text)
            input.requestFocus()
            input.setSelection(text.length)
            val imm = getSystemService(Context.INPUT_METHOD_SERVICE) as InputMethodManager
            imm.showSoftInput(input, InputMethodManager.SHOW_IMPLICIT)
        }


        @JavascriptInterface
        fun replot(id: String, payload: String) {
            val module = engine ?: return
            lifecycleScope.launch {
                val json = withContext(Dispatchers.Default) {
                    try { module.callAttr("replot", payload).toString() } catch (e: Throwable) { "{}" }
                }
                js("onReplot(" + JSONObject.quote(id) + "," + JSONObject.quote(json) + ")")
            }
        }

        @JavascriptInterface
        fun fullscreen(on: Boolean) = runOnUiThread { setFullscreen(on) }


        @JavascriptInterface
        fun theory(key: String) {
            val module = engine ?: return
            lifecycleScope.launch {
                val json = withContext(Dispatchers.Default) {
                    try { module.callAttr("compute", "теория $key").toString() } catch (e: Throwable) {
                        errorJson("Не удалось открыть теорию: ${e.message}")
                    }
                }
                js("renderTheory(" + JSONObject.quote(json) + ")")
            }
        }


        @JavascriptInterface
        fun openUrl(url: String) = runOnUiThread {
            if (!url.startsWith("https://")) return@runOnUiThread
            try {
                startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(url)))
            } catch (e: Exception) {
                Toast.makeText(this@MainActivity, "Не найден браузер", Toast.LENGTH_SHORT).show()
            }
        }
    }
}
