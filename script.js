// ==========================================
// 1. МАТЕМАТИКА RSA (на чистом BigInt)
// ==========================================

function modPow(base, exp, mod) {
    let result = 1n;
    base = base % mod;
    while (exp > 0n) {
        if (exp % 2n === 1n) {
            result = (result * base) % mod;
        }
        exp = exp >> 1n;
        base = (base * base) % mod;
    }
    return result;
}

function modInverse(e, phi) {
    let [oldR, r] = [e, phi];
    let [oldS, s] = [1n, 0n];

    while (r !== 0n) {
        const quotient = oldR / r;
        [oldR, r] = [r, oldR - quotient * r];
        [oldS, s] = [s, oldS - quotient * s];
    }

    if (oldR !== 1n) {
        throw new Error("Числа e и φ(n) не взаимно простые! Выберите другое e.");
    }

    return oldS < 0n ? oldS + phi : oldS;
}

function isProbablePrime(n, k = 12) {
    if (n === 2n || n === 3n) return true;
    if (n < 2n || n % 2n === 0n) return false;

    let r = 0n;
    let d = n - 1n;
    while (d % 2n === 0n) {
        d >>= 1n;
        r += 1n;
    }

    for (let i = 0; i < k; i++) {
        const a = 2n + BigInt(Math.floor(Math.random() * 1000000)) % (n - 3n);
        let x = modPow(a, d, n);

        if (x === 1n || x === n - 1n) continue;

        let composite = true;
        for (let j = 0n; j < r - 1n; j++) {
            x = modPow(x, 2n, n);
            if (x === n - 1n) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

function generatePrime(bits = 32) {
    const byteLength = Math.ceil(bits / 8);
    const randomBytes = new Uint8Array(byteLength);

    while (true) {
        crypto.getRandomValues(randomBytes);
        const hex = "0x" + Array.from(randomBytes).map(b => b.toString(16).padStart(2, "0")).join("");
        let candidate = BigInt(hex);
        candidate |= (1n << BigInt(bits - 1)) | 1n;

        if (isProbablePrime(candidate)) {
            return candidate;
        }
    }
}

function buildKeysFromParams(p, q, e) {
    if (!isProbablePrime(p)) throw new Error("Число p не является простым!");
    if (!isProbablePrime(q)) throw new Error("Число q не является простым!");
    if (p === q) throw new Error("Числа p и q должны быть разными!");

    const n = p * q;
    const phi = (p - 1n) * (q - 1n);

    if (e <= 1n || e >= phi) {
        throw new Error("Экспонента e должна быть больше 1 и меньше φ(n)!");
    }

    const d = modInverse(e, phi);

    return {
        p,
        q,
        e,
        d,
        n,
        publicKey: `${e.toString()}:${n.toString()}`,
        privateKey: `${d.toString()}:${n.toString()}`
    };
}

function generateRSAKeys(bits = 32) {
    const e = 65537n;
    let p, q, phi;

    do {
        p = generatePrime(bits);
        q = generatePrime(bits);
        phi = (p - 1n) * (q - 1n);
    } while (p === q || phi % e === 0n);

    return buildKeysFromParams(p, q, e);
}

function parseKey(keyStr) {
    const parts = keyStr.trim().split(":");
    if (parts.length !== 2 || !parts[0] || !parts[1]) {
        throw new Error("Неверный формат ключа! Ожидается запись вида число:число (например, 7:33)");
    }
    try {
        return {
            exp: BigInt(parts[0].trim()),
            mod: BigInt(parts[1].trim())
        };
    } catch {
        throw new Error("Ключ должен состоять только из целых чисел, разделённых двоеточием!");
    }
}

// ==========================================
// 2. СОСТОЯНИЕ АЛФАВИТА И СДВИГОВ
// ==========================================

let currentEncodingMode = "utf8"; // "utf8" | "custom"
let currentShiftMode = "none";    // "none" | "prev-plain" | "prev-cipher"
let customCharToCode = new Map();
let customCodeToChar = new Map();
let fileLoaded = false;

function buildAlphabetFromString(charsStr, startIndex) {
    if (!charsStr) {
        throw new Error("Строка символов алфавита не может быть пустой!");
    }
    const charToCode = new Map();
    const codeToChar = new Map();
    const symbols = Array.from(charsStr);

    for (let i = 0; i < symbols.length; i++) {
        const ch = symbols[i];
        const code = BigInt(startIndex + i);
        if (charToCode.has(ch)) {
            throw new Error(`Символ "${ch}" повторяется в алфавите!`);
        }
        charToCode.set(ch, code);
        codeToChar.set(code.toString(), ch);
    }

    customCharToCode = charToCode;
    customCodeToChar = codeToChar;
}

function parseAlphabetFileContent(text) {
    const lines = text.replace(/\r\n/g, "\n").split("\n");
    if (lines.length < 2) {
        throw new Error("Файл должен содержать минимум 2 строки: символы и их коды!");
    }

    const symbols = Array.from(lines[0]);
    const codesRaw = lines[1].trim().split(/\s+/).filter(Boolean);

    if (symbols.length === 0) {
        throw new Error("Первая строка файла (символы) пустая!");
    }
    if (symbols.length !== codesRaw.length) {
        throw new Error(`Количество символов (${symbols.length}) не совпадает с количеством кодов (${codesRaw.length})!`);
    }

    const charToCode = new Map();
    const codeToChar = new Map();

    for (let i = 0; i < symbols.length; i++) {
        const ch = symbols[i];
        let code;
        try {
            code = BigInt(codesRaw[i]);
        } catch {
            throw new Error(`Некорректный числовой код "${codesRaw[i]}" для символа "${ch}"`);
        }

        if (code < 0n) {
            throw new Error("Коды символов не могут быть отрицательными!");
        }
        if (charToCode.has(ch)) {
            throw new Error(`Символ "${ch}" дублируется в файле!`);
        }
        if (codeToChar.has(code.toString())) {
            throw new Error(`Числовой код ${code} дублируется в файле!`);
        }

        charToCode.set(ch, code);
        codeToChar.set(code.toString(), ch);
    }

    return { charToCode, codeToChar, charsLine: lines[0] };
}

// ==========================================
// 3. ШИФРОВАНИЕ И РАСШИФРОВКА СО СДВИГАМИ
// ==========================================

function getChunkSize(n) {
    if (n <= 2n) {
        throw new Error("Модуль n должен быть больше 2!");
    }
    let size = 1;
    let capacity = n;
    while (capacity <= 255n) {
        capacity *= n;
        size++;
    }
    return size;
}

// Применение сдвига к последовательности исходных кодов (m_i < n)
function encryptPlainSequence(plainValues, e, n) {
    const cipherValues = [];
    let shift = 0n; // Для первого символа сдвиг = 0

    for (let i = 0; i < plainValues.length; i++) {
        const m = plainValues[i];
        const shiftedM = (m + shift) % n;
        const c = modPow(shiftedM, e, n);
        cipherValues.push(c);

        if (currentShiftMode === "prev-plain") {
            shift = m % n;
        } else if (currentShiftMode === "prev-cipher") {
            shift = c % n;
        } else {
            shift = 0n;
        }
    }

    return cipherValues;
}

// Обратное снятие сдвига при расшифровке
function decryptCipherSequence(cipherValues, d, n) {
    const plainValues = [];
    let shift = 0n; // Для первого символа сдвиг = 0

    for (let i = 0; i < cipherValues.length; i++) {
        const c = cipherValues[i];
        const shiftedM = modPow(c, d, n);
        // Вычитаем сдвиг по модулю n
        const m = ((shiftedM - shift) % n + n) % n;
        plainValues.push(m);

        if (currentShiftMode === "prev-plain") {
            shift = m % n;
        } else if (currentShiftMode === "prev-cipher") {
            shift = c % n;
        } else {
            shift = 0n;
        }
    }

    return plainValues;
}

function encryptText(text, publicKeyStr) {
    if (!text) throw new Error("Введите текст для шифрования!");
    const { exp: e, mod: n } = parseKey(publicKeyStr);

    const plainValues = [];

    if (currentEncodingMode === "custom") {
        for (const ch of text) {
            if (!customCharToCode.has(ch)) {
                throw new Error(`Символ "${ch}" отсутствует в выбранном алфавите (учитывается регистр)!`);
            }
            const m = customCharToCode.get(ch);
            if (m >= n) {
                throw new Error(`Код символа "${ch}" (${m}) больше или равен модулю n (${n})! Увеличьте p и q.`);
            }
            plainValues.push(m);
        }
    } else {
        const chunkSize = getChunkSize(n);
        const bytes = new TextEncoder().encode(text);

        for (const byte of bytes) {
            let value = BigInt(byte);
            const digits = new Array(chunkSize);
            for (let i = chunkSize - 1; i >= 0; i--) {
                digits[i] = value % n;
                value = value / n;
            }
            plainValues.push(...digits);
        }
    }

    const encryptedBlocks = encryptPlainSequence(plainValues, e, n);
    return encryptedBlocks.map(v => v.toString()).join(" ");
}

function decryptText(cipherText, privateKeyStr) {
    if (!cipherText.trim()) throw new Error("Введите шифротекст для расшифровки!");
    const { exp: d, mod: n } = parseKey(privateKeyStr);

    const rawBlocks = cipherText.trim().split(/\s+/);
    const cipherValues = [];

    for (const block of rawBlocks) {
        try {
            cipherValues.push(BigInt(block));
        } catch {
            throw new Error("Шифротекст должен состоять из чисел, разделённых пробелами!");
        }
    }

    const plainValues = decryptCipherSequence(cipherValues, d, n);

    if (currentEncodingMode === "custom") {
        let resultChars = "";
        for (const m of plainValues) {
            const ch = customCodeToChar.get(m.toString());
            if (ch === undefined) {
                throw new Error(`Расшифрованный код ${m} не найден в таблице алфавита (проверьте выбранный режим сдвига)!`);
            }
            resultChars += ch;
        }
        return resultChars;
    }

    const chunkSize = getChunkSize(n);
    if (plainValues.length % chunkSize !== 0) {
        throw new Error("Некорректная длина шифротекста для данного ключа!");
    }

    const bytes = [];
    for (let i = 0; i < plainValues.length; i += chunkSize) {
        let value = 0n;
        for (let j = 0; j < chunkSize; j++) {
            value = value * n + plainValues[i + j];
        }
        if (value > 255n) {
            throw new Error("Ошибка расшифровки: проверьте ключ или выбранный режим сдвига!");
        }
        bytes.push(Number(value));
    }

    return new TextDecoder().decode(new Uint8Array(bytes));
}

// ==========================================
// 4. РАБОТА С ИНТЕРФЕЙСОМ (DOM)
// ==========================================

const publicKeyInput = document.getElementById("public-key");
const privateKeyInput = document.getElementById("private-key");
const generateKeysBtn = document.getElementById("generate-keys-btn");

const plainTextInput = document.getElementById("plain-text");
const encryptBtn = document.getElementById("encrypt-btn");
const cipherOutput = document.getElementById("cipher-output");

const cipherInput = document.getElementById("cipher-input");
const decryptBtn = document.getElementById("decrypt-btn");
const decryptedOutput = document.getElementById("decrypted-output");

const advancedModal = document.getElementById("advanced-modal");
const openAdvancedBtn = document.getElementById("open-advanced-btn");
const closeAdvancedBtn = document.getElementById("close-advanced-btn");
const applyParamsBtn = document.getElementById("apply-params-btn");
const paramPInput = document.getElementById("param-p");
const paramQInput = document.getElementById("param-q");
const paramEInput = document.getElementById("param-e");

const alphabetModal = document.getElementById("alphabet-modal");
const openAlphabetBtn = document.getElementById("open-alphabet-btn");
const closeAlphabetBtn = document.getElementById("close-alphabet-btn");
const applyAlphabetBtn = document.getElementById("apply-alphabet-btn");
const encodingModeSelect = document.getElementById("encoding-mode");
const customAlphabetSettings = document.getElementById("custom-alphabet-settings");
const alphabetCharsInput = document.getElementById("alphabet-chars");
const alphabetStartSelect = document.getElementById("alphabet-start");
const alphabetFileInput = document.getElementById("alphabet-file");
const fileInfoText = document.getElementById("file-info");
const encodingStatus = document.getElementById("encoding-status");

const shiftMenuBtn = document.getElementById("shift-menu-btn");
const shiftDropdownMenu = document.getElementById("shift-dropdown-menu");

const SHIFT_LABELS = {
    "none": "Без сдвига",
    "prev-plain": "По коду предыдущего",
    "prev-cipher": "По шифру предыдущего"
};

function updateKeyFields(keys) {
    publicKeyInput.value = keys.publicKey;
    privateKeyInput.value = keys.privateKey;
    paramPInput.value = keys.p.toString();
    paramQInput.value = keys.q.toString();
    paramEInput.value = keys.e.toString();
}

function toggleCustomSettingsVisibility() {
    customAlphabetSettings.style.display =
        encodingModeSelect.value === "custom" ? "block" : "none";
}

window.addEventListener("DOMContentLoaded", () => {
    const initialKeys = generateRSAKeys(32);
    updateKeyFields(initialKeys);
    buildAlphabetFromString(alphabetCharsInput.value, Number(alphabetStartSelect.value));
    toggleCustomSettingsVisibility();
});

generateKeysBtn.addEventListener("click", () => {
    const newKeys = generateRSAKeys(32);
    updateKeyFields(newKeys);
});

encryptBtn.addEventListener("click", () => {
    try {
        cipherOutput.value = encryptText(plainTextInput.value, publicKeyInput.value);
    } catch (err) {
        alert(err.message);
    }
});

decryptBtn.addEventListener("click", () => {
    try {
        decryptedOutput.value = decryptText(cipherInput.value, privateKeyInput.value);
    } catch (err) {
        alert(err.message);
    }
});

// Выпадающее меню сдвигов
shiftMenuBtn.addEventListener("click", (e) => {
    e.stopPropagation();
    shiftDropdownMenu.classList.toggle("open");
});

shiftDropdownMenu.querySelectorAll("button").forEach(btn => {
    btn.addEventListener("click", () => {
        currentShiftMode = btn.dataset.shift;
        shiftMenuBtn.textContent = `Режим сдвига: ${SHIFT_LABELS[currentShiftMode]} ▾`;
        shiftDropdownMenu.classList.remove("open");
    });
});

document.addEventListener("click", () => {
    shiftDropdownMenu.classList.remove("open");
});

// Окно p, q, e
openAdvancedBtn.addEventListener("click", () => advancedModal.showModal());
closeAdvancedBtn.addEventListener("click", () => advancedModal.close());

applyParamsBtn.addEventListener("click", () => {
    try {
        const p = BigInt(paramPInput.value.trim());
        const q = BigInt(paramQInput.value.trim());
        const e = BigInt(paramEInput.value.trim());

        const customKeys = buildKeysFromParams(p, q, e);
        updateKeyFields(customKeys);
        advancedModal.close();
    } catch (err) {
        alert("Ошибка в параметрах: " + err.message);
    }
});

// Окно настроек алфавита
openAlphabetBtn.addEventListener("click", () => {
    encodingModeSelect.value = currentEncodingMode;
    toggleCustomSettingsVisibility();
    alphabetModal.showModal();
});

closeAlphabetBtn.addEventListener("click", () => {
    alphabetModal.close();
});

encodingModeSelect.addEventListener("change", toggleCustomSettingsVisibility);

alphabetCharsInput.addEventListener("input", () => {
    fileLoaded = false;
    alphabetFileInput.value = "";
    fileInfoText.textContent = "1-я строка: символы подряд; 2-я строка: коды через пробел";
});

alphabetStartSelect.addEventListener("change", () => {
    fileLoaded = false;
    alphabetFileInput.value = "";
    fileInfoText.textContent = "1-я строка: символы подряд; 2-я строка: коды через пробел";
});

alphabetFileInput.addEventListener("change", (event) => {
    const file = event.target.files[0];
    if (!file) return;

    const reader = new FileReader();
    reader.onload = (e) => {
        try {
            const parsed = parseAlphabetFileContent(e.target.result);
            customCharToCode = parsed.charToCode;
            customCodeToChar = parsed.codeToChar;
            alphabetCharsInput.value = parsed.charsLine;
            fileLoaded = true;
            fileInfoText.textContent = `Загружено символов из файла: ${parsed.charToCode.size}`;
        } catch (err) {
            fileLoaded = false;
            alphabetFileInput.value = "";
            alert("Ошибка чтения файла алфавита: " + err.message);
        }
    };
    reader.readAsText(file, "UTF-8");
});

applyAlphabetBtn.addEventListener("click", () => {
    try {
        const selectedMode = encodingModeSelect.value;

        if (selectedMode === "custom") {
            if (!fileLoaded) {
                buildAlphabetFromString(
                    alphabetCharsInput.value,
                    Number(alphabetStartSelect.value)
                );
            }
            currentEncodingMode = "custom";
            const sourceLabel = fileLoaded ? "из файла" : `с ${alphabetStartSelect.value}`;
            encodingStatus.textContent = `Режим кодирования: Учебный алфавит (${customCharToCode.size} симв., ${sourceLabel})`;
        } else {
            currentEncodingMode = "utf8";
            encodingStatus.textContent = "Режим кодирования: Стандартный (UTF-8)";
        }

        alphabetModal.close();
    } catch (err) {
        alert("Ошибка настройки алфавита: " + err.message);
    }
});
