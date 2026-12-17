// Fastest Bulk IBAN Checksum Validator in Node (make.fun program/v1).
//
// One pass over the input bytes. For each line: spaces are skipped and
// letters are upper-cased as bytes arrive; the first two stripped
// characters must be ASCII letters (else the answer is XX INVALID), the
// next two must be digits, and the tail must be alphanumeric. The
// mod-97 running value accumulates over the tail first (a digit appends
// one decimal digit, a letter appends its two-digit value 10..35), then
// the first four characters are appended at the end, which is exactly
// the IBAN rearrangement. The running value is reduced mod 97 only when
// it passes a million, so the expensive remainder operation is rare and
// every intermediate product stays a small exact integer.
//
// A line that is already known to be invalid (bad leading characters, a
// letter among the check digits, a stray character, or more than 34
// stripped characters) is abandoned at once and the scan jumps straight
// to its line feed, so junk lines cost almost nothing.
//
// Every scan for the end of a line stops at a line feed, so the inner
// loops need no end-of-buffer checks: the input as specified ends with
// a line feed and is scanned in place, and only an input without that
// final line feed is copied into a buffer carrying one extra line feed
// past the end as a sentinel. The outer loop still stops at the real
// end, so the sentinel never produces an extra answer. Tail bytes are
// classified through two 256-entry tables (multiplier and added value),
// so the hot loop is one lookup and one multiply-add per character
// instead of a chain of range tests.

import { readdirSync, readFileSync, writeFileSync } from 'node:fs';

// The one input file is <id>.in; prefer that name over whatever a
// directory listing happens to return first.
const files = readdirSync('/input');
const name = files.find((f) => f.endsWith('.in')) ?? files[0];
const raw = readFileSync('/input/' + name);
const n = raw.length;
// Scan in place when the file ends with a line feed (as specified);
// otherwise copy it and append a sentinel line feed, so the inner
// loops still always stop at one.
let buf = raw;
if (n === 0 || raw[n - 1] !== 10) {
  buf = Buffer.allocUnsafe(n + 1);
  buf.set(raw);
  buf[n] = 10;
}

// Tail classification: MUL[c] is 10 for a digit (append one decimal
// digit, ADD[c] is its value), 100 for a letter (append its two-digit
// value 10..35), and 0 for anything else (space, line feed, or junk).
const MUL = new Uint8Array(256);
const ADD = new Uint8Array(256);
for (let d = 48; d <= 57; d++) { MUL[d] = 10; ADD[d] = d - 48; }
for (let d = 0; d < 26; d++) {
  MUL[65 + d] = 100; ADD[65 + d] = d + 10; // A-Z
  MUL[97 + d] = 100; ADD[97 + d] = d + 10; // a-z
}

// Answers are 9 bytes ("GB VALID\n") or 11 bytes ("GB INVALID\n").
// Start with room for roughly one answer per two input bytes and double
// when a test of mostly empty lines needs more. The buffer is
// uninitialised because every byte up to the final length is written.
let out = Buffer.allocUnsafe(Math.max(65536, n >> 1));
let o = 0;
let i = 0;

while (i < n) {
  if (o + 11 > out.length) {
    const bigger = Buffer.allocUnsafe(out.length * 2);
    bigger.set(out.subarray(0, o)); // only the bytes written so far
    out = bigger;
  }

  // Answer defaults to XX INVALID; parsing overwrites these.
  let cc1 = 88; // 'X'
  let cc2 = 88;
  let valid = 0;

  parse: {
    // First stripped character: skip spaces, stop at the line feed.
    let c;
    for (;;) {
      c = buf[i++];
      if (c !== 32) break;
    }
    if (c === 10) break parse; // empty or spaces-only line
    // (c | 32) folds A-Z onto a-z; only ASCII letters land in 97..122,
    // so digits, punctuation and non-ASCII bytes are all rejected here.
    if ((c | 32) < 97 || (c | 32) > 122) {
      i = buf.indexOf(10, i) + 1;
      break parse;
    }
    const first = c & 223; // upper-case letter

    // Second stripped character, same rules. cc1/cc2 are only set once
    // both leading letters are known good; until then the answer is XX.
    for (;;) {
      c = buf[i++];
      if (c !== 32) break;
    }
    if (c === 10) break parse; // one letter alone: still XX
    if ((c | 32) < 97 || (c | 32) > 122) {
      i = buf.indexOf(10, i) + 1;
      break parse;
    }
    cc1 = first;
    cc2 = c & 223;

    // The two check digits. From here on the answer carries cc1/cc2.
    let check = 0;
    for (let k = 0; k < 2; k++) {
      for (;;) {
        c = buf[i++];
        if (c !== 32) break;
      }
      if (c === 10) break parse; // line ended inside the head
      if (c < 48 || c > 57) {
        i = buf.indexOf(10, i) + 1;
        break parse;
      }
      check = check * 10 + (c - 48);
    }

    // Tail: alphanumeric characters feed the running mod-97 value.
    // The stripped length is not counted per character; it is derived
    // at the end from the bytes consumed minus the spaces skipped.
    // The overlong check rides along with the rare mod-97 reduction:
    // a line past 34 stripped characters (30 in the tail) is abandoned
    // at the next reduction, and the final length test below catches
    // any that end before one.
    const tailStart = i;
    let spaces = 0;
    let v = 0;
    for (;;) {
      c = buf[i++];
      const m = MUL[c];
      if (m !== 0) {
        v = v * m + ADD[c];
        if (v > 1000000) {
          v %= 97;
          if (i - tailStart - spaces > 30) {
            i = buf.indexOf(10, i) + 1;
            break parse;
          }
        }
      } else if (c === 32) {
        ++spaces;
      } else if (c === 10) {
        break;
      } else {
        // Punctuation or a non-ASCII byte: invalid, skip the rest.
        i = buf.indexOf(10, i) + 1;
        break parse;
      }
    }

    // Length 15..34 (i - 1 excludes the line feed just consumed), then
    // append the first four characters (the two letters as 10..35,
    // then the check digits) and test mod 97 == 1.
    const pos = 4 + (i - 1 - tailStart - spaces);
    if (pos >= 15 && pos <= 34) {
      v %= 97;
      v = v * 100 + (cc1 - 55);
      v = v * 100 + (cc2 - 55);
      v = v * 100 + check;
      if (v % 97 === 1) valid = 1;
    }
  }

  out[o] = cc1;
  out[o + 1] = cc2;
  out[o + 2] = 32;
  if (valid) {
    out[o + 3] = 86; // V
    out[o + 4] = 65; // A
    out[o + 5] = 76; // L
    out[o + 6] = 73; // I
    out[o + 7] = 68; // D
    out[o + 8] = 10;
    o += 9;
  } else {
    out[o + 3] = 73; // I
    out[o + 4] = 78; // N
    out[o + 5] = 86; // V
    out[o + 6] = 65; // A
    out[o + 7] = 76; // L
    out[o + 8] = 73; // I
    out[o + 9] = 68; // D
    out[o + 10] = 10;
    o += 11;
  }
}

const outName = name.endsWith('.in') ? name.slice(0, -3) + '.out' : name + '.out';
writeFileSync('/output/' + outName, out.subarray(0, o));
