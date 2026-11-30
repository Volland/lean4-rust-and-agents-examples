/-! # Chapter 9: Rust and Lean Together
The Lean spec of the FNV-1a hash that the Rust FFI crate implements
(companion code repo, `ffi/`). Both give `af63dc4c8601ec8c` for "a".

The `@[extern]` declaration that binds the Rust symbol is shown in the
chapter; it needs the Rust static library at link time, so it is not
built here. -/

def fnv1aSpec (data : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in data.toList do
    h := (h ^^^ b.toUInt64) * 0x100000001b3
  return h

#eval fnv1aSpec "a".toUTF8   -- 12638187200555641996 = 0xaf63dc4c8601ec8c

example : fnv1aSpec "a".toUTF8 = 0xaf63dc4c8601ec8c := by native_decide
