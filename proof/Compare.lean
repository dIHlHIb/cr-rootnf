/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Model

/-! Print the model's results for the lines `x n` (hex, decimal) on standard input, in the
order near, up, down, zero. `sqrtf` and `1/x` are answered with 0. A test, not a proof. -/

open Root

def hex (s : String) : Nat :=
  s.foldl (fun a c => 16 * a + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

partial def loop (h : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  match line.trim.splitOn " " with
  | [x, n] =>
    let r := [Mode.near, .up, .down, .zero].map fun md =>
      crRootnf ⟨fun _ _ => 0, fun _ _ => 0⟩ 1 md (hex x) n.toInt!
    out.putStrLn (" ".intercalate (r.map toString))
  | _ => throw <| .userError "bad line"
  loop h out

def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
