/-
  EmitGoldenVectors — Deterministic Lean 4.37.0 executable emitting the 128 balanced
  golden parity vectors (`artifacts/golden_vectors.json`) via `ConstellationCore.WireJson`.
  Supports `--stdout` and `--out <path>` with strict LF line endings.
-/
import EcocCert.Spec.VectorSchema

open EcocCert.Spec.VectorSchema

def main (args : List String) : IO UInt32 := do
  let payload := renderAllVectors ++ "\n"
  match args with
  | ["--stdout"] =>
    IO.print payload
    pure 0
  | ["--out", path] =>
    IO.FS.writeFile ⟨path⟩ payload
    pure 0
  | [] =>
    IO.print payload
    pure 0
  | _ =>
    IO.eprintln "Usage: emit_golden_vectors [--stdout | --out <path>]"
    pure 2
