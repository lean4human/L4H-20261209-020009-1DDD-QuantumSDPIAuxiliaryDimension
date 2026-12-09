import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped BigOperators ComplexOrder Kronecker

abbrev QSDPIState (X : Type) [Fintype X] [DecidableEq X] :=
  { M : Matrix X X ℂ // M.PosSemidef ∧ M.trace = 1 }

/-- A finite Kraus presentation of a CPTP map from dimension `n` to dimension `m`. -/
structure QSDPIChannel (n m : ℕ) where
  krausCount : ℕ
  kraus : Fin krausCount → Matrix (Fin m) (Fin n) ℂ
  tracePreserving : ∑ i, (kraus i)ᴴ * kraus i = 1

def qsdpiApply {n m : ℕ} (E : QSDPIChannel n m) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ∑ i, E.kraus i * M * (E.kraus i)ᴴ

def qsdpiApplyRight {X : Type} [Fintype X] [DecidableEq X]
    {n m : ℕ} (E : QSDPIChannel n m)
    (M : Matrix (X × Fin n) (X × Fin n) ℂ) : Matrix (X × Fin m) (X × Fin m) ℂ :=
  ∑ i, let L := (1 : Matrix X X ℂ) ⊗ₖ E.kraus i
       L * M * Lᴴ

def qsdpiTraceRight {X Y : Type} [Fintype Y] (M : Matrix (X × Y) (X × Y) ℂ) :
    Matrix X X ℂ :=
  fun x x' => ∑ y, M (x, y) (x', y)

def qsdpiTraceLeft {X Y : Type} [Fintype X] (M : Matrix (X × Y) (X × Y) ℂ) :
    Matrix Y Y ℂ :=
  fun y y' => ∑ x, M (x, y) (x, y')

noncomputable def qsdpiEntropy {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) : ℝ :=
  if h : M.IsHermitian then ∑ x, Real.negMulLog (h.eigenvalues x) else 0

noncomputable def qsdpiMI {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (M : Matrix (A × C) (A × C) ℂ) : ℝ :=
  qsdpiEntropy (qsdpiTraceRight M) + qsdpiEntropy (qsdpiTraceLeft M) - qsdpiEntropy M

noncomputable def qsdpiCMI {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (M : Matrix ((A × B) × C) ((A × B) × C) ℂ) : ℝ :=
  let reassociate : A × (B × C) → (A × B) × C := fun (a, b, c) => ((a, b), c)
  let BC := qsdpiTraceLeft (M.submatrix reassociate reassociate)
  qsdpiEntropy (qsdpiTraceRight M) + qsdpiEntropy BC -
    qsdpiEntropy (qsdpiTraceRight BC) - qsdpiEntropy M

noncomputable def qsdpiMIRatios {n m : ℕ} (E : QSDPIChannel n m) (a : ℕ) : Set ℝ :=
  { r | ∃ ρ : QSDPIState (Fin a × Fin n),
    0 < qsdpiMI ρ.1 ∧ r = qsdpiMI (qsdpiApplyRight E ρ.1) / qsdpiMI ρ.1 }

noncomputable def qsdpiCMIRatios {n m : ℕ} (E : QSDPIChannel n m) (a b : ℕ) : Set ℝ :=
  { r | ∃ ρ : QSDPIState ((Fin a × Fin b) × Fin n),
    0 < qsdpiCMI ρ.1 ∧ r = qsdpiCMI (qsdpiApplyRight E ρ.1) / qsdpiCMI ρ.1 }

noncomputable def qsdpiEtaMI {n m : ℕ} (E : QSDPIChannel n m) (a : ℕ) : ℝ :=
  sSup (insert 0 (qsdpiMIRatios E a))

noncomputable def qsdpiEtaCMI {n m : ℕ} (E : QSDPIChannel n m) (a b : ℕ) : ℝ :=
  sSup (insert 0 (qsdpiCMIRatios E a b))

/-- Section II.B asks whether the optimal coefficients are independent of the auxiliary dimensions. -/
def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (E : QSDPIChannel n m),
    ∀ (a a' b b' : ℕ), 2 ≤ a → 2 ≤ a' → 1 ≤ b → 1 ≤ b' →
      qsdpiEtaMI E a = qsdpiEtaMI E a' ∧ qsdpiEtaCMI E a b = qsdpiEtaCMI E a' b'
