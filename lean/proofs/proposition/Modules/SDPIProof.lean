import EntropyTools
import Mathlib
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Target

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace SDPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma psd_le_trace_identity (R : Matrix ι ι ℂ) (hR : R.PosSemidef) :
    R ≤ R.trace.re • (1 : Matrix ι ι ℂ) := by
  let U := hR.isHermitian.eigenvectorUnitary
  let eigen := hR.isHermitian.eigenvalues
  have heigen : ∀ i,0≤eigen i := hR.eigenvalues_nonneg
  have ht : R.trace.re=∑ i,eigen i := by
    rw [hR.isHermitian.trace_eq_sum_eigenvalues,Complex.re_sum]
    simp [eigen]
  have hspec : R = (U : Matrix ι ι ℂ) * diagonal (fun i => (eigen i:ℂ)) * (U : Matrix ι ι ℂ)ᴴ := hR.isHermitian.spectral_theorem
  have hd : (diagonal (fun i => ((R.trace.re-eigen i:ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    have hh : eigen i≤R.trace.re := by rw [ht]; exact single_le_sum (fun j _ => heigen j) (mem_univ i)
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hh)
  rw [Matrix.le_iff]
  let t := R.trace.re
  have he : t • (1 : Matrix ι ι ℂ)-R =
      (U : Matrix ι ι ℂ) * diagonal (fun i => ((t-eigen i:ℝ):ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
    have hdiag : diagonal (fun i => ((t-eigen i:ℝ):ℂ)) =
        t • (1 : Matrix ι ι ℂ)-diagonal (fun i => (eigen i:ℂ)) := by
      ext i j
      by_cases hij : i=j <;> simp [diagonal,Matrix.one_apply,hij,Complex.real_smul]
    rw [hdiag,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    have hU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ=1 := Unitary.mul_star_self_of_mem U.2
    rw [hU]
    exact congrArg (fun A => t • (1 : Matrix ι ι ℂ)-A) hspec
  change (t • (1 : Matrix ι ι ℂ)-R).PosSemidef
  rw [he]
  simpa only [Matrix.conjTranspose_conjTranspose] using hd.conjTranspose_mul_mul_same ((U : Matrix ι ι ℂ)ᴴ)

end SDPI

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace SDPI

variable {n : ℕ}

noncomputable def signFlip : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  diagonal (fun a => if a.1=0 then 1 else -1)

lemma rank_bound_diagonal_marginal (R : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (hR : R.PosSemidef) (hdiag : ∀ a b : Fin 2,a≠b → qsdpiTraceRight R a b=0) :
    R ≤ (2:ℝ) • (qsdpiTraceRight R ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  let block := fun a : Fin 2 => R.submatrix (fun i => (a,i)) (fun i => (a,i))
  have hblock (a : Fin 2) : (block a).PosSemidef := hR.submatrix _
  have htrace (a : Fin 2) : (block a).trace=qsdpiTraceRight R a a := rfl
  have hreal (a : Fin 2) : (((block a).trace.re:ℝ):ℂ)=(block a).trace := by
    have hh := (hblock a).trace_nonneg
    exact Complex.ext (by simp) (by simpa using hh.2)
  let P : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
    fun i j => if i.1=j.1 then R i j else 0
  have hP : R+signFlip*R*signFlipᴴ=(2:ℝ) • P := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change R (a,i) (b,j)+(signFlip*R*signFlipᴴ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (a,i) (b,j)=
      (2:ℝ) • (if a=b then R (a,i) (b,j) else 0)
    simp only [signFlip,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal]
    fin_cases a <;> fin_cases b <;> norm_num [Complex.real_smul] <;> ring
  have hRP : R≤(2:ℝ) • P := by
    rw [←hP,le_add_iff_nonneg_right]
    have hh := hR.conjTranspose_mul_mul_same (signFlipᴴ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    simpa only [Matrix.conjTranspose_conjTranspose] using hh.nonneg
  have hPbig : P≤qsdpiTraceRight R ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.le_iff]
    let T := fun a : Fin 2 => (block a).trace.re • (1 : Matrix (Fin n) (Fin n) ℂ)-block a
    have hT (a : Fin 2) : (T a).PosSemidef := Matrix.le_iff.mp (psd_le_trace_identity _ (hblock a))
    let Z : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
      fun i j => if i.1=j.1 then T i.1 i.2 j.2 else 0
    have he : qsdpiTraceRight R ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)-P = Z := by
      ext ⟨a,i⟩ ⟨b,j⟩
      change qsdpiTraceRight R a b * (1 : Matrix (Fin n) (Fin n) ℂ) i j -
        (if a=b then R (a,i) (b,j) else 0) = _
      by_cases hab : a=b
      · subst b
        change qsdpiTraceRight R a a * (1 : Matrix (Fin n) (Fin n) ℂ) i j -
          (if a=a then R (a,i) (a,j) else 0) = if a=a then T a i j else 0
        simp only [ite_eq_left rfl]
        change _ = ((block a).trace.re : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) i j - R (a,i) (a,j)
        rw [Complex.real_smul,hreal,htrace]
        simp
      · simp [hab,Z,hdiag a b hab]
    rw [he]
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext ⟨a,i⟩ ⟨b,j⟩
      change star (Z (b,j) (a,i))=Z (a,i) (b,j)
      by_cases hab : a=b
      · subst b
        simpa [Z] using (hT a).isHermitian.apply i j
      · simp [Z,hab,Ne.symm hab]
    · intro v
      have hE : star v ⬝ᵥ (Z *ᵥ v) =
          ∑ a : Fin 2, star (fun i => v (a,i)) ⬝ᵥ (T a *ᵥ fun i => v (a,i)) := by
        simp only [dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Pi.star_apply,Z]
        simp
      rw [hE]
      exact sum_nonneg (fun a _ => (hT a).dotProduct_mulVec_nonneg _)
  exact hRP.trans (smul_le_smul_of_nonneg_left hPbig (by norm_num))

end SDPI

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace SDPI

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma traceRight_psd (R : Matrix (a × b) (a × b) ℂ) (hR : R.PosSemidef) :
    (qsdpiTraceRight R).PosSemidef := by
  have he : qsdpiTraceRight R = ∑ j : b, R.submatrix (fun i => (i,j)) (fun i => (i,j)) := by
    ext i k
    simp [qsdpiTraceRight,Matrix.sum_apply]
  rw [he]
  have hnonneg : (0 : Matrix a a ℂ) ≤ ∑ j : b, R.submatrix (fun i => (i,j)) (fun i => (i,j)) := by
    apply Finset.sum_nonneg
    intro j _
    exact (hR.submatrix _).nonneg
  simpa only [sub_zero] using Matrix.le_iff.mp hnonneg

lemma traceRight_congr (A : Matrix a a ℂ) (R : Matrix (a × b) (a × b) ℂ) :
    qsdpiTraceRight ((A ⊗ₖ (1 : Matrix b b ℂ))*R*(A ⊗ₖ (1 : Matrix b b ℂ))ᴴ) =
      A*qsdpiTraceRight R*Aᴴ := by
  ext i k
  simp [qsdpiTraceRight,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Matrix.conjTranspose_apply,Complex.star_def,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [apply_ite (starRingEnd ℂ),map_zero,mul_ite,mul_zero]
  calc
    _ = ∑ y : b, ∑ x : a, A i x * R (x,y) (j,y) * (starRingEnd ℂ) (A k j) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      simp
    _ = _ := Finset.sum_comm

lemma traceRight_trace (R : Matrix (a × b) (a × b) ℂ) :
    (qsdpiTraceRight R).trace = R.trace := by
  simp [qsdpiTraceRight,Matrix.trace,Fintype.sum_prod_type]

end SDPI

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace SDPI
variable {n : ℕ}

lemma rank_bound (R : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (hR : R.PosSemidef) :
    R ≤ (2:ℝ) • (qsdpiTraceRight R ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  let A := qsdpiTraceRight R
  have hA := traceRight_psd R hR
  let U : Matrix (Fin 2) (Fin 2) ℂ := hA.isHermitian.eigenvectorUnitary
  let V := U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
  let S := Vᴴ*R*V
  have hS : S.PosSemidef := hR.conjTranspose_mul_mul_same _
  have hU : U*Uᴴ=1 := Unitary.mul_star_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have hU' : Uᴴ*U=1 := Unitary.star_mul_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have hV : V*Vᴴ=1 := by
    simp only [V,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,←Matrix.mul_kronecker_mul,hU,
      Matrix.mul_one,Matrix.one_kronecker_one]
  have hV' : Vᴴ*V=1 := by
    simp only [V,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,←Matrix.mul_kronecker_mul,hU',
      Matrix.mul_one,Matrix.one_kronecker_one]
  have hSa : qsdpiTraceRight S=Uᴴ*A*U := by
    have hh := traceRight_congr Uᴴ R
    simpa only [V,S,A,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using hh
  have hdiag : ∀ a b : Fin 2,a≠b → qsdpiTraceRight S a b=0 := by
    intro a b hab
    rw [hSa]
    have hh : Uᴴ*A*U = diagonal (fun i => (hA.isHermitian.eigenvalues i:ℂ)) := by
      have hspec : A=U*diagonal (fun i => (hA.isHermitian.eigenvalues i:ℂ))*Uᴴ :=
        hA.isHermitian.spectral_theorem
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc,hU',Matrix.mul_one]
      rw [←Matrix.mul_assoc,hU',Matrix.one_mul]
    simp [hh,diagonal,hab]
  have hb := rank_bound_diagonal_marginal S hS hdiag
  have hc := (Matrix.le_iff.mp hb).conjTranspose_mul_mul_same Vᴴ
  rw [Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at hc
  have hVS : V*S*Vᴴ=R := by
    unfold S
    simp only [Matrix.mul_assoc,hV,Matrix.mul_one]
    rw [←Matrix.mul_assoc,hV,Matrix.one_mul]
  have hW : V*(qsdpiTraceRight S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))*Vᴴ =
      A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hSa]
    simp only [V,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,←Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    have hx : U*(Uᴴ*A*U)*Uᴴ=A := by
      simp only [Matrix.mul_assoc,hU,Matrix.mul_one]
      rw [←Matrix.mul_assoc,hU,Matrix.one_mul]
    rw [hx]
  rw [hVS,hW] at hc
  exact Matrix.le_iff.mpr hc

end SDPI

open Matrix Set Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def negEntropy (M : Mat ι) : ℝ :=
  (trace (cfc (fun x : ℝ => x*Real.log x) M)).re

lemma trace_cfc (M : Mat ι) (hM : M.IsHermitian) (f : ℝ→ℝ) :
    (trace (cfc f M)).re = ∑ i, f (hM.eigenvalues i) := by
  rw [spectralU_cfc hM f,Matrix.trace_mul_cycle,spectralU_left hM,Matrix.one_mul,
    trace_diagonal,Complex.re_sum]
  simp

lemma entropy_eq (M : Mat ι) (hM : M.IsHermitian) :
    qsdpiEntropy M = -negEntropy M := by
  unfold qsdpiEntropy negEntropy
  rw [dite_eq_left hM,trace_cfc M hM]
  simp [Real.negMulLog,Finset.sum_neg_distrib]

lemma negEntropy_line (M X : Mat ι) (t : ℝ) (h : (M+t • X).IsHermitian) :
    entropyLine M X t=negEntropy (M+t • X) := by
  unfold entropyLine tracePair negEntropy
  rw [entropy_cfc _ h]

lemma negEntropy_cont {Z : Type*} [TopologicalSpace Z] (M : Z→Mat ι)
    (hM : ∀ z,(M z).IsHermitian) (hc : Continuous M) :
    Continuous (fun z => negEntropy (M z)) := by
  have h := Continuous.cfc_of_mem_nhdsSet (A:=Mat ι) (s:=Set.univ)
    (fun x : ℝ => x*Real.log x) Filter.univ_mem hc (fun t => (hM t).isSelfAdjoint)
    Real.continuous_mul_log.continuousOn
  exact Complex.continuous_re.comp h.matrix_trace

end SDPI

open Matrix Set Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma traceLeft_psd (R : Matrix (a × b) (a × b) ℂ) (hR : R.PosSemidef) :
    (qsdpiTraceLeft R).PosSemidef := by
  have he : qsdpiTraceLeft R = ∑ j : a,R.submatrix (fun i => (j,i)) (fun i => (j,i)) := by
    ext i k
    simp [qsdpiTraceLeft,Matrix.sum_apply]
  rw [he]
  have hh : (0 : Matrix b b ℂ)≤∑ j : a,R.submatrix (fun i => (j,i)) (fun i => (j,i)) :=
    sum_nonneg (fun j _ => (hR.submatrix _).nonneg)
  simpa only [sub_zero] using Matrix.le_iff.mp hh

lemma traceLeft_trace (R : Matrix (a × b) (a × b) ℂ) :
    (qsdpiTraceLeft R).trace=R.trace := by
  simp only [qsdpiTraceLeft,Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma traceRight_tensor (A : Mat a) (B : Mat b) :
    qsdpiTraceRight (A ⊗ₖ B)=B.trace • A := by
  ext i j
  simp [qsdpiTraceRight,Matrix.kroneckerMap_apply,Matrix.trace,←Finset.mul_sum,mul_comm]

lemma traceLeft_tensor (A : Mat a) (B : Mat b) :
    qsdpiTraceLeft (A ⊗ₖ B)=A.trace • B := by
  ext i j
  simp [qsdpiTraceLeft,Matrix.kroneckerMap_apply,Matrix.trace,←Finset.sum_mul]

lemma trace_tensor (A : Mat a) (B : Mat b) :
    trace (A ⊗ₖ B)=A.trace*B.trace := by
  rw [←traceRight_trace,traceRight_tensor,Matrix.trace_smul,smul_eq_mul,mul_comm]

lemma tracePair_left (R : Matrix (a × b) (a × b) ℂ) (A : Mat a) :
    tracePair R (A ⊗ₖ (1 : Mat b))=tracePair (qsdpiTraceRight R) A := by
  unfold tracePair
  congr 1
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    qsdpiTraceRight,Matrix.one_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  exact sum_comm

lemma tracePair_right (R : Matrix (a × b) (a × b) ℂ) (B : Mat b) :
    tracePair R ((1 : Mat a) ⊗ₖ B)=tracePair (qsdpiTraceLeft R) B := by
  unfold tracePair
  congr 1
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    qsdpiTraceLeft,Matrix.one_apply,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_comm

end SDPI

open Matrix Set Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma product_log (A : Mat a) (B : Mat b) (ha : A.PosDef) (hb : B.PosDef) :
    cfc Real.log (A ⊗ₖ B) =
      (cfc Real.log A ⊗ₖ (1 : Mat b))+((1 : Mat a) ⊗ₖ cfc Real.log B) := by
  let U := spectralU ha.isHermitian
  let V := spectralU hb.isHermitian
  let W := U ⊗ₖ V
  have hW : W∈unitaryGroup (a × b) ℂ :=
    Matrix.kronecker_mem_unitary ha.isHermitian.eigenvectorUnitary.2 hb.isHermitian.eigenvectorUnitary.2
  let ea := ha.isHermitian.eigenvalues
  let eb := hb.isHermitian.eigenvalues
  have hA := spectralU_diagonal ha.isHermitian
  have hB := spectralU_diagonal hb.isHermitian
  have hD : A ⊗ₖ B = W * diagonal (fun ij : a×b => ((ea ij.1*eb ij.2:ℝ):ℂ)) * Wᴴ := by
    conv_lhs => rw [hA,hB]
    rw [Matrix.mul_kronecker_mul,Matrix.mul_kronecker_mul]
    unfold W
    rw [Matrix.conjTranspose_kronecker]
    congr 2
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.kroneckerMap_apply,Matrix.diagonal_apply,Prod.mk.injEq,Complex.ofReal_mul]
    by_cases h1 : i=k <;> by_cases h2 : j=l <;> simp [h1,h2,ea,eb]
  let w : unitaryGroup (a×b) ℂ := ⟨W,hW⟩
  have hcfc : cfc Real.log (A ⊗ₖ B) =
      W * diagonal (fun ij : a×b => (Real.log (ea ij.1*eb ij.2):ℂ)) * Wᴴ := by
    let D : Mat (a×b) := diagonal (fun ij : a×b => ((ea ij.1*eb ij.2:ℝ):ℂ))
    let φ := Unitary.conjStarAlgAut ℂ (Mat (a×b)) w
    have hDpos : D.PosDef := by
      apply Matrix.posDef_diagonal_iff.mpr
      intro ij
      exact RCLike.ofReal_pos.mpr (mul_pos (ha.eigenvalues_pos ij.1) (hb.eigenvalues_pos ij.2))
    have hc : cfc Real.log D = diagonal (fun ij : a×b => (Real.log (ea ij.1*eb ij.2):ℂ)) := by
      -- prove diagonal calculus using the star algebra map on finite functions
      let ψ : (a×b → ℂ) →⋆ₐ[ℂ] Mat (a×b) :=
        { Matrix.diagonalAlgHom (R:=ℂ) (n:=a×b) (α:=ℂ) with
          map_star' := fun z => by
            ext i j
            by_cases hij : i=j
            · subst j; simp [Matrix.diagonal_apply,Matrix.star_apply]
            · simp [Matrix.diagonal_apply,hij,Ne.symm hij,Matrix.star_apply] }
      let z : a×b → ℂ := fun ij => ((ea ij.1*eb ij.2:ℝ):ℂ)
      have hz : IsSelfAdjoint z := by
        ext ij
        simp [z]
      let f : ℂ→ℂ := fun x => (Real.log x.re:ℂ)
      have hspec : spectrum ℂ z = Set.range z := by
        rw [Pi.spectrum_eq]
        simp_rw [show ∀ ij, spectrum ℂ (z ij) = {z ij} from fun ij => spectrum.scalar_eq (z ij)]
        ext x
        simp [eq_comm]
      have hf : ContinuousOn f (spectrum ℂ z) := by
        rw [hspec]
        exact (Set.finite_range _).continuousOn _
      have hmap := ψ.map_cfc f z hf (by fun_prop) hz.isStarNormal hDpos.isHermitian.isSelfAdjoint.isStarNormal
      change diagonal (cfc f z) = cfc f D at hmap
      rw [cfc_real_eq_complex Real.log hDpos.isHermitian.isSelfAdjoint]
      change cfc f D = _
      rw [←hmap]
      have hpi : cfc f z = fun ij => cfc f (z ij) := by
        exact cfc_map_pi (S:=ℂ) f z (by rw [←Pi.spectrum_eq]; exact hf)
          hz.isStarNormal (fun ij => ⟨Commute.all _ _⟩)
      rw [hpi]
      congr 1
      funext ij
      change cfc f (algebraMap ℂ ℂ (z ij)) = _
      rw [cfc_algebraMap]
      simp [f,z]
    have hf : ContinuousOn Real.log (spectrum ℝ D) := by
      rw [hDpos.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact (Set.finite_range _).continuousOn _
    have hφD : φ D = A ⊗ₖ B := hD.symm
    have hh := StarAlgHomClass.map_cfc φ Real.log D hf (by fun_prop)
      hDpos.isHermitian.isSelfAdjoint (by rw [hφD]; exact (ha.kronecker hb).isHermitian.isSelfAdjoint)
    rw [hφD,hc] at hh
    exact hh.symm
  rw [hcfc,spectralU_cfc ha.isHermitian Real.log,spectralU_cfc hb.isHermitian Real.log]
  have hU : U * Uᴴ = 1 := spectralU_right ha.isHermitian
  have hV : V * Vᴴ = 1 := spectralU_right hb.isHermitian
  have he : diagonal (fun ij : a×b => (Real.log (ea ij.1*eb ij.2):ℂ)) =
      (diagonal (fun i => (Real.log (ea i):ℂ)) ⊗ₖ (1 : Mat b)) +
        ((1 : Mat a) ⊗ₖ diagonal (fun j => (Real.log (eb j):ℂ))) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.add_apply,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,Prod.mk.injEq,Matrix.one_apply]
    by_cases h1 : i=k <;> by_cases h2 : j=l <;> simp [h1,h2]
    rw [Real.log_mul (ha.eigenvalues_pos _).ne' (hb.eigenvalues_pos _).ne']
    push_cast
    ring
  rw [he,mul_add,add_mul]
  simp only [W,Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,hU,hV]
  rfl

end SDPI

open Matrix Set MeasureTheory intervalIntegral
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SDPI

open LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma inverse_antitone (A B : Mat ι) (ha : A.PosDef) (hb : B.PosDef) (hab : A≤B) :
    B⁻¹≤A⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse,Matrix.nonsing_inv_eq_ringInverse]
  exact CStarAlgebra.antitoneOn_ringInverse ⟨ha.posSemidef.nonneg,ha.isUnit⟩
    ⟨hb.posSemidef.nonneg,hb.isUnit⟩ hab

lemma inverse_scale (A : Mat ι) (ha : A.PosDef) (c : ℝ) (hc : 0<c) :
    (c • A)⁻¹=c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit),mul_inv_cancel₀ hc.ne',one_smul]

lemma super_order (u : ℝ) (hu : 0≤u) (hv : u≤1) (A B : Mat ι) (hab : A≤B) :
    superMix u A A ≤ superMix u B B := by
  rw [Matrix.le_iff,←mix_sub]
  exact mix_psd u hu hv (Matrix.le_iff.mp hab) (Matrix.le_iff.mp hab)

lemma inverse_mix_order (u : ℝ) (hu : 0≤u) (hv : u≤1) (A B : Mat ι)
    (ha : A.PosDef) (hb : B.PosDef) (c : ℝ) (hc : 0<c) (hab : c • A≤B) :
    (superMix u B B)⁻¹≤c⁻¹ • (superMix u A A)⁻¹ := by
  have h := super_order u hu hv _ _ hab
  rw [mix_smul] at h
  have hle := inverse_antitone _ _ ((mix_pos u hu hv ha ha).smul hc)
    (mix_pos u hu hv hb hb) h
  rw [inverse_scale _ (mix_pos u hu hv ha ha) c hc] at hle
  exact hle

lemma tracePair_order (A B X : Mat ι) (ha : A.PosDef) (hb : B.PosDef)
    (hX : X.IsHermitian) (c : ℝ) (hc : 0<c) (hab : c • A≤B) :
    tracePair X (integratedMix B B X) ≤ c⁻¹ * tracePair X (integratedMix A A X) := by
  rw [tracePair_integratedMix B B X hb hb,tracePair_integratedMix A A X ha ha,
    ←intervalIntegral.integral_const_mul]
  have hcont (M : Mat ι) (hM : M.PosDef) :
      ContinuousOn (fun u : ℝ => tracePair X (solveMix u M M X)) (Set.Icc 0 1) := by
    have hm : ContinuousOn (fun u : ℝ => solveMix u M M X) (Set.Icc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_solveMix (Z:=Set.Icc (0:ℝ) 1) Subtype.val (fun _ => M)
        (fun _ => M) (fun _ => X) continuous_subtype_val continuous_const continuous_const
        continuous_const (fun _ => hM) (fun _ => hM) (fun u => u.property.1) (fun u => u.property.2)
    unfold tracePair
    exact Complex.continuous_re.continuousOn.comp
      (continuous_id.matrix_trace.continuousOn.comp (continuousOn_const.mul hm) (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hcont B hb).intervalIntegrable_of_Icc zero_le_one)
    (((hcont A ha).const_mul _).intervalIntegrable_of_Icc zero_le_one)
  intro u hu
  simp only [tracePair_solveMix _ _ X hX]
  rw [←quadratic_scale]
  exact quadratic_mono _ _ _ (inverse_mix_order u hu.1 hu.2 A B ha hb c hc hab)

lemma tracePair_scale (A B X : Mat ι) (p : ℝ) :
    tracePair (p • X) (integratedMix A B (p • X)) =
      p^2 * tracePair X (integratedMix A B X) := by
  rw [integratedMix_scale]
  unfold tracePair
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul]
  simp [Complex.real_smul,pow_two]

end SDPI

open Matrix Set MeasureTheory intervalIntegral
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SDPI
open LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma line_hessian_compare (M N X : Mat ι) (p c : ℝ) (hc : 0<c)
    (t : ℝ) (ha : (M+t • X).PosDef) (hb : (N+t • (p • X)).PosDef)
    (hX : X.IsHermitian) (hab : c • (M+t • X)≤N+t • (p • X)) :
    entropyHessian N (p • X) t ≤ p^2/c * entropyHessian M X t := by
  unfold entropyHessian
  rw [tracePair_scale]
  have h := tracePair_order _ _ X ha hb hX c hc hab
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg p)
  simpa only [div_eq_mul_inv,mul_assoc] using hh

lemma tangentGap_compare (M N X : Mat ι) (p k : ℝ)
    (s : Set ℝ) (hs : IsOpen s) (hsub : Set.Icc (0:ℝ) 1 ⊆ s)
    (ha : ∀ t∈s,(M+t • X).PosDef) (hb : ∀ t∈s,(N+t • (p • X)).PosDef)
    (hh : ∀ t∈Set.Icc (0:ℝ) 1,entropyHessian N (p • X) t ≤ k*entropyHessian M X t) :
    entropyLine N (p • X) 1-entropyLine N (p • X) 0-entropyGradient N (p • X) 0 ≤
      k*(entropyLine M X 1-entropyLine M X 0-entropyGradient M X 0) := by
  let f := fun t : ℝ => k*entropyLine M X t-entropyLine N (p • X) t
  let g := fun t : ℝ => k*entropyGradient M X t-entropyGradient N (p • X) t
  let G := fun t : ℝ => k*entropyHessian M X t-entropyHessian N (p • X) t
  have hf (t : ℝ) (ht : t∈s) : HasDerivAt f (g t) t :=
    ((entropyLine_derivative M X s hs ha t ht).const_mul k).sub
      (entropyLine_derivative N (p • X) s hs hb t ht)
  have hg (t : ℝ) (ht : t∈s) : HasDerivAt g (G t) t :=
    ((entropyGradient_derivative M X s hs ha t ht).const_mul k).sub
      (entropyGradient_derivative N (p • X) s hs hb t ht)
  have hG (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : 0≤G t := sub_nonneg.mpr (hh t ht)
  have hgm : MonotoneOn g (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hg t (hsub ht)).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hg t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
    intro t ht
    have hmem : t ∈ Set.Icc (0:ℝ) 1 := interior_subset ht
    rw [(hg t (hsub hmem)).deriv]
    exact hG t hmem
  let F := fun t : ℝ => f t-t*g 0
  have hF (t : ℝ) (ht : t∈s) : HasDerivAt F (g t-g 0) t :=
    (hf t ht).sub (by simpa using (hasDerivAt_id' t).mul_const (g 0))
  have hFm : MonotoneOn F (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hF t (hsub ht)).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hF t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
    intro t ht
    have hmem : t ∈ Set.Icc (0:ℝ) 1 := interior_subset ht
    rw [(hF t (hsub hmem)).deriv]
    exact sub_nonneg.mpr (hgm (by simp) hmem hmem.1)
  have h := hFm (show (0:ℝ)∈Set.Icc 0 1 by simp) (show (1:ℝ)∈Set.Icc 0 1 by simp) zero_le_one
  dsimp [F,f,g] at h
  nlinarith

end SDPI

open Matrix Set Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma tracePair_add_right (R A B : Mat (a×b)) :
    tracePair R (A+B)=tracePair R A+tracePair R B := by
  simp [tracePair,Matrix.mul_add,Matrix.trace_add,Complex.add_re]

lemma tracePair_sub_left (R S A : Mat (a×b)) :
    tracePair (R-S) A=tracePair R A-tracePair S A := by
  simp [tracePair,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]

lemma product_negEntropy (A : Mat a) (B : Mat b) (ha : A.PosDef) (hb : B.PosDef)
    (htrA : A.trace=1) (htrB : B.trace=1) :
    negEntropy (A⊗ₖB)=negEntropy A+negEntropy B := by
  unfold negEntropy
  rw [←entropy_cfc _ (ha.kronecker hb).isHermitian,product_log A B ha hb,
    ←entropy_cfc _ ha.isHermitian,←entropy_cfc _ hb.isHermitian,
    mul_add,trace_add,Complex.add_re,
    ←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.mul_one,
    trace_tensor,trace_tensor,htrA,htrB,mul_one,one_mul]

lemma traceRight_pos (R : Matrix (a×b) (a×b) ℂ) (hR : R.PosDef) [Nonempty b] :
    (qsdpiTraceRight R).PosDef := by
  let j : b := Classical.choice inferInstance
  have he : qsdpiTraceRight R=∑ k : b, R.submatrix (fun i => (i,k)) (fun i => (i,k)) := by
    ext i k; simp [qsdpiTraceRight,Matrix.sum_apply]
  have hj : (R.submatrix (fun i => (i,j)) (fun i => (i,j))).PosDef := by
    apply hR.submatrix
    intro i k h
    exact congrArg Prod.fst h
  have hr : (∑ k ∈ (univ : Finset b).erase j,
      R.submatrix (fun i => (i,k)) (fun i => (i,k))).PosSemidef := by
    have hnonneg : (0 : Mat a)≤∑ k ∈ (univ : Finset b).erase j,
        R.submatrix (fun i => (i,k)) (fun i => (i,k)) :=
      sum_nonneg (fun k _ => (hR.posSemidef.submatrix _).nonneg)
    simpa only [sub_zero] using Matrix.le_iff.mp hnonneg
  rw [he,←Finset.add_sum_erase univ _ (mem_univ j)]
  exact hj.add_posSemidef hr

lemma traceLeft_pos (R : Matrix (a×b) (a×b) ℂ) (hR : R.PosDef) [Nonempty a] :
    (qsdpiTraceLeft R).PosDef := by
  let j : a := Classical.choice inferInstance
  have he : qsdpiTraceLeft R=∑ k : a, R.submatrix (fun i => (k,i)) (fun i => (k,i)) := by
    ext i k; simp [qsdpiTraceLeft,Matrix.sum_apply]
  have hj : (R.submatrix (fun i => (j,i)) (fun i => (j,i))).PosDef := by
    apply hR.submatrix
    intro i k h
    exact congrArg Prod.snd h
  have hr : (∑ k ∈ (univ : Finset a).erase j,
      R.submatrix (fun i => (k,i)) (fun i => (k,i))).PosSemidef := by
    have hnonneg : (0 : Mat b)≤∑ k ∈ (univ : Finset a).erase j,
        R.submatrix (fun i => (k,i)) (fun i => (k,i)) :=
      sum_nonneg (fun k _ => (hR.posSemidef.submatrix _).nonneg)
    simpa only [sub_zero] using Matrix.le_iff.mp hnonneg
  rw [he,←Finset.add_sum_erase univ _ (mem_univ j)]
  exact hj.add_posSemidef hr

lemma product_gradient_zero (R : Mat (a×b)) (hR : R.PosDef) (htr : R.trace=1)
    [Nonempty a] [Nonempty b] :
    let A := qsdpiTraceRight R
    let B := qsdpiTraceLeft R
    let M := A⊗ₖB
    entropyGradient M (R-M) 0=0 := by
  dsimp only
  let A := qsdpiTraceRight R
  let B := qsdpiTraceLeft R
  let M := A⊗ₖB
  have hA := traceRight_pos R hR
  have hB := traceLeft_pos R hR
  have htA : A.trace=1 := (traceRight_trace R).trans htr
  have htB : B.trace=1 := (traceLeft_trace R).trans htr
  have hM : M.trace=1 := by rw [show M=A⊗ₖB from rfl,trace_tensor,htA,htB,one_mul]
  have hr : qsdpiTraceRight M=A := by
    rw [show M=A⊗ₖB from rfl,traceRight_tensor,htB,one_smul]
  have hl : qsdpiTraceLeft M=B := by
    rw [show M=A⊗ₖB from rfl,traceLeft_tensor,htA,one_smul]
  unfold entropyGradient
  change tracePair (R-M) (cfc Real.log (M+0 • (R-M))) + (trace (R-M)).re = 0
  rw [zero_smul,add_zero,trace_sub,htr,hM,sub_self,Complex.zero_re,add_zero]
  rw [show M=A⊗ₖB from rfl,product_log _ _ hA hB,tracePair_add_right,
    tracePair_sub_left,tracePair_sub_left,tracePair_left,tracePair_left,tracePair_right,tracePair_right]
  change tracePair A _ - tracePair (qsdpiTraceRight M) _ +
    (tracePair B _-tracePair (qsdpiTraceLeft M) _)=0
  rw [hr,hl,sub_self,sub_self,zero_add]

lemma mi_gap (R : Mat (a×b)) (hR : R.PosDef) (htr : R.trace=1)
    [Nonempty a] [Nonempty b] :
    let A := qsdpiTraceRight R
    let B := qsdpiTraceLeft R
    let M := A⊗ₖB
    qsdpiMI R = entropyLine M (R-M) 1-entropyLine M (R-M) 0-
      entropyGradient M (R-M) 0 := by
  dsimp only
  let A := qsdpiTraceRight R
  let B := qsdpiTraceLeft R
  let M := A⊗ₖB
  have hA := traceRight_pos R hR
  have hB := traceLeft_pos R hR
  have htA : A.trace=1 := (traceRight_trace R).trans htr
  have htB : B.trace=1 := (traceLeft_trace R).trans htr
  have hM : M.PosDef := hA.kronecker hB
  have h1 : M+(1:ℝ) • (R-M)=R := by simp
  have h0 : M+(0:ℝ) • (R-M)=M := by simp
  have hl1 := negEntropy_line M (R-M) 1 (h1.symm ▸ hR.isHermitian)
  have hl0 := negEntropy_line M (R-M) 0 (h0.symm ▸ hM.isHermitian)
  rw [h1] at hl1
  rw [h0] at hl0
  change qsdpiMI R=entropyLine M (R-M) 1-entropyLine M (R-M) 0-entropyGradient M (R-M) 0
  rw [hl1,hl0,show entropyGradient M (R-M) 0=0 from product_gradient_zero R hR htr,sub_zero]
  unfold qsdpiMI
  change qsdpiEntropy A+qsdpiEntropy B-qsdpiEntropy R=negEntropy R-negEntropy M
  rw [entropy_eq A hA.isHermitian,entropy_eq B hB.isHermitian,entropy_eq R hR.isHermitian,
    show M=A⊗ₖB from rfl,product_negEntropy A B hA hB htA htB]
  ring

end SDPI

open Matrix Finset Set
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound

noncomputable def matrixUnit (i j : Fin 8) : Mat (Fin 8) :=
  fun x y => if x=i ∧ y=j then 1 else 0

noncomputable def depKraus (k : Fin 65) : Mat (Fin 8) :=
  Fin.lastCases ((1/2 : ℝ) • (1 : Mat (Fin 8)))
    (fun l : Fin 64 => Real.sqrt (3/32) • matrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2) k

lemma unit_conj_prod (i j : Fin 8) :
    (matrixUnit i j)ᴴ*matrixUnit i j=matrixUnit j j := by
  ext a b
  simp [matrixUnit,Matrix.mul_apply,Matrix.conjTranspose_apply]
  by_cases ha : a=j <;> by_cases hb : b=j <;> simp [ha,hb]

lemma sum_unit_diag : (∑ j : Fin 8,matrixUnit j j)=(1 : Mat (Fin 8)) := by
  ext a b
  simp [matrixUnit,Matrix.sum_apply,Matrix.one_apply]
  by_cases h : a=b
  · subst b
    have hh : (Finset.univ.filter (fun x : Fin 8 => a=x))={a} := by ext x; simp [eq_comm]
    simp [hh]
  · have hh (j : Fin 8) : ¬(a=j ∧ b=j) := fun h' => h (h'.1.trans h'.2.symm)
    simp [hh,h]

lemma dep_tracePreserving : (∑ k, (depKraus k)ᴴ * depKraus k) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [depKraus,Fin.lastCases_last,Fin.lastCases_castSucc]
  have hscale (l : Fin 64) :
      (Real.sqrt (3/32) • matrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)ᴴ *
        (Real.sqrt (3/32) • matrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)
        = (3/32:ℝ) • matrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).2 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2 := by
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,unit_conj_prod]
    change _ = _
    rw [show star (Real.sqrt (3/32))=Real.sqrt (3/32) from rfl,←pow_two,Real.sq_sqrt (by norm_num)]
  simp_rw [hscale,←Finset.smul_sum]
  have hsum : (∑ l : Fin 64,matrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).2 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)
      = (8:ℝ) • (1 : Mat (Fin 8)) := by
    rw [←Equiv.sum_comp (finProdFinEquiv (m:=8) (n:=8)) (fun l : Fin 64 => matrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).2 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)]
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,
      sum_unit_diag]
    exact (Nat.cast_smul_eq_nsmul ℝ 8 (1 : Mat (Fin 8))).symm
  rw [hsum,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,smul_smul,smul_smul]
  norm_num
  module

noncomputable def depChannel : QSDPIChannel 8 8 :=
  ⟨65,depKraus,dep_tracePreserving⟩

variable {a : Type} [Fintype a] [DecidableEq a]

lemma unit_apply (R : Mat (a×Fin 8)) (i j : Fin 8) :
    ((1 : Mat a) ⊗ₖ matrixUnit i j)*R*((1 : Mat a) ⊗ₖ matrixUnit i j)ᴴ =
      (fun x y => if x.2=i ∧ y.2=i then R (x.1,j) (y.1,j) else 0) := by
  ext ⟨x,k⟩ ⟨y,l⟩
  simp [matrixUnit,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Matrix.conjTranspose_apply]
  by_cases hk : k=i <;> by_cases hl : l=i <;> simp [hk,hl,apply_ite (starRingEnd ℂ),mul_ite,eq_comm]

lemma unit_sum_apply (R : Mat (a×Fin 8)) :
    (∑ i : Fin 8,∑ j : Fin 8,((1 : Mat a)⊗ₖmatrixUnit i j)*R*((1 : Mat a)⊗ₖmatrixUnit i j)ᴴ) =
      qsdpiTraceRight R ⊗ₖ (1 : Mat (Fin 8)) := by
  simp_rw [unit_apply]
  ext ⟨x,k⟩ ⟨y,l⟩
  change (∑ i : Fin 8, ∑ j : Fin 8, (if k=i ∧ l=i then R (x,j) (y,j) else 0)) =
    (∑ z : Fin 8, R (x,z) (y,z)) * (1 : Mat (Fin 8)) k l
  by_cases h : k=l
  · subst l
    rw [sum_comm]
    simp [Matrix.one_apply,eq_comm]
  · have hh (i : Fin 8) : ¬(k=i ∧ l=i) := fun z => h (z.1.trans z.2.symm)
    simp [hh,h,Matrix.one_apply]

lemma dep_apply (R : Mat (a×Fin 8)) :
    qsdpiApplyRight depChannel R=(1/4:ℝ) • R + (3/32:ℝ) • (qsdpiTraceRight R⊗ₖ(1 : Mat (Fin 8))) := by
  unfold qsdpiApplyRight depChannel
  dsimp only
  rw [Fin.sum_univ_castSucc]
  simp only [depKraus,Fin.lastCases_last,Fin.lastCases_castSucc]
  have hscale (l : Fin 64) :
      ((1 : Mat a)⊗ₖ(Real.sqrt (3/32) • matrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2))*R*
      ((1 : Mat a)⊗ₖ(Real.sqrt (3/32) • matrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2))ᴴ =
      (3/32:ℝ) • (((1 : Mat a)⊗ₖmatrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)*R*
      ((1 : Mat a)⊗ₖmatrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)ᴴ) := by
    rw [Matrix.kronecker_smul,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [show star (Real.sqrt (3/32))=Real.sqrt (3/32) from rfl,←pow_two,Real.sq_sqrt (by norm_num)]
  simp_rw [hscale,←Finset.smul_sum]
  have he : (∑ l : Fin 64, ((1 : Mat a)⊗ₖmatrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)*R*
      ((1 : Mat a)⊗ₖmatrixUnit ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)ᴴ) =
      qsdpiTraceRight R⊗ₖ(1 : Mat (Fin 8)) := by
    rw [←Equiv.sum_comp (finProdFinEquiv (m:=8) (n:=8)) (fun l : Fin 64 => ((1 : Mat a)⊗ₖmatrixUnit
      ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)*R*((1 : Mat a)⊗ₖmatrixUnit
      ((finProdFinEquiv (m:=8) (n:=8)).symm l).1 ((finProdFinEquiv (m:=8) (n:=8)).symm l).2)ᴴ)]
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,unit_sum_apply]
  rw [he,Matrix.kronecker_smul,Matrix.one_kronecker_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul]
  norm_num
  abel

end SDPI

open Matrix Set Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SDPI
open LiuBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma positive_floor (M : Mat ι) (hM : M.PosDef) :
    ∃ ε : ℝ, 0<ε ∧ ε • (1 : Mat ι)≤M := by
  let eig := hM.isHermitian.eigenvalues
  let ε := (Finset.univ.image eig).min' (univ_nonempty.image _)
  have hεmem : ε∈Finset.univ.image eig := min'_mem _ _
  have hε : 0<ε := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hεmem
    rw [←hi]
    exact hM.eigenvalues_pos i
  refine ⟨ε,hε,?_⟩
  have hbound (i : ι) : ε≤eig i := min'_le _ _ (mem_image_of_mem eig (mem_univ _))
  let U := spectralU hM.isHermitian
  have hU : U*Uᴴ=1 := spectralU_right hM.isHermitian
  have hD : (diagonal (fun i => ((eig i-ε:ℝ):ℂ))).PosSemidef := by
    exact Matrix.posSemidef_diagonal_iff.mpr (fun i => RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hbound i)))
  have he : M-ε • (1 : Mat ι)=U*diagonal (fun i => ((eig i-ε:ℝ):ℂ))*Uᴴ := by
    have hd : diagonal (fun i => ((eig i-ε:ℝ):ℂ))=diagonal (fun i => (eig i:ℂ))-ε • (1:Mat ι) := by
      ext i j
      by_cases hij : i=j <;> simp [Matrix.diagonal,hij,Complex.real_smul]
    rw [hd,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU]
    exact congrArg (fun A => A-ε • (1:Mat ι)) (spectralU_diagonal hM.isHermitian)
  rw [Matrix.le_iff,he]
  simpa only [Matrix.conjTranspose_conjTranspose] using hD.conjTranspose_mul_mul_same Uᴴ

lemma positive_line_open (M X : Mat ι) (hM : M.PosDef) (hR : (M+X).PosDef) :
    ∃ s : Set ℝ, IsOpen s ∧ Set.Icc (0:ℝ) 1 ⊆ s ∧ ∀ t∈s,(M+t • X).PosDef := by
  have hX : X.IsHermitian := by
    have he : (M+X-M).IsHermitian := hR.isHermitian.sub hM.isHermitian
    simpa only [add_sub_cancel_left] using he
  obtain ⟨a,ha,ha'⟩ := positive_floor M hM
  obtain ⟨b,hb,hb'⟩ := positive_floor (M+X) hR
  let ε := min a b
  have hε : 0<ε := lt_min ha hb
  have hm : ε • (1:Mat ι)≤M :=
    (smul_le_smul_of_nonneg_right (min_le_left _ _) (Matrix.PosSemidef.one.nonneg)).trans ha'
  have hr : ε • (1:Mat ι)≤M+X :=
    (smul_le_smul_of_nonneg_right (min_le_right _ _) (Matrix.PosSemidef.one.nonneg)).trans hb'
  have hnorm : X≤‖X‖ • (1 : Mat ι) := by
    have h := hX.isSelfAdjoint.le_algebraMap_norm_self
    rwa [Algebra.algebraMap_eq_smul_one] at h
  have hneg : -X≤‖X‖ • (1 : Mat ι) := by
    have h := hX.neg.isSelfAdjoint.le_algebraMap_norm_self
    rw [norm_neg,Algebra.algebraMap_eq_smul_one] at h
    exact h
  let δ := ε/(2*(‖X‖+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  let s := Set.Ioo (-δ) (1+δ)
  refine ⟨s,isOpen_Ioo,?_,?_⟩
  · intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  intro t ht
  have hbound : (ε/2) • (1:Mat ι)≤M+t • X := by
    have hδnorm : δ*‖X‖ ≤ ε/2 := by
      dsimp [δ]
      have hn : 0<2*(‖X‖+1) := by positivity
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hn).mpr
      nlinarith [norm_nonneg X]
    by_cases ht0 : t<0
    · have h := smul_le_smul_of_nonneg_left hnorm (by linarith : 0≤-t)
      have h1 : t • (‖X‖ • (1:Mat ι)) ≤ t • X := by
        have hh := neg_le_neg h
        simpa only [neg_smul,neg_neg] using hh
      have htδ : -δ<t := ht.1
      have hcoef : ε/2≤ε+t*‖X‖ := by
        nlinarith only [hδnorm,mul_le_mul_of_nonneg_right htδ.le (norm_nonneg X)]
      have htwo := add_le_add hm h1
      rw [smul_smul,←add_smul] at htwo
      exact (smul_le_smul_of_nonneg_right hcoef Matrix.PosSemidef.one.nonneg).trans htwo
    · by_cases ht1 : t≤1
      · have h1 := smul_le_smul_of_nonneg_left hm (sub_nonneg.mpr ht1)
        have h2 := smul_le_smul_of_nonneg_left hr (le_of_not_gt ht0)
        have hh := add_le_add h1 h2
        have he : (1-t) • M+t • (M+X)=M+t • X := by module
        rw [smul_smul,smul_smul,←add_smul,show (1-t)*ε+t*ε=ε by ring,he] at hh
        exact (smul_le_smul_of_nonneg_right (by linarith : ε/2≤ε) Matrix.PosSemidef.one.nonneg).trans hh
      · have h1 := smul_le_smul_of_nonneg_left hneg (by linarith : 0≤t-1)
        have h2 : (-(t-1)*‖X‖) • (1:Mat ι)≤(t-1) • X := by
          have hh := neg_le_neg h1
          simpa only [smul_neg,smul_smul,neg_neg,neg_smul,neg_mul] using hh
        have htδ : t<1+δ := ht.2
        have hc : ε/2≤ε+(-(t-1)*‖X‖) := by
          nlinarith only [hδnorm,mul_le_mul_of_nonneg_right (show t-1≤δ by linarith) (norm_nonneg X)]
        have hh := add_le_add hr h2
        rw [←add_smul,show M+X+(t-1) • X=M+t • X by module] at hh
        exact (smul_le_smul_of_nonneg_right hc Matrix.PosSemidef.one.nonneg).trans hh
  have hpos : ((ε/2) • (1 : Mat ι)).PosDef := Matrix.PosDef.one.smul (by positivity)
  exact (hpos.isStrictlyPositive.of_le hbound).posDef

end SDPI

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound

lemma traceRight_add {a b : Type} [Fintype b] (R S : Mat (a×b)) :
    qsdpiTraceRight (R+S)=qsdpiTraceRight R+qsdpiTraceRight S := by
  ext i j; simp [qsdpiTraceRight,Finset.sum_add_distrib]

lemma traceLeft_add {a b : Type} [Fintype a] (R S : Mat (a×b)) :
    qsdpiTraceLeft (R+S)=qsdpiTraceLeft R+qsdpiTraceLeft S := by
  ext i j; simp [qsdpiTraceLeft,Finset.sum_add_distrib]

lemma traceRight_smul {a b : Type} [Fintype b] (p : ℝ) (R : Mat (a×b)) :
    qsdpiTraceRight (p • R)=p • qsdpiTraceRight R := by
  ext i j; simp [qsdpiTraceRight,Finset.smul_sum]

lemma traceLeft_smul {a b : Type} [Fintype a] (p : ℝ) (R : Mat (a×b)) :
    qsdpiTraceLeft (p • R)=p • qsdpiTraceLeft R := by
  ext i j; simp [qsdpiTraceLeft,Finset.smul_sum]

lemma dep_marginals {a : Type} [Fintype a] [DecidableEq a] (R : Mat (a×Fin 8)) (htr : R.trace=1) :
    qsdpiTraceRight (qsdpiApplyRight depChannel R)=qsdpiTraceRight R ∧
    qsdpiTraceLeft (qsdpiApplyRight depChannel R)=(1/4:ℝ) • qsdpiTraceLeft R+(3/32:ℝ) • (1:Mat (Fin 8)) := by
  rw [dep_apply,traceRight_add,traceLeft_add,traceRight_smul,traceRight_smul,traceLeft_smul,traceLeft_smul,
    traceRight_tensor,traceLeft_tensor,traceRight_trace,htr,one_smul]
  constructor
  · rw [Matrix.trace_one,Fintype.card_fin]
    change (1/4:ℝ) • qsdpiTraceRight R+(3/32:ℝ) • ((8:ℂ) • qsdpiTraceRight R)=_
    have he : (8:ℂ) • qsdpiTraceRight R=(8:ℝ) • qsdpiTraceRight R := rfl
    rw [he,smul_smul,←add_smul]
    norm_num
  · rfl

lemma dep_trace {a : Type} [Fintype a] [DecidableEq a] (R : Mat (a×Fin 8)) (htr : R.trace=1) :
    (qsdpiApplyRight depChannel R).trace=1 := by
  rw [←traceRight_trace,(dep_marginals R htr).1,traceRight_trace,htr]

lemma dep_psd {a : Type} [Fintype a] [DecidableEq a] (R : Mat (a×Fin 8)) (hR : R.PosSemidef) :
    (qsdpiApplyRight depChannel R).PosSemidef := by
  rw [dep_apply]
  exact (hR.smul (by norm_num)).add (((traceRight_psd R hR).kronecker Matrix.PosSemidef.one).smul (by norm_num))

lemma dep_pos {a : Type} [Fintype a] [DecidableEq a] (R : Mat (a×Fin 8)) (hR : R.PosDef) :
    (qsdpiApplyRight depChannel R).PosDef := by
  rw [dep_apply]
  exact (hR.smul (by norm_num)).add_posSemidef (((traceRight_psd R hR.posSemidef).kronecker Matrix.PosSemidef.one).smul (by norm_num))

lemma dep_bound_positive (R : Mat (Fin 2×Fin 8)) (hR : R.PosDef) (htr : R.trace=1) :
    qsdpiMI (qsdpiApplyRight depChannel R)≤(4/19:ℝ)*qsdpiMI R := by
  let A := qsdpiTraceRight R
  let B := qsdpiTraceLeft R
  let M : Mat (Fin 2×Fin 8) := A⊗ₖB
  let X := R-M
  let W := A⊗ₖ(1 : Mat (Fin 8))
  let N := (1/4:ℝ) • M+(3/32:ℝ) • W
  let R' := qsdpiApplyRight depChannel R
  have hA := traceRight_pos R hR
  have hB := traceLeft_pos R hR
  have hM : M.PosDef := hA.kronecker hB
  have hW : W.PosDef := hA.kronecker Matrix.PosDef.one
  have hX : X.IsHermitian := hR.isHermitian.sub hM.isHermitian
  have hN : N.PosDef := (hM.smul (by norm_num)).add_posSemidef (hW.posSemidef.smul (by norm_num))
  have hR' : R'.PosDef := dep_pos R hR
  have hR'form : R'=(1/4:ℝ) • R+(3/32:ℝ) • W := dep_apply R
  have hprod' : qsdpiTraceRight R' ⊗ₖ qsdpiTraceLeft R'=N := by
    rw [(dep_marginals R htr).1,(dep_marginals R htr).2]
    rw [Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.kronecker_smul]
  have hX' : R'-N=(1/4:ℝ) • X := by
    rw [hR'form]
    unfold N X
    module
  have hRend : M+X=R := by simp [X]
  have hR'end : N+(1/4:ℝ) • X=R' := by rw [←hX']; simp
  obtain ⟨s,hs,hsub,hpos⟩ := positive_line_open M X hM (hRend.symm ▸ hR)
  obtain ⟨u,hu,husub,hupos⟩ := positive_line_open N ((1/4:ℝ) • X) hN (hR'end.symm ▸ hR')
  have hRb : R≤(2:ℝ) • W := rank_bound R hR.posSemidef
  have hBb : B≤(1 : Mat (Fin 8)) := by
    have ht : B.trace=1 := (traceLeft_trace R).trans htr
    have hh := psd_le_trace_identity B hB.posSemidef
    rw [ht,Complex.one_re,one_smul] at hh
    exact hh
  have hMb : M≤W := by
    rw [Matrix.le_iff]
    change (A⊗ₖ (1:Mat (Fin 8))-A⊗ₖB).PosSemidef
    have hh := hA.posSemidef.kronecker (Matrix.le_iff.mp hBb)
    have he : A ⊗ₖ ((1:Mat (Fin 8))-B)=A⊗ₖ(1:Mat (Fin 8))-A⊗ₖB := by
      ext i j; simp [Matrix.kroneckerMap_apply,mul_sub]
    rwa [he] at hh
  have hMb' : M≤(2:ℝ) • W := hMb.trans (by
    conv_lhs => rw [←one_smul ℝ W]
    exact smul_le_smul_of_nonneg_right (by norm_num) hW.posSemidef.nonneg)
  have hcomp (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      (19/64:ℝ) • (M+t • X)≤N+t • ((1/4:ℝ) • X) := by
    have hL : M+t • X≤(2:ℝ) • W := by
      have h := add_le_add (smul_le_smul_of_nonneg_left hMb' (sub_nonneg.mpr ht.2))
        (smul_le_smul_of_nonneg_left hRb ht.1)
      rw [smul_smul,smul_smul,←add_smul,show (1-t)*2+t*2=2 by ring] at h
      have he : (1-t) • M+t • R=M+t • X := by unfold X; module
      rwa [he] at h
    have h := smul_le_smul_of_nonneg_left hL (by norm_num : 0≤(3/64:ℝ))
    rw [smul_smul,show (3/64:ℝ)*2=3/32 by norm_num] at h
    have hh := add_le_add_right h ((1/4:ℝ) • (M+t • X))
    have he1 : (1/4:ℝ) • (M+t • X)+(3/64:ℝ) • (M+t • X)=(19/64:ℝ) • (M+t • X) := by module
    have he2 : (1/4:ℝ) • (M+t • X)+(3/32:ℝ) • W=N+t • ((1/4:ℝ) • X) := by unfold N; module
    rwa [he1,he2] at hh
  have hh (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      entropyHessian N ((1/4:ℝ) • X) t≤(4/19:ℝ)*entropyHessian M X t := by
    have h := line_hessian_compare M N X (1/4) (19/64) (by norm_num) t
      (hpos t (hsub ht)) (hupos t (husub ht)) hX (hcomp t ht)
    convert h using 1
    norm_num
  have hcmp := tangentGap_compare M N X (1/4) (4/19) (s∩u) (hs.inter hu)
    (fun t ht => ⟨hsub ht,husub ht⟩)
    (fun t ht => hpos t ht.1) (fun t ht => hupos t ht.2) hh
  have hmi := mi_gap R hR htr
  have hmi' := mi_gap R' hR' (dep_trace R htr)
  change qsdpiMI R=entropyLine M X 1-entropyLine M X 0-entropyGradient M X 0 at hmi
  dsimp only at hmi'
  rw [hprod',hX'] at hmi'
  rw [←hmi,←hmi'] at hcmp
  exact hcmp

end SDPI

open Set
namespace SDPI

noncomputable def bellGap (t : ℝ) : ℝ :=
  (1/2+t)*Real.log (1/2+t)+(1/2-t)*Real.log (1/2-t)-Real.log (1/2)

noncomputable def bellSlope (t : ℝ) : ℝ :=
  Real.log (1/2+t)-Real.log (1/2-t)

lemma bellGap_derivative (t : ℝ) (ht : t∈Set.Ioo (-(1/2):ℝ) (1/2)) :
    HasDerivAt bellGap (bellSlope t) t := by
  have h₁ := (hasDerivAt_id' t).const_add (1/2)
  have h₂ := (hasDerivAt_id' t).const_sub (1/2)
  have h₁' : 1/2+t≠0 := by linarith [ht.1]
  have h₂' : 1/2-t≠0 := by linarith [ht.2]
  convert ((h₁.mul (h₁.log h₁')).add (h₂.mul (h₂.log h₂'))).sub_const (Real.log (1/2)) using 1
  · rfl
  · unfold bellSlope
    have hplus : (1/2+t)*(1/(1/2+t))=1 := by
      rw [←mul_div_assoc,mul_one,div_self h₁']
    have hminus : (1/2-t)*((-1)/(1/2-t))= -1 := by
      rw [←mul_div_assoc,mul_comm (1/2-t) (-1),mul_div_cancel_right₀ _ h₂']
    rw [hplus,hminus]
    ring

lemma bellSlope_derivative (t : ℝ) (ht : t∈Set.Ioo (-(1/2):ℝ) (1/2)) :
    HasDerivAt bellSlope (4/(1-4*t^2)) t := by
  have h₁ := (hasDerivAt_id' t).const_add (1/2)
  have h₂ := (hasDerivAt_id' t).const_sub (1/2)
  have h₁' : 1/2+t≠0 := by linarith [ht.1]
  have h₂' : 1/2-t≠0 := by linarith [ht.2]
  have hd : 1-4*t^2 ≠ 0 := by
    have hh : 0 < (1/2+t)*(1/2-t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
    nlinarith
  convert (h₁.log h₁').sub (h₂.log h₂') using 1
  · rfl
  · change _ = 1/(1/2+t)-(-1)/(1/2-t)
    have hplus : 1+t*2≠0 := by intro h; apply h₁'; linarith
    have hminus : 1-t*2≠0 := by intro h; apply h₂'; linarith
    field_simp [h₁',h₂',hd,hplus,hminus]
    <;> ring

lemma monotone_from_derivative (f g : ℝ→ℝ) (a b : ℝ)
    (hf : ∀ t∈Set.Icc a b, HasDerivAt f (g t) t) (hg : ∀ t∈Set.Icc a b, 0≤g t) :
    MonotoneOn f (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
  · intro t ht
    exact (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have h := interior_subset ht
    rw [(hf t h).deriv]
    exact hg t h

lemma derivative_comparison (f g h : ℝ→ℝ) (a : ℝ) (ha : 0≤a)
    (hf : ∀ t∈Set.Icc 0 a, HasDerivAt f (g t) t) (hg : ∀ t∈Set.Icc 0 a, HasDerivAt g (h t) t)
    (h₀ : g 0=0) (hh : ∀ t∈Set.Icc 0 a, 0≤h t) : f 0≤f a := by
  have h₁ : (0:ℝ)∈Set.Icc 0 a := ⟨le_rfl,ha⟩
  have h₂ : a∈Set.Icc 0 a := ⟨ha,le_rfl⟩
  have hm := monotone_from_derivative g h 0 a hg hh
  have hfm := monotone_from_derivative f g 0 a hf (fun t ht => h₀ ▸ hm h₁ ht ht.1)
  exact hfm h₁ h₂ ha

lemma bellGap_bounds (t : ℝ) (ht : 0≤t) (ht' : t≤1/8) :
    2*t^2 ≤ bellGap t ∧ bellGap t ≤ (32/15)*t^2 := by
  have hmem (u : ℝ) (hu : u∈Set.Icc (0:ℝ) t) : u∈Set.Ioo (-(1/2):ℝ) (1/2) :=
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hdiff (a : ℝ) (u : ℝ) :
      HasDerivAt (fun v : ℝ => a*v^2) (2*a*u) u := by
    convert ((hasDerivAt_id' u).pow 2).const_mul a using 1 <;> norm_num <;> ring
  have hgrad (a : ℝ) (u : ℝ) :
      HasDerivAt (fun v : ℝ => 2*a*v) (2*a) u := by
    simpa using (hasDerivAt_id' u).const_mul (2*a)
  have hb (u : ℝ) (hu : u∈Set.Icc (0:ℝ) t) : 15/16 ≤ 1-4*u^2 := by
    have hu' : u≤1/8 := hu.2.trans ht'
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0≤u+1/8 by linarith [hu.1])]
  have hb' (u : ℝ) (hu : u∈Set.Icc (0:ℝ) t) : 0 < 1-4*u^2 :=
    (by norm_num : (0:ℝ)<15/16).trans_le (hb u hu)
  have hz : bellGap 0=0 := by unfold bellGap; ring
  have hsz : bellSlope 0=0 := by simp [bellSlope]
  constructor
  · have h := derivative_comparison
      (fun v => bellGap v-(2:ℝ)*v^2) (fun v => bellSlope v-2*2*v)
      (fun v => 4/(1-4*v^2)-2*2) t ht
      (fun u hu => (bellGap_derivative u (hmem u hu)).sub (hdiff 2 u))
      (fun u hu => (bellSlope_derivative u (hmem u hu)).sub (hgrad 2 u))
      (by simp [hsz]) (fun u hu => by
        apply sub_nonneg.mpr
        rw [le_div_iff₀ (hb' u hu)]
        nlinarith [sq_nonneg u])
    simpa [hz,sub_nonneg] using h
  · have h := derivative_comparison
      (fun v => (32/15:ℝ)*v^2-bellGap v) (fun v => 2*(32/15)*v-bellSlope v)
      (fun v => 2*(32/15)-4/(1-4*v^2)) t ht
      (fun u hu => (hdiff (32/15) u).sub (bellGap_derivative u (hmem u hu)))
      (fun u hu => (hgrad (32/15) u).sub (bellSlope_derivative u (hmem u hu)))
      (by simp [hsz]) (fun u hu => by
        apply sub_nonneg.mpr
        rw [div_le_iff₀ (hb' u hu)]
        nlinarith [hb u hu])
    simpa [hz,sub_nonneg] using h

lemma scalar_witness :
    let c : ℝ := 35/128
    let p : ℝ := 1/4
    let t : ℝ := 1/8
    0<bellGap t ∧ 4/19 < c*bellGap (p*t/c)/bellGap t := by
  dsimp only
  have h := bellGap_bounds (1/8) (by norm_num) (by norm_num)
  have ho := bellGap_bounds ((1/4)*(1/8)/(35/128)) (by norm_num) (by norm_num)
  have hn : 0<bellGap (1/8) := (by norm_num : 0 < 2*(1/8:ℝ)^2).trans_le h.1
  refine ⟨hn,(lt_div_iff₀ hn).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 4/19),
    mul_le_mul_of_nonneg_left ho.1 (by norm_num : (0:ℝ) ≤ 35/128)]

end SDPI

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound

abbrev BC := Fin 8 × Fin 8

noncomputable def bellVec (z : Bool) : BC→ℂ :=
  fun (i,j) => if i=j then ((1/Real.sqrt 8:ℝ):ℂ) *
    (if z=true ∧ i.val ≥ 4 then -1 else 1) else 0

noncomputable def bellProj (z : Bool) : Mat BC :=
  vecMulVec (bellVec z) (star (bellVec z))

lemma bellProj_psd (z : Bool) : (bellProj z).PosSemidef :=
  posSemidef_vecMulVec_self_star _

lemma bellVec_inner (z w : Bool) :
    star (bellVec z) ⬝ᵥ bellVec w = if z=w then 1 else 0 := by
  have h : (Real.sqrt 8)^2 = (8:ℝ) := Real.sq_sqrt (by norm_num)
  have h' : Real.sqrt 8≠0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<8)).ne'
  have hC : ((Real.sqrt 8:ℝ):ℂ)^2 = 8 := by exact_mod_cast h
  have hC' : ((Real.sqrt 8:ℝ):ℂ)≠0 := by exact_mod_cast h'
  cases z <;> cases w <;>
    simp [dotProduct,bellVec,Fintype.sum_prod_type,Pi.star_apply,apply_ite (starRingEnd ℂ),map_mul,map_div₀]
  all_goals
    norm_num [Fin.sum_univ_eight] <;> field_simp [hC'] <;> norm_num [hC]

lemma bellProj_mul (z w : Bool) :
    bellProj z * bellProj w = if z=w then bellProj z else 0 := by
  ext i j
  simp only [bellProj,Matrix.mul_apply,Matrix.vecMulVec_apply]
  have h : (∑ k : BC, (bellVec z i * star (bellVec z) k) *
      (bellVec w k * star (bellVec w) j)) =
      bellVec z i * (star (bellVec z) ⬝ᵥ bellVec w) * star (bellVec w) j := by
    simp only [dotProduct,Pi.star_apply,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  change (∑ k : BC, (bellVec z i * star (bellVec z) k) * (bellVec w k * star (bellVec w) j)) = _
  rw [h,bellVec_inner]
  by_cases hz : z=w
  · subst w; simp [Matrix.vecMulVec_apply]
  · simp [hz]

lemma bellProj_trace (z : Bool) : (bellProj z).trace=1 := by
  rw [bellProj,Matrix.trace_vecMulVec,dotProduct_comm,bellVec_inner]
  simp

lemma bellProj_marginal (z : Bool) :
    qsdpiTraceRight (bellProj z)=(1/8:ℝ) • (1 : Mat (Fin 8)) := by
  have h : (Real.sqrt 8)^2 = (8:ℝ) := Real.sq_sqrt (by norm_num)
  have hC : ((Real.sqrt 8:ℝ):ℂ)^2 = 8 := by exact_mod_cast h
  have hC' : ((Real.sqrt 8:ℝ):ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<8)).ne'
  ext i j
  change (∑ k : Fin 8,bellVec z (i,k)*star (bellVec z (j,k))) =
    ((1/8:ℝ) • (1 : Mat (Fin 8))) i j
  by_cases hij : i=j
  · subst j
    simp only [bellVec,apply_ite (starRingEnd ℂ),map_zero,map_mul,map_div₀,
      star_one,Complex.star_def,Complex.conj_ofReal]
    simp only [ite_mul, mul_ite, mul_zero,zero_mul,ite_self]
    rw [Finset.sum_eq_single i]
    · simp only [if_true,Matrix.smul_apply,Matrix.one_apply,Complex.real_smul]
      split <;> simp [Complex.conj_ofReal] <;> field_simp [hC'] <;> norm_num [hC,pow_two]
    · intro b _ hb; simp [hb,Ne.symm hb]
    · simp
  · have hh (k : Fin 8) : ¬(i=k ∧ j=k) := fun h => hij (h.1.trans h.2.symm)
    trans ∑ k : Fin 8, (0:ℂ)
    · apply sum_congr rfl
      intro k _
      by_cases hi : i=k <;> by_cases hj : j=k <;> simp_all [bellVec,hh]
    · simp [Matrix.one_apply,hij]

end SDPI

open Matrix Finset Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace SDPI
open LiuBound

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma projection_cfc (P : κ→Mat ι) (hstar : ∀ j, (P j).IsHermitian)
    (hprod : ∀ i j,P i*P j=if i=j then P i else 0) (hsum : ∑ i,P i=1)
    (v : κ→ℝ) (f : ℝ→ℝ) :
    cfc f (∑ i,(v i:ℂ) • P i) = ∑ i,(f (v i):ℂ) • P i := by
  let φ : (κ→ℂ) →⋆ₐ[ℂ] Mat ι :=
    { toFun := fun z => ∑ i,z i • P i
      map_one' := by simp [hsum]
      map_mul' := by
        intro x y
        simp only [Pi.mul_apply,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
        simp_rw [hprod,smul_ite,smul_zero]
        simp [mul_comm]
      map_zero' := by simp
      map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
      commutes' := by intro c; simp [←Finset.smul_sum,hsum,Algebra.algebraMap_eq_smul_one]
      map_star' := by
        intro x
        change _ = (∑ i,x i • P i)ᴴ
        change _ = Matrix.conjTransposeAddEquiv ι ι ℂ (∑ i,x i • P i)
        rw [map_sum]
        change _ = ∑ i,(x i • P i)ᴴ
        simp [Matrix.conjTranspose_smul,Pi.star_apply,fun i => (hstar i).eq] }
  let z : κ→ℂ := fun j => v j
  let g : ℂ→ℂ := fun x => f x.re
  have hz : IsSelfAdjoint z := by ext i; simp [z]
  have hφz : IsSelfAdjoint (φ z) := by
    change star (φ z)=φ z
    rw [←map_star,show star z=z from hz]
  have hspec : spectrum ℂ z = Set.range z := by
    rw [Pi.spectrum_eq]
    simp_rw [show ∀ i, spectrum ℂ (z i)={z i} from fun i => spectrum.scalar_eq (z i)]
    ext x
    simp [eq_comm]
  have hf : ContinuousOn g (spectrum ℂ z) := by
    rw [hspec]
    exact (Set.finite_range _).continuousOn _
  have hmap := φ.map_cfc g z hf (by fun_prop) hz.isStarNormal hφz.isStarNormal
  have hp : cfc g z = fun i => g (z i) := by
    have hh := cfc_map_pi (S:=ℂ) g z (by rw [←Pi.spectrum_eq]; exact hf)
      hz.isStarNormal (fun i => ⟨Commute.all _ _⟩)
    rw [hh]
    funext i
    change cfc g (algebraMap ℂ ℂ (z i))=_
    rw [cfc_algebraMap]
    rfl
  rw [hp] at hmap
  change cfc f (φ z)=φ (fun i => g (z i))
  rw [cfc_real_eq_complex f hφz]
  exact hmap.symm

lemma projection_entropy (P : κ→Mat ι) (hstar : ∀ j, (P j).IsHermitian)
    (hprod : ∀ i j,P i*P j=if i=j then P i else 0) (hsum : ∑ i,P i=1)
    (v : κ→ℝ) :
    negEntropy (∑ i,(v i:ℂ) • P i)=∑ i,(v i*Real.log (v i))*(trace (P i)).re := by
  unfold negEntropy
  rw [projection_cfc P hstar hprod hsum]
  simp [Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum,Complex.mul_re]

end SDPI

open Matrix Set Filter Topology Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma traceRight_hermitian (R : Mat (a×b)) (hR : R.IsHermitian) :
    (qsdpiTraceRight R).IsHermitian := by
  ext i j
  change star (∑ k : b,R (j,k) (i,k))=∑ k : b,R (i,k) (j,k)
  change (starRingEnd ℂ) (∑ k, R _ _) = _
  rw [map_sum]
  exact sum_congr rfl (fun k _ => hR.apply _ _)

lemma traceLeft_hermitian (R : Mat (a×b)) (hR : R.IsHermitian) :
    (qsdpiTraceLeft R).IsHermitian := by
  ext i j
  change star (∑ k : a,R (k,j) (k,i))=∑ k : a,R (k,i) (k,j)
  change (starRingEnd ℂ) (∑ k, R _ _) = _
  rw [map_sum]
  exact sum_congr rfl (fun k _ => hR.apply _ _)

lemma traceRight_cont {Z : Type*} [TopologicalSpace Z] (R : Z→Mat (a×b)) (hR : Continuous R) :
    Continuous (fun z => qsdpiTraceRight (R z)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_finset_sum _ (fun k _ => hR.matrix_elem _ _)

lemma traceLeft_cont {Z : Type*} [TopologicalSpace Z] (R : Z→Mat (a×b)) (hR : Continuous R) :
    Continuous (fun z => qsdpiTraceLeft (R z)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_finset_sum _ (fun k _ => hR.matrix_elem _ _)

lemma mi_cont {Z : Type*} [TopologicalSpace Z] (R : Z→Mat (a×b))
    (hR : ∀ z,(R z).IsHermitian) (hcont : Continuous R) :
    Continuous (fun z => qsdpiMI (R z)) := by
  have he : (fun z => qsdpiMI (R z)) = fun z =>
      -negEntropy (qsdpiTraceRight (R z)) + -negEntropy (qsdpiTraceLeft (R z)) - -negEntropy (R z) := by
    funext z
    unfold qsdpiMI
    rw [entropy_eq _ (traceRight_hermitian _ (hR z)),entropy_eq _ (traceLeft_hermitian _ (hR z)),
      entropy_eq _ (hR z)]
  rw [he]
  exact (((negEntropy_cont _ (fun z => traceRight_hermitian _ (hR z)) (traceRight_cont R hcont)).neg).add
    ((negEntropy_cont _ (fun z => traceLeft_hermitian _ (hR z)) (traceLeft_cont R hcont)).neg)).sub
    ((negEntropy_cont R hR hcont).neg)

lemma dep_bound (R : Mat (Fin 2×Fin 8)) (hR : R.PosSemidef) (htr : R.trace=1) :
    qsdpiMI (qsdpiApplyRight depChannel R)≤(4/19:ℝ)*qsdpiMI R := by
  let T := (1/16:ℝ) • (1 : Mat (Fin 2×Fin 8))
  let F := fun t : ℝ => (1-t) • R+t • T
  have hT : T.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have ht : T.trace=1 := by
    simp [T,Matrix.trace_smul,Matrix.trace_one,Fintype.card_prod,Fintype.card_fin,Complex.real_smul]
  have hFherm (t : ℝ) : (F t).IsHermitian :=
    (hR.isHermitian.smul (k:=1-t) (by rfl)).add (hT.isHermitian.smul (k:=t) (by rfl))
  have hFcont : Continuous F := by unfold F; fun_prop
  have hGherm (t : ℝ) : (qsdpiApplyRight depChannel (F t)).IsHermitian := by
    rw [dep_apply]
    have hh : (qsdpiTraceRight (F t) ⊗ₖ (1:Mat (Fin 8))).IsHermitian := by
      change (_ ⊗ₖ _)ᴴ = _
      rw [Matrix.conjTranspose_kronecker,(traceRight_hermitian _ (hFherm t)).eq,Matrix.conjTranspose_one]
    exact ((hFherm t).smul (k:=(1/4:ℝ)) (by rfl)).add
      (hh.smul (k:=(3/32:ℝ)) (by rfl))
  have hGcont : Continuous (fun t => qsdpiApplyRight depChannel (F t)) := by
    simp_rw [dep_apply]
    have hK : Continuous (fun t => qsdpiTraceRight (F t) ⊗ₖ (1 : Mat (Fin 8))) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact ((traceRight_cont F hFcont).matrix_elem _ _).mul continuous_const
    exact ((continuous_const : Continuous (fun _ : ℝ => (1/4:ℝ))).smul hFcont).add ((continuous_const : Continuous (fun _ : ℝ => (3/32:ℝ))).smul hK)
  have hf := mi_cont F hFherm hFcont
  have hg := mi_cont (fun t => qsdpiApplyRight depChannel (F t)) hGherm hGcont
  have hp (t : ℝ) (h : t∈Set.Ioo (0:ℝ) 1) :
      qsdpiMI (qsdpiApplyRight depChannel (F t))≤(4/19:ℝ)*qsdpiMI (F t) := by
    apply dep_bound_positive
    · have hp := (hT.smul h.1).add_posSemidef (hR.smul (sub_nonneg.mpr h.2.le))
      simpa [F,add_comm] using hp
    · unfold F
      rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,htr,ht]
      simp [Complex.real_smul]
  have h0 : F 0=R := by simp [F]
  have hlim : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have h := le_of_tendsto_of_tendsto (hg.continuousAt.continuousWithinAt) ((hf.const_mul _).continuousAt.continuousWithinAt)
    (hlim.mono hp)
  simpa only [h0] using h

end SDPI

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound

noncomputable def bellBasis (i : Fin 3) : Mat BC :=
  if i=0 then bellProj false else if i=1 then bellProj true
  else 1-bellProj false-bellProj true

lemma bellBasis_herm (i : Fin 3) : (bellBasis i).IsHermitian := by
  fin_cases i <;> simp [bellBasis]
  · exact (bellProj_psd false).isHermitian
  · exact (bellProj_psd true).isHermitian
  · exact (Matrix.isHermitian_one.sub (bellProj_psd false).isHermitian).sub (bellProj_psd true).isHermitian

lemma bellBasis_prod (i j : Fin 3) :
    bellBasis i * bellBasis j = if i=j then bellBasis i else 0 := by
  fin_cases i <;> fin_cases j <;>
  simp [bellBasis,sub_mul,mul_sub,bellProj_mul] <;> abel

lemma bellBasis_sum : ∑ i, bellBasis i=1 := by
  simp [Fin.sum_univ_three,bellBasis]

lemma bellBasis_trace (i : Fin 3) :
    (bellBasis i).trace = if i=2 then 62 else 1 := by
  fin_cases i <;> norm_num [bellBasis,bellProj_trace,Matrix.trace_sub,Matrix.trace_one,
    Fintype.card_prod,Fintype.card_fin]

variable {X : Type} [Fintype X] [DecidableEq X]

def coord (a : Fin 2) : Mat (Fin 2) := Matrix.diagonal fun i => if i=a then 1 else 0

lemma coord_mul (a b : Fin 2) : coord a * coord b = if a=b then coord a else 0 := by
  rw [coord,coord,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : a=b <;> by_cases hi : i=a <;> by_cases hj : i=j <;>
    simp_all [Matrix.diagonal_apply,coord,eq_comm]

lemma coord_star (a : Fin 2) : (coord a).IsHermitian := by
  ext i j
  by_cases h : i=j <;> simp_all [coord,Matrix.diagonal_apply,Matrix.conjTranspose_apply,eq_comm]

lemma coord_trace (a : Fin 2) : (coord a).trace=1 := by
  simp [coord,Matrix.trace_diagonal]

lemma coord_sum : (∑ a : Fin 2,coord a)=1 := by
  ext i j
  by_cases h : i=j <;> simp_all [coord,Matrix.diagonal_apply,Matrix.sum_apply,Matrix.one_apply]

noncomputable def block (P : Mat X) (a : Fin 2) : Mat (Fin 2 × X) := coord a ⊗ₖ P

lemma block_star (P : Mat X) (hP : P.IsHermitian) (a : Fin 2) :
    (block P a).IsHermitian := by
  change (coord a⊗ₖP)ᴴ=_
  rw [Matrix.conjTranspose_kronecker,(coord_star a).eq,hP.eq]
  rfl

lemma block_trace (P : Mat X) (a : Fin 2) : (block P a).trace=P.trace := by
  rw [block,Matrix.trace_kronecker,coord_trace,one_mul]

lemma block_prod {J : Type} [DecidableEq J] (P : J→Mat X)
    (hP : ∀ i j,P i*P j=if i=j then P i else 0)
    (a b : Fin 2) (i j : J) :
    block (P i) a * block (P j) b = if (a,i)=(b,j) then block (P i) a else 0 := by
  rw [block,block,←Matrix.mul_kronecker_mul,coord_mul,hP]
  by_cases ha : a=b <;> by_cases hi : i=j <;> simp [ha,hi,block]

lemma block_sum {J : Type} [Fintype J] (P : J→Mat X) (hs : ∑ i,P i=1) :
    ∑ a : Fin 2,∑ j : J,block (P j) a=1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.sum_apply]
  change (∑ a' : Fin 2,∑ k : J, (coord a' a b * P k i j)) = _
  have h : ∑ k : J,P k i j=(1:Mat X) i j := by
    rw [←Matrix.sum_apply,hs]
  have hh : ∑ a' : Fin 2,coord a' a b=(1:Mat (Fin 2)) a b := by
    rw [←Matrix.sum_apply,coord_sum]
  simp_rw [←Finset.mul_sum,h,←Finset.sum_mul,hh]
  by_cases hab : a=b <;> by_cases hij : i=j <;>
    simp [Matrix.one_apply,hab,hij]

lemma block_entropy {J : Type} [Fintype J] [DecidableEq J] (P : J→Mat X)
    (hh : ∀ i,(P i).IsHermitian)
    (hp : ∀ i j,P i*P j=if i=j then P i else 0)
    (hs : ∑ i,P i=1) (v : Fin 2→J→ℝ) :
    negEntropy (∑ a : Fin 2,∑ j : J,(v a j:ℂ) • block (P j) a) =
      ∑ a : Fin 2,∑ j : J,(v a j*Real.log (v a j))*(trace (P j)).re := by
  let R : Fin 2 × J→Mat (Fin 2×X) := fun x => block (P x.2) x.1
  have h := projection_entropy R (fun i => block_star _ (hh i.2) _)
    (fun i j => block_prod P hp i.1 j.1 i.2 j.2)
    (by rw [Fintype.sum_prod_type]; exact block_sum P hs) (fun i => v i.1 i.2)
  simpa [Fintype.sum_prod_type,R,block_trace] using h

end SDPI

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def relabelStar (e : X ≃ Y) : Mat X →⋆ₐ[ℂ] Mat Y :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_one' := map_one (Matrix.reindexAlgEquiv ℂ ℂ e)
    map_zero' := map_zero (Matrix.reindexAlgEquiv ℂ ℂ e)
    map_star' := by intro M; rfl }

lemma relabel_herm (e : X ≃ Y) (M : Mat X) (hM : M.IsHermitian) :
    (relabelStar e M).IsHermitian := by
  change star (relabelStar e M) = relabelStar e M
  rw [←map_star,show star M=M from hM.eq]

lemma relabel_trace (e : X ≃ Y) (M : Mat X) :
    (relabelStar e M).trace=M.trace := by
  change (∑ i : Y,M (e.symm i) (e.symm i))=∑ i : X,M i i
  exact Equiv.sum_comp e.symm (fun i => M i i)

lemma relabel_entropy (e : X ≃ Y) (M : Mat X) (hM : M.IsHermitian) :
    negEntropy (relabelStar e M)=negEntropy M := by
  let φ := relabelStar e
  have h : (φ M).IsHermitian := relabel_herm e M hM
  have hmap := φ.map_cfc (fun z : ℝ => z*Real.log z) M
    Real.continuous_mul_log.continuousOn (by fun_prop)
    hM.isSelfAdjoint h.isSelfAdjoint
  change (trace (cfc (fun z : ℝ => z*Real.log z) (φ M))).re = _
  rw [←hmap]
  exact congrArg Complex.re (relabel_trace e _)

lemma relabel_psd (e : X ≃ Y) (M : Mat X) (hM : M.PosSemidef) :
    (relabelStar e M).PosSemidef := by
  change (M.submatrix e.symm e.symm).PosSemidef
  exact hM.submatrix _

lemma cfc_identity_entropy (x : ℝ) :
    negEntropy ((x:ℂ) • (1 : Mat X))=(Fintype.card X:ℝ)*x*Real.log x := by
  let P : Unit → Mat X := fun _ => 1
  have h := projection_entropy P (fun _ => Matrix.isHermitian_one)
    (fun i j => by cases i; cases j; simp [P])
    (by simp [P]) (fun _ => x)
  simpa [P,Matrix.trace_one,mul_assoc,mul_comm,mul_left_comm] using h

end SDPI

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
namespace SDPI
open LiuBound

noncomputable def bellWeight (c t : ℝ) (j : Fin 3) : ℝ :=
  if j=0 then c/2+t else if j=1 then c/2-t else (1-c)/62

noncomputable def bellMix (c t : ℝ) : Mat BC :=
  ∑ j : Fin 3, (bellWeight c t j : ℂ) • bellBasis j

lemma bellMix_form (c t : ℝ) :
    bellMix c t = ((c/2+t:ℝ):ℂ) • bellProj false +
      ((c/2-t:ℝ):ℂ) • bellProj true +
      (((1-c)/62:ℝ):ℂ) • (1-bellProj false-bellProj true) := by
  simp only [bellMix,bellWeight,Fin.sum_univ_three,bellBasis]
  push_cast
  rfl

lemma bellBasis_psd (j : Fin 3) : (bellBasis j).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (bellBasis j)
  rw [(bellBasis_herm j).eq,bellBasis_prod] at h
  simpa using h

lemma bellWeight_nonneg (c t : ℝ) (hc : c≤1) (ht₁ : -c/2≤t) (ht₂ : t≤c/2)
    (j : Fin 3) : 0≤bellWeight c t j := by
  fin_cases j <;> simp [bellWeight] <;> linarith

lemma bellMix_psd (c t : ℝ) (hc : c≤1) (ht₁ : -c/2≤t) (ht₂ : t≤c/2) :
    (bellMix c t).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro j hj
  change ((bellWeight c t j : ℂ) • bellBasis j).PosSemidef
  exact (bellBasis_psd j).smul (by exact_mod_cast bellWeight_nonneg c t hc ht₁ ht₂ j)

lemma bellMix_trace (c t : ℝ) : (bellMix c t).trace=1 := by
  rw [bellMix_form]
  simp [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one,bellProj_trace,
    Fintype.card_prod,Fintype.card_fin]
  ring

lemma traceRight_sub {A B : Type} [Fintype B] (M N : Matrix (A×B) (A×B) ℂ) :
    qsdpiTraceRight (M-N)=qsdpiTraceRight M-qsdpiTraceRight N := by
  ext i j
  simp [qsdpiTraceRight,Finset.sum_sub_distrib]

lemma traceRight_csmul {A B : Type} [Fintype B] (M : Matrix (A×B) (A×B) ℂ) (c : ℂ) :
    qsdpiTraceRight (c • M)=c • qsdpiTraceRight M := by
  ext i j
  simp [qsdpiTraceRight,Finset.mul_sum]

lemma traceRight_one {A B : Type} [Fintype B] [DecidableEq A] [DecidableEq B] :
    qsdpiTraceRight (1 : Matrix (A×B) (A×B) ℂ)=(Fintype.card B:ℂ) • (1:Matrix A A ℂ) := by
  ext i j
  by_cases h : i=j <;> simp [qsdpiTraceRight,Matrix.one_apply,h]

lemma bellMix_marginal (c t : ℝ) :
    qsdpiTraceRight (bellMix c t)=(1/8:ℝ) • (1:Mat (Fin 8)) := by
  rw [bellMix_form]
  simp only [traceRight_add,traceRight_sub,traceRight_csmul,traceRight_one,
    Fintype.card_fin,bellProj_marginal]
  rw [show (1/8:ℝ) • (1:Mat (Fin 8)) = ((1/8:ℝ):ℂ) • (1:Mat (Fin 8)) by
    ext i j; rfl]
  simp only [smul_sub,smul_smul,←add_smul,←sub_smul]
  congr 1
  push_cast
  ring

lemma bellMix_avg (c t : ℝ) :
    (1/2:ℂ) • bellMix c t+(1/2:ℂ) • bellMix c (-t)=bellMix c 0 := by
  rw [bellMix_form,bellMix_form,bellMix_form]
  module

lemma bellMix_entropy (c t : ℝ) :
    negEntropy (bellMix c t) =
      (c/2+t)*Real.log (c/2+t)+(c/2-t)*Real.log (c/2-t)+
      62*((1-c)/62*Real.log ((1-c)/62)) := by
  rw [bellMix,projection_entropy bellBasis bellBasis_herm bellBasis_prod bellBasis_sum]
  norm_num [Fin.sum_univ_three,bellWeight,bellBasis_trace]
  ring

abbrev ABC := (Fin 2×Fin 8)×Fin 8
def bellAssoc : ABC ≃ Fin 2×BC := Equiv.prodAssoc _ _ _

noncomputable def bellBlock (c t : ℝ) : Mat (Fin 2×BC) :=
    (1/2:ℂ) • block (bellMix c t) 0 + (1/2:ℂ) • block (bellMix c (-t)) 1

noncomputable def bellState (c t : ℝ) : Mat ABC := relabelStar bellAssoc.symm (bellBlock c t)

lemma block_psd (P : Mat BC) (hP : P.PosSemidef) (a : Fin 2) :
    (block P a).PosSemidef := by
  apply Matrix.PosSemidef.kronecker
  · have h := Matrix.posSemidef_conjTranspose_mul_self (coord a)
    rw [(coord_star a).eq,coord_mul] at h
    simpa using h
  · exact hP

lemma bellBlock_psd (c t : ℝ) (hc : c≤1) (ht₁ : -c/2≤t) (ht₂ : t≤c/2) :
    (bellBlock c t).PosSemidef := by
  unfold bellBlock
  apply Matrix.PosSemidef.add
  · exact (block_psd _ (bellMix_psd c t hc ht₁ ht₂) 0).smul (by norm_num [Complex.nonneg_iff])
  · exact (block_psd _ (bellMix_psd c (-t) hc (by linarith) (by linarith)) 1).smul (by norm_num [Complex.nonneg_iff])

lemma bellState_trace (c t : ℝ) : (bellState c t).trace=1 := by
  unfold bellState bellBlock
  rw [relabel_trace,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
    block_trace,block_trace,bellMix_trace,bellMix_trace]
  norm_num

lemma bellState_psd (c t : ℝ) (hc : c≤1) (ht₁ : -c/2≤t) (ht₂ : t≤c/2) :
    (bellState c t).PosSemidef :=
  relabel_psd _ _ (bellBlock_psd _ _ hc ht₁ ht₂)

end SDPI

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
namespace SDPI
open LiuBound

lemma bellState_apply (c t : ℝ) (a a' : Fin 2) (b b' k k' : Fin 8) :
    bellState c t ((a,b),k) ((a',b'),k') =
      if a=a' then (1/2:ℂ) * bellMix c (if a=0 then t else -t) (b,k) (b',k') else 0 := by
  change bellBlock c t (a,(b,k)) (a',(b',k'))=_
  fin_cases a <;> fin_cases a' <;>
    simp [bellBlock,block,coord,Matrix.diagonal_apply,Matrix.kroneckerMap_apply]

lemma bellState_AB (c t : ℝ) :
    qsdpiTraceRight (bellState c t)=((1/16:ℝ):ℂ) • (1 : Mat (Fin 2×Fin 8)) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  change (∑ k : Fin 8,bellState c t ((a,b),k) ((a',b'),k))=_
  simp_rw [bellState_apply]
  by_cases h : a=a'
  · subst a'
    simp only [ite_true,←Finset.mul_sum]
    have hM := congrArg (fun x : Mat (Fin 8) => x b b') (bellMix_marginal c (if a=0 then t else -t))
    change (∑ k : Fin 8,bellMix c (if a=0 then t else -t) (b,k) (b',k)) =
      _ at hM
    rw [hM]
    by_cases hb : b=b' <;> simp [hb,Matrix.one_apply,Complex.real_smul]
    <;> norm_num
  · simp [h,Matrix.one_apply]

lemma bellState_BC (c t : ℝ) :
    qsdpiTraceLeft ((bellState c t).submatrix bellAssoc.symm bellAssoc.symm) =
      bellMix c 0 := by
  ext ⟨b,k⟩ ⟨b',k'⟩
  change (∑ a : Fin 2,bellState c t ((a,b),k) ((a,b'),k'))=_
  simp_rw [bellState_apply,ite_true]
  rw [Fin.sum_univ_two]
  norm_num
  have h := congrArg (fun M : Mat BC => M (b,k) (b',k')) (bellMix_avg c t)
  exact h

lemma bellState_B (c t : ℝ) :
    qsdpiTraceRight (qsdpiTraceLeft ((bellState c t).submatrix bellAssoc.symm bellAssoc.symm)) =
      (1/8:ℝ) • (1 : Mat (Fin 8)) := by
  rw [bellState_BC,bellMix_marginal]

lemma bellMix_affine (c t : ℝ) :
    (1/4:ℂ) • bellMix c t+(3/256:ℂ) • (1:Mat BC) =
      bellMix (c/4+3/128) (t/4) := by
  rw [bellMix_form,bellMix_form]
  push_cast
  module

lemma bellState_depolarize (c t : ℝ) :
    qsdpiApplyRight depChannel (bellState c t)=bellState (c/4+3/128) (t/4) := by
  rw [dep_apply,bellState_AB]
  ext ⟨⟨a,b⟩,k⟩ ⟨⟨a',b'⟩,k'⟩
  simp only [Matrix.add_apply,Matrix.smul_apply,bellState_apply,Matrix.kroneckerMap_apply,
    Complex.real_smul,smul_eq_mul]
  by_cases ha : a=a'
  · subst a'
    simp only [ite_true]
    have h := congrArg (fun M : Mat BC => M (b,k) (b',k')) (bellMix_affine c (if a=0 then t else -t))
    have hh : (if a=0 then t/4 else -(t/4))=(if a=0 then t else -t)/4 := by split <;> ring
    rw [hh]
    simp [Matrix.add_apply,Matrix.smul_apply] at h
    rw [←h]
    by_cases hb : b=b' <;> by_cases hk : k=k' <;>
      simp [Matrix.one_apply,hb,hk] <;> ring
  · simp [ha,Matrix.one_apply]

end SDPI

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
namespace SDPI
open LiuBound

noncomputable def mulLog (x : ℝ) := x*Real.log x

lemma mulLog_eq (x : ℝ) : x*Real.log x=mulLog x := rfl

lemma half_mulLog (x : ℝ) : mulLog (x/2)=(mulLog x+x*Real.log (1/2))/2 := by
  by_cases h : x=0
  · simp [h,mulLog]
  · unfold mulLog
    rw [show x/2=x*(1/2) by ring,Real.log_mul h (by norm_num)]
    ring

lemma block_add (P Q : Mat BC) (a : Fin 2) :
    block (P+Q) a=block P a+block Q a := by
  ext i j
  simp [block,Matrix.kroneckerMap_apply,mul_add]

lemma block_smul (P : Mat BC) (x : ℂ) (a : Fin 2) :
    block (x • P) a=x • block P a := by
  rw [block,block,Matrix.kronecker_smul]

lemma bellBlock_form (c t : ℝ) :
    bellBlock c t=∑ a : Fin 2,∑ j : Fin 3,
      ((bellWeight c (if a=0 then t else -t) j/2:ℝ):ℂ) • block (bellBasis j) a := by
  unfold bellBlock bellMix
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,block_add,block_smul,smul_add,smul_smul]
  norm_num
  push_cast
  module

lemma bellBlock_entropy (c t : ℝ) :
    negEntropy (bellBlock c t) =
      negEntropy (bellMix c t)/2+negEntropy (bellMix c (-t))/2+Real.log (1/2) := by
  rw [bellBlock_form,block_entropy bellBasis bellBasis_herm bellBasis_prod bellBasis_sum,
    bellMix_entropy,bellMix_entropy]
  simp only [mulLog_eq,Fin.sum_univ_two,Fin.sum_univ_three]
  simp_rw [half_mulLog]
  norm_num [bellWeight,bellBasis_trace,mulLog]
  ring

lemma bellState_cmi (c t : ℝ) (hc : c≤1) (hc₀ : 0<c)
    (ht₁ : -c/2≤t) (ht₂ : t≤c/2) :
    qsdpiCMI (bellState c t)=c*bellGap (t/c) := by
  have hR := bellState_psd c t hc ht₁ ht₂
  have hMix := (bellMix_psd c 0 hc (by linarith) (by linarith)).isHermitian
  have hBlock := (bellBlock_psd c t hc ht₁ ht₂).isHermitian
  have hAB : (qsdpiTraceRight (bellState c t)).IsHermitian := traceRight_hermitian _ hR.isHermitian
  have hB : (qsdpiTraceRight (bellMix c 0)).IsHermitian := traceRight_hermitian _ hMix
  unfold qsdpiCMI
  dsimp only
  have hh : (fun (x : Fin 2×BC) => ((x.1,x.2.1),x.2.2))=bellAssoc.symm := rfl
  rw [hh,bellState_BC,entropy_eq _ hAB,entropy_eq _ hMix,entropy_eq _ hB,
    entropy_eq _ hR.isHermitian,bellState_AB,bellMix_marginal]
  have hb : (1/8:ℝ) • (1 : Mat (Fin 8))=((1/8:ℝ):ℂ) • (1:Mat (Fin 8)) := by rfl
  rw [hb,cfc_identity_entropy,cfc_identity_entropy,bellState,relabel_entropy _ _ hBlock,
    bellBlock_entropy,bellMix_entropy,bellMix_entropy,bellMix_entropy]
  push_cast
  norm_num [Fintype.card_prod,Fintype.card_fin]
  have hl : Real.log (1/16)=Real.log (1/8)+Real.log (1/2) := by
    rw [←Real.log_mul (by norm_num : (1/8:ℝ)≠0) (by norm_num : (1/2:ℝ)≠0)]
    norm_num
  rw [hl]
  have hx (u : ℝ) : mulLog (c*u)=c*mulLog u + c*u*Real.log c := by
    by_cases hu : u=0
    · simp [hu,mulLog]
    · unfold mulLog
      rw [Real.log_mul hc₀.ne' hu]
      ring
  have hplus : c*(1/2+t/c)=c/2+t := by field_simp <;> ring
  have hminus : c*(1/2-t/c)=c/2-t := by field_simp <;> ring
  have hmid : c*(1/2)=c/2 := by ring
  have hp := hx (1/2+t/c)
  have hm := hx (1/2-t/c)
  have h0 := hx (1/2)
  rw [hplus] at hp
  rw [hminus] at hm
  rw [hmid] at h0
  simp only [mulLog] at hp hm h0
  unfold bellGap
  linear_combination hp + hm - 2*h0

end SDPI

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace SDPI
open LiuBound

abbrev AB1 := Fin 2 × Fin 1
abbrev ABC1 := AB1 × Fin 8
abbrev BC1 := Fin 1 × Fin 8

def abOne : AB1 ≃ Fin 2 where
  toFun x := x.1
  invFun a := (a,0)
  left_inv x := by ext <;> simp
  right_inv _ := rfl

def bcOne : BC1 ≃ Fin 8 where
  toFun x := x.2
  invFun c := (0,c)
  left_inv x := by ext <;> simp
  right_inv _ := rfl

def abcOne : ABC1 ≃ Fin 2 × Fin 8 := Equiv.prodCongr abOne (Equiv.refl _)

lemma relabel_entropy_source (e : X ≃ Y) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Mat X) (hM : M.IsHermitian) :
    qsdpiEntropy (relabelStar e M)=qsdpiEntropy M := by
  rw [entropy_eq _ (relabel_herm e M hM),entropy_eq _ hM,relabel_entropy e M hM]

lemma singleton_AB (R : Mat (Fin 2 × Fin 8)) :
    qsdpiTraceRight (relabelStar abcOne.symm R) =
      relabelStar abOne.symm (qsdpiTraceRight R) := by
  ext i j
  rfl

def assocOne : ABC1 ≃ Fin 2 × BC1 := Equiv.prodAssoc _ _ _

lemma singleton_BC (R : Mat (Fin 2 × Fin 8)) :
    qsdpiTraceLeft ((relabelStar abcOne.symm R).submatrix assocOne.symm assocOne.symm) =
      relabelStar bcOne.symm (qsdpiTraceLeft R) := by
  ext i j
  rfl

lemma singleton_B (R : Mat (Fin 2 × Fin 8)) (htr : R.trace=1) :
    qsdpiTraceRight (relabelStar bcOne.symm (qsdpiTraceLeft R))=1 := by
  ext i j
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i; subst j
  change (∑ c : Fin 8,∑ a : Fin 2,R (a,c) (a,c))=1
  rw [Finset.sum_comm]
  change (∑ x : Fin 2 × Fin 8,R x x)=1 at htr
  rw [Fintype.sum_prod_type] at htr
  exact htr

lemma singleton_cmi (R : Mat (Fin 2 × Fin 8)) (hR : R.IsHermitian) (htr : R.trace=1) :
    qsdpiCMI (relabelStar abcOne.symm R)=qsdpiMI R := by
  unfold qsdpiCMI qsdpiMI
  dsimp only
  have hfun : (fun (x : Fin 2 × BC1) => ((x.1,x.2.1),x.2.2))=assocOne.symm := rfl
  rw [hfun,singleton_AB,singleton_BC,singleton_B R htr,
    relabel_entropy_source _ _ (traceRight_hermitian _ hR),
    relabel_entropy_source _ _ (traceLeft_hermitian _ hR),
    relabel_entropy_source _ _ hR,entropy_eq _ Matrix.isHermitian_one]
  have h : negEntropy (1:Mat (Fin 1))=0 := by
    simpa using (cfc_identity_entropy (X:=Fin 1) 1)
  rw [h]
  ring

lemma singleton_dep (R : Mat (Fin 2 × Fin 8)) :
    qsdpiApplyRight depChannel (relabelStar abcOne.symm R)=
      relabelStar abcOne.symm (qsdpiApplyRight depChannel R) := by
  rw [dep_apply,dep_apply,singleton_AB]
  ext ⟨a,c⟩ ⟨b,d⟩
  rfl

lemma dep_hermitian (R : Mat (Fin 2 × Fin 8)) (hR : R.IsHermitian) :
    (qsdpiApplyRight depChannel R).IsHermitian := by
  rw [dep_apply]
  have hh : (qsdpiTraceRight R ⊗ₖ (1:Mat (Fin 8))).IsHermitian := by
    change (_⊗ₖ_)ᴴ=_
    rw [Matrix.conjTranspose_kronecker,(traceRight_hermitian _ hR).eq,Matrix.conjTranspose_one]
  exact (hR.smul (k:=(1/4:ℝ)) (by rfl)).add
    (hh.smul (k:=(3/32:ℝ)) (by rfl))

lemma singleton_ratio_bound (R : QSDPIState ABC1) :
    qsdpiCMI (qsdpiApplyRight depChannel R.1)≤(4/19:ℝ)*qsdpiCMI R.1 := by
  let S := relabelStar abcOne R.1
  have hS := relabel_psd abcOne R.1 R.2.1
  have ht : S.trace=1 := (relabel_trace abcOne R.1).trans R.2.2
  have he : relabelStar abcOne.symm S=R.1 := by
    ext i j
    change R.1 (abcOne.symm (abcOne i)) (abcOne.symm (abcOne j))=R.1 i j
    simp
  rw [←he,singleton_dep,singleton_cmi _ (dep_hermitian _ hS.isHermitian) (dep_trace _ ht),
    singleton_cmi _ hS.isHermitian ht]
  exact dep_bound S hS ht

end SDPI

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace SDPI
open LiuBound

variable {X : Type} [Fintype X] [DecidableEq X]

lemma diagonal_entropy (v : X→ℝ) :
    negEntropy (diagonal (fun i => (v i:ℂ)))=∑ i, v i*Real.log (v i) := by
  let P : X→Mat X := fun j => diagonal fun i => if i=j then 1 else 0
  have hh (j : X) : (P j).IsHermitian := by
    ext i k
    by_cases h : i=k <;> simp_all [P,Matrix.diagonal_apply,Matrix.conjTranspose_apply,eq_comm]
  have hp (j k : X) : P j * P k = if j=k then P j else 0 := by
    change Matrix.diagonal (fun i : X => if i=j then (1:ℂ) else 0) * Matrix.diagonal (fun i : X => if i=k then (1:ℂ) else 0) = _
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases h : j=k <;> by_cases ha : a=j <;> by_cases hb : a=b <;>
      simp_all [P,Matrix.diagonal_apply,eq_comm]
  have hs : ∑ j,P j=1 := by
    ext i k
    simp only [Matrix.sum_apply]
    by_cases h : i=k <;> simp_all [P,Matrix.diagonal_apply,Matrix.one_apply]
  have ht (j : X) : (P j).trace=1 := by simp [P,Matrix.trace_diagonal]
  have hd : (∑ j,(v j:ℂ) • P j)=diagonal (fun i => (v i:ℂ)) := by
    ext i k
    simp only [Matrix.sum_apply,Matrix.smul_apply]
    by_cases h : i=k <;> simp_all [P,Matrix.diagonal_apply,smul_eq_mul]
  rw [←hd,projection_entropy P hh hp hs]
  simp [ht]

noncomputable def classWeight (t : ℝ) (x : Fin 2×Fin 8) : ℝ :=
  if (x.1.val=0) = (x.2.val<4) then (1/2+t)/8 else (1/2-t)/8

noncomputable def classState (t : ℝ) : Mat (Fin 2×Fin 8) :=
  diagonal fun x => (classWeight t x:ℂ)

lemma classState_psd (t : ℝ) (h₁ : -(1/2)≤t) (h₂ : t≤1/2) :
    (classState t).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro x
  change 0≤(classWeight t x:ℂ)
  have h : 0≤classWeight t x := by
    unfold classWeight
    split <;> linarith
  exact_mod_cast h

lemma classState_trace (t : ℝ) : (classState t).trace=1 := by
  rw [classState,Matrix.trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two]
  norm_num [classWeight,Fin.sum_univ_eight]
  push_cast
  ring

lemma classState_A (t : ℝ) :
    qsdpiTraceRight (classState t)=((1/2:ℝ):ℂ) • (1:Mat (Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qsdpiTraceRight,classState,Matrix.diagonal_apply,Matrix.one_apply,
      Matrix.smul_apply,classWeight,Fin.sum_univ_eight] <;> push_cast <;> ring

lemma classState_C (t : ℝ) :
    qsdpiTraceLeft (classState t)=((1/8:ℝ):ℂ) • (1:Mat (Fin 8)) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp only [qsdpiTraceLeft,Fin.sum_univ_two]
    by_cases hi : i.val<4 <;>
      norm_num [classState,Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,classWeight,hi] <;>
      push_cast <;> ring
  · simp [qsdpiTraceLeft, classState, Matrix.diagonal_apply, Matrix.one_apply,h]

lemma classState_entropy (t : ℝ) :
    negEntropy (classState t)=mulLog (1/2+t)+mulLog (1/2-t)+Real.log (1/8) := by
  rw [classState,diagonal_entropy,Fintype.sum_prod_type,Fin.sum_univ_two]
  norm_num [classWeight,Fin.sum_univ_eight,mulLog_eq]
  have h (x : ℝ) : mulLog (x/8)=(mulLog x+x*Real.log (1/8))/8 := by
    by_cases hx : x=0
    · simp [hx,mulLog]
    · unfold mulLog
      rw [show x/8=x*(1/8) by ring,Real.log_mul hx (by norm_num)]
      ring
  simp_rw [h]
  unfold mulLog
  ring

lemma classState_mi (t : ℝ) (h₁ : -(1/2)≤t) (h₂ : t≤1/2) :
    qsdpiMI (classState t)=bellGap t := by
  have hR := (classState_psd t h₁ h₂).isHermitian
  unfold qsdpiMI
  rw [entropy_eq _ (traceRight_hermitian _ hR),entropy_eq _ (traceLeft_hermitian _ hR),
    entropy_eq _ hR,classState_A,classState_C,cfc_identity_entropy,cfc_identity_entropy,classState_entropy]
  norm_num [Fintype.card_fin,mulLog,bellGap]
  ring

lemma classState_dep (t : ℝ) :
    qsdpiApplyRight depChannel (classState t)=classState (t/4) := by
  rw [dep_apply,classState_A]
  ext ⟨a,c⟩ ⟨b,d⟩
  by_cases ha : a=b <;> by_cases hc : c=d
  all_goals
    simp only [classState,Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.kroneckerMap_apply,Matrix.one_apply,Prod.mk.injEq,ha,hc,Complex.real_smul,smul_eq_mul]
    simp [ha,hc,classWeight]
  split <;> push_cast <;> ring

end SDPI

open Matrix Finset Set
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

namespace SDPI
open LiuBound

lemma ratios_one_bounded : BddAbove (insert 0 (qsdpiCMIRatios depChannel 2 1)) := by
  refine ⟨4/19,?_⟩
  intro r hr
  rcases hr with h | h
  · subst r; norm_num
  · rcases h with ⟨R,hR,rfl⟩
    exact (div_le_iff₀ hR).mpr (singleton_ratio_bound R)

lemma eta_one_upper : qsdpiEtaCMI depChannel 2 1≤4/19 := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro r hr
  rcases hr with h | h
  · subst r; norm_num
  · rcases h with ⟨R,hR,rfl⟩
    exact (div_le_iff₀ hR).mpr (singleton_ratio_bound R)

lemma ratios_one_positive : 0<qsdpiEtaCMI depChannel 2 1 := by
  let t : ℝ := 1/8
  let S := classState t
  have hS := classState_psd t (by norm_num [t]) (by norm_num [t])
  have htr := classState_trace t
  let R : QSDPIState ABC1 :=
    ⟨relabelStar abcOne.symm S, relabel_psd _ _ hS, (relabel_trace _ _).trans htr⟩
  have hm : qsdpiCMI R.1=bellGap t := by
    change qsdpiCMI (relabelStar abcOne.symm S)=_
    rw [singleton_cmi _ hS.isHermitian htr,classState_mi t (by norm_num [t]) (by norm_num [t])]
  have ho : qsdpiCMI (qsdpiApplyRight depChannel R.1)=bellGap (t/4) := by
    change qsdpiCMI (qsdpiApplyRight depChannel (relabelStar abcOne.symm S))=_
    rw [singleton_dep,singleton_cmi _ (dep_hermitian _ hS.isHermitian) (dep_trace _ htr)]
    change qsdpiMI (qsdpiApplyRight depChannel (classState t))=_
    rw [classState_dep,classState_mi _ (by norm_num [t]) (by norm_num [t])]
  have hpos : 0<bellGap t := (show 0<2*t^2 by norm_num [t]).trans_le
    (bellGap_bounds t (by norm_num [t]) (by norm_num [t])).1
  have hpos' : 0<bellGap (t/4) := (show 0<2*(t/4)^2 by norm_num [t]).trans_le
    (bellGap_bounds (t/4) (by norm_num [t]) (by norm_num [t])).1
  have hmbr : bellGap (t/4)/bellGap t ∈ insert 0 (qsdpiCMIRatios depChannel 2 1) := by
    apply Set.mem_insert_of_mem
    exact ⟨R,hm.symm ▸ hpos,by rw [ho,hm]⟩
  exact (div_pos hpos' hpos).trans_le (le_csSup ratios_one_bounded hmbr)

lemma bell_ratio_member :
    (35/128:ℝ)*bellGap ((1/4)*(1/8)/(35/128))/bellGap (1/8) ∈
      insert 0 (qsdpiCMIRatios depChannel 2 8) := by
  let R : QSDPIState ABC :=
    ⟨bellState 1 (1/8),bellState_psd _ _ (by norm_num) (by norm_num) (by norm_num),bellState_trace _ _⟩
  have hi : qsdpiCMI R.1=bellGap (1/8) := by
    change qsdpiCMI (bellState 1 (1/8))=_
    rw [bellState_cmi _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp
  have ho : qsdpiCMI (qsdpiApplyRight depChannel R.1)=
      (35/128:ℝ)*bellGap ((1/4)*(1/8)/(35/128)) := by
    change qsdpiCMI (qsdpiApplyRight depChannel (bellState 1 (1/8)))=_
    rw [bellState_depolarize,bellState_cmi _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  apply Set.mem_insert_of_mem
  exact ⟨R,hi.symm ▸ scalar_witness.1,by rw [hi,ho]⟩

end SDPI
