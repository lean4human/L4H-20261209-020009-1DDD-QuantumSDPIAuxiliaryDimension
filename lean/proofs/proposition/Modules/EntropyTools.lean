import Mathlib
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Real Set Filter intervalIntegral

namespace LiuBound

private noncomputable def logGap (r : ℝ) : ℝ := r-r⁻¹-2*Real.log r

private lemma logGap_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt logGap (1+r⁻¹^2-2/r) r := by
  have h1 := hasDerivAt_id r
  have h2 := h1.inv (ne_of_gt hr)
  have h3 := Real.hasDerivAt_log (ne_of_gt hr)
  unfold logGap
  convert (h1.sub h2).sub (h3.const_mul 2) using 1
  · funext t; simp [id]
  · simp [id]; ring

private lemma logGap_monotone : MonotoneOn logGap (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · unfold logGap
    refine (continuousOn_id.sub (continuousOn_id.inv₀ ?_)).sub ?_
    · intro r hr; exact ne_of_gt (lt_of_lt_of_le (by norm_num) hr)
    · exact continuousOn_const.mul (continuousOn_log.mono (fun r hr => by
        exact ne_of_gt (lt_of_lt_of_le (by norm_num) hr)))
  · intro r hr
    have hr' : 0 < r := by rw [interior_Ici] at hr; exact lt_trans zero_lt_one (mem_Ioi.mp hr)
    exact (logGap_deriv r hr').differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : 0 < r := by rw [interior_Ici] at hr; exact lt_trans zero_lt_one (mem_Ioi.mp hr)
    rw [(logGap_deriv r hr').deriv]
    have he : 1+r⁻¹^2-2/r=(1-r⁻¹)^2 := by ring
    rw [he]
    exact sq_nonneg _

theorem log_ratio_bound (r : ℝ) (hr : 1≤r) : 2*Real.log r≤r-r⁻¹ := by
  have h := logGap_monotone (show (1:ℝ)∈Ici (1:ℝ) from mem_Ici.mpr le_rfl) (show r∈Ici 1 from hr) hr
  simp [logGap] at h
  linarith

end LiuBound

open Real Set intervalIntegral

namespace LiuBound

lemma log_difference_le (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : b≤a) :
    Real.log a-Real.log b ≤ (a-b)/(Real.sqrt a*Real.sqrt b) := by
  let s := Real.sqrt a
  let t := Real.sqrt b
  have hs : 0<s := Real.sqrt_pos.mpr ha
  have ht : 0<t := Real.sqrt_pos.mpr hb
  have hs2 : s*s=a := by rw [←pow_two,Real.sq_sqrt ha.le]
  have ht2 : t*t=b := by rw [←pow_two,Real.sq_sqrt hb.le]
  have hr : 1 ≤ s / t := (le_div_iff₀ ht).mpr (by simpa using Real.sqrt_le_sqrt hab)
  have hl := log_ratio_bound (s / t) hr
  have hlogA : Real.log a=2*Real.log s := by rw [←hs2,Real.log_mul hs.ne' hs.ne']; ring
  have hlogB : Real.log b=2*Real.log t := by rw [←ht2,Real.log_mul ht.ne' ht.ne']; ring
  rw [Real.log_div hs.ne' ht.ne'] at hl
  have hR : s / t - (s / t)⁻¹=(a-b)/(s*t) := by
    rw [inv_div,←hs2,←ht2]
    field_simp
  rw [hR] at hl
  change Real.log a-Real.log b≤(a-b)/(s*t)
  rw [hlogA,hlogB]
  linarith

lemma reciprocal_log_mean_le (a b : ℝ) (ha : 0<a) (hb : 0<b) (hne : a≠b) :
    (Real.log a-Real.log b)/(a-b)≤(Real.sqrt a*Real.sqrt b)⁻¹ := by
  wlog h : b<a generalizing a b
  · have h' : a<b := lt_of_le_of_ne (le_of_not_gt h) hne
    have hh := this b a hb ha (Ne.symm hne) h'
    rw [show (Real.log a-Real.log b)/(a-b)=(Real.log b-Real.log a)/(b-a) by rw [←neg_div_neg_eq]; ring]
    simpa only [mul_comm] using hh
  have he := log_difference_le a b ha hb h.le
  apply (div_le_iff₀ (sub_pos.mpr h)).mpr
  simpa [div_eq_mul_inv,mul_comm] using he

end LiuBound

open Real Set intervalIntegral

namespace LiuBound

theorem inverse_mean_integral (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ u in (0:ℝ)..1, (u*a+(1-u)*b)⁻¹) ≤ (Real.sqrt a*Real.sqrt b)⁻¹ := by
  by_cases h : a=b
  · subst b
    have he : (fun u : ℝ => (u*a+(1-u)*a)⁻¹) = fun _ => a⁻¹ := by
      funext u; congr 1; ring
    rw [he,intervalIntegral.integral_const,←pow_two,Real.sq_sqrt ha.le]
    simp
  have hc : a-b≠0 := sub_ne_zero.mpr h
  have he : (fun u : ℝ => (u*a+(1-u)*b)⁻¹) = fun u => ((a-b)*u+b)⁻¹ := by
    funext u; congr 1; ring
  rw [he,intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) hc b]
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel]
  have h0 : (0:ℝ) ∉ Set.uIcc b a := by
    intro hz
    exact (not_le_of_gt (lt_min hb ha)) hz.1
  rw [integral_inv h0,Real.log_div ha.ne' hb.ne',smul_eq_mul,mul_comm,←div_eq_mul_inv]
  exact reciprocal_log_mean_le a b ha hb h

theorem paired_inverse_bound (t c : ℝ) (ht : 0≤t) (ht' : t<1) (hc : |c|≤1) :
    ((1+t*c)⁻¹+(1-t*c)⁻¹)/2≤(1-t^2)⁻¹ := by
  have habs : |t*c|≤t := by rw [abs_mul,abs_of_nonneg ht]; nlinarith [abs_nonneg c]
  have habs' := abs_le.mp habs
  have hp : 0<1+t*c := by linarith [habs'.1]
  have hn : 0<1-t*c := by linarith [habs'.2]
  have hq : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht') (by linarith : 0<1+t)]
  have hd : 0<1-(t*c)^2 := by nlinarith [mul_pos hp hn]
  have he : ((1+t*c)⁻¹+(1-t*c)⁻¹)/2=(1-(t*c)^2)⁻¹ := by
    rw [show 1-(t*c)^2=(1+t*c)*(1-t*c) by ring]
    field_simp [ne_of_gt hp,ne_of_gt hn]
    ring
  rw [he]
  apply inv_anti₀ hq
  have hsq : (t*c)^2≤t^2 := by
    have h := mul_nonneg (by linarith [habs'.2] : 0≤t-t*c) (by linarith [habs'.1] : 0≤t+t*c)
    nlinarith
  linarith

end LiuBound

open scoped ComplexOrder MatrixOrder
open Matrix Set

namespace LiuBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem paired_cfc_bound (C : Matrix ι ι ℂ) (hC : C.IsHermitian)
    (hspec : ∀ c ∈ spectrum ℝ C, |c|≤1) (t : ℝ) (ht : 0≤t) (ht' : t<1) :
    cfc (fun c : ℝ => ((1+t*c)⁻¹+(1-t*c)⁻¹)/2) C ≤
      algebraMap ℝ (Matrix ι ι ℂ) (1-t^2)⁻¹ := by
  classical
  have hfin : (spectrum ℝ C).Finite := by
    rw [hC.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  apply (cfc_le_algebraMap_iff _ _ C (hf := hfin.continuousOn _) (ha := hC.isSelfAdjoint)).mpr
  intro c hc
  exact paired_inverse_bound t c ht ht' (hspec c hc)

end LiuBound

open scoped ComplexOrder MatrixOrder
open Matrix Set

namespace LiuBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem paired_matrix_bound (C : Matrix ι ι ℂ) (hC : C.IsHermitian)
    (hspec : ∀ c ∈ spectrum ℝ C, |c|≤1) (t : ℝ) (ht : 0≤t) (ht' : t<1) :
    (1/2 : ℝ) • (Ring.inverse (1+t • C) + Ring.inverse (1-t • C)) ≤
      algebraMap ℝ (Matrix ι ι ℂ) (1-t^2)⁻¹ := by
  classical
  have hf : (spectrum ℝ C).Finite := by
    rw [hC.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ C) := hf.continuousOn _
  have hp (c : ℝ) (hc : c ∈ spectrum ℝ C) : 1+t*c≠0 := by
    have h := (abs_le.mp (hspec c hc)).1
    nlinarith
  have hm (c : ℝ) (hc : c ∈ spectrum ℝ C) : 1-t*c≠0 := by
    have h := (abs_le.mp (hspec c hc)).2
    nlinarith
  have hpos : cfc (fun c : ℝ => 1+t*c) C = 1+t • C := by
    rw [cfc_const_add 1 (fun c : ℝ => t*c) C (hcont _) hC.isSelfAdjoint,
      cfc_const_mul_id t C hC.isSelfAdjoint, map_one]
  have hneg : cfc (fun c : ℝ => 1-t*c) C = 1-t • C := by
    rw [show (fun c : ℝ => 1-t*c)=(fun c => 1+(-t)*c) by funext c; ring,
      cfc_const_add 1 (fun c : ℝ => (-t)*c) C (hcont _) hC.isSelfAdjoint,
      cfc_const_mul_id (-t) C hC.isSelfAdjoint,map_one,neg_smul,sub_eq_add_neg]
  have hF := paired_cfc_bound C hC hspec t ht ht'
  have hF' : cfc (fun c : ℝ => ((1+t*c)⁻¹+(1-t*c)⁻¹)/2) C =
      (1/2 : ℝ) • (Ring.inverse (1+t • C) + Ring.inverse (1-t • C)) := by
    rw [show (fun c : ℝ => ((1+t*c)⁻¹+(1-t*c)⁻¹)/2) =
      (fun c => (1/2)*((1+t*c)⁻¹+(1-t*c)⁻¹)) by funext c; ring]
    rw [cfc_const_mul (1/2) _ C (hcont _),cfc_add C _ _ (hcont _) (hcont _),
      cfc_inv (f:=fun c : ℝ => 1+t*c) (a:=C) hp (hcont _) hC.isSelfAdjoint,
      cfc_inv (f:=fun c : ℝ => 1-t*c) (a:=C) hm (hcont _) hC.isSelfAdjoint,hpos,hneg]
  rw [hF'] at hF
  exact hF

end LiuBound

open scoped ComplexOrder MatrixOrder
open Matrix Set

namespace LiuBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma matrix_congruence_mono (S A B : Matrix ι ι ℂ) (h : A ≤ B) :
    S.conjTranspose*A*S ≤ S.conjTranspose*B*S := by
  rw [Matrix.le_iff]
  have hh := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same S
  simpa only [mul_sub,sub_mul] using hh

lemma spectrum_abs_le (C : Matrix ι ι ℂ) (hC : C.IsHermitian)
    (hl : -1 ≤ C) (hu : C ≤ 1) :
    ∀ c ∈ spectrum ℝ C, |c| ≤ 1 := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ C) :=
    (by rw [hC.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _ :
      (spectrum ℝ C).Finite).continuousOn _
  have hl' := (cfc_le_iff (fun _ : ℝ => -1) id C (hc _) (hc _) hC.isSelfAdjoint).mp (by
    rw [cfc_const (-1) C hC.isSelfAdjoint,cfc_id ℝ (a := C) hC.isSelfAdjoint,map_neg,map_one]
    exact hl)
  have hu' := (cfc_le_iff id (fun _ : ℝ => 1) C (hc _) (hc _) hC.isSelfAdjoint).mp (by
    rw [cfc_id ℝ (a := C) hC.isSelfAdjoint,cfc_const 1 C hC.isSelfAdjoint,map_one]
    exact hu)
  exact fun c hc => abs_le.mpr ⟨hl' c hc,hu' c hc⟩

theorem paired_congruence_bound (T R : Matrix ι ι ℂ) (hT : T.PosDef)
    (hl : -T ≤ R) (hu : R ≤ T) (t : ℝ) (ht : 0≤t) (ht' : t<1) :
    (1/2 : ℝ) • ((T+t • R)⁻¹ + (T-t • R)⁻¹) ≤ (1-t^2)⁻¹ • T⁻¹ := by
  classical
  let S := CFC.sqrt T
  have hSnonneg : 0 ≤ S := CFC.sqrt_nonneg T
  have hS : S*S = T := CFC.sqrt_mul_sqrt_self T
  have hSu : IsUnit S := by
    have h := hT.isUnit
    rw [←hS] at h
    exact isUnit_of_mul_isUnit_left h
  have hSi : IsUnit S⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact isUnit_ringInverse.mpr hSu
  have hin : S⁻¹*S = 1 := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hSu)
  have hni : S*S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hSu)
  have hSH : S.conjTranspose = S := hSnonneg.posSemidef.isHermitian
  have hSiH : (S⁻¹).conjTranspose = S⁻¹ := hSnonneg.posSemidef.inv.isHermitian
  let C := S⁻¹*R*S⁻¹
  have hnorm : S⁻¹*T*S⁻¹ = 1 := by
    rw [←hS,←mul_assoc,hin,one_mul,hni]
  have hCupper : C ≤ 1 := by
    have h := matrix_congruence_mono S⁻¹ R T hu
    simpa only [hSiH,hnorm] using h
  have hClower : -1 ≤ C := by
    have h := matrix_congruence_mono S⁻¹ (-T) R hl
    simpa only [hSiH,mul_neg,neg_mul,hnorm] using h
  have hRH : R.conjTranspose = R := by
    have h := (Matrix.le_iff.mp hu).isHermitian
    change (T-R).conjTranspose = T-R at h
    rw [Matrix.conjTranspose_sub,hT.isHermitian.eq] at h
    exact (sub_right_inj (a:=T)).mp h
  have hCH : C.IsHermitian := by
    change (S⁻¹*R*S⁻¹).conjTranspose = _
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hSiH,hRH]
    simp [C,Matrix.mul_assoc]
  have hspec := spectrum_abs_le C hCH hClower hCupper
  have hpair := paired_matrix_bound C hCH hspec t ht ht'
  have hleft : S*(1+t • C)*S = T+t • R := by
    simp only [mul_add,add_mul,Matrix.mul_one,hS,Matrix.mul_smul,Matrix.smul_mul,C]
    congr 1
    rw [←mul_assoc,←mul_assoc,hni,one_mul,mul_assoc,hin,mul_one]
  have hright : S*(1-t • C)*S = T-t • R := by
    simp only [mul_sub,sub_mul,Matrix.mul_one,hS,Matrix.mul_smul,Matrix.smul_mul,C]
    congr 1
    rw [←mul_assoc,←mul_assoc,hni,one_mul,mul_assoc,hin,mul_one]
  have hfinal := matrix_congruence_mono S⁻¹ _ _ hpair
  simp only [hSiH,←Matrix.nonsing_inv_eq_ringInverse,Matrix.mul_smul,Matrix.smul_mul,
    mul_add,add_mul,Algebra.algebraMap_eq_smul_one,Matrix.mul_one] at hfinal
  have hp (D : Matrix ι ι ℂ) : S⁻¹*D⁻¹*S⁻¹ = (S*D*S)⁻¹ := by
    simp only [Matrix.mul_inv_rev,Matrix.mul_assoc]
  rw [hp (1+t • C),hp (1-t • C),hleft,hright,←Matrix.mul_inv_rev,hS] at hfinal
  exact hfinal

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ

noncomputable def superLeft (A : Mat ι) : Mat (ι × ι) :=
  A ⊗ₖ (1 : Mat ι)

noncomputable def superRight (B : Mat ι) : Mat (ι × ι) :=
  (1 : Mat ι) ⊗ₖ B.transpose

noncomputable def superMix (u : ℝ) (A B : Mat ι) : Mat (ι × ι) :=
  u • superLeft A + (1-u) • superRight B

def flatten (X : Mat ι) : ι × ι → ℂ := fun p => X p.1 p.2

omit [Fintype ι] [DecidableEq ι] in
lemma flatten_inj : Function.Injective (flatten (ι := ι)) := by
  intro X Y h
  ext i j
  exact congrFun h (i,j)

lemma left_action (A X : Mat ι) :
    (superLeft A).mulVec (flatten X) = flatten (A*X) := by
  ext p
  rcases p with ⟨i,j⟩
  simp [superLeft,flatten, Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.mul_apply]

lemma right_action (B X : Mat ι) :
    (superRight B).mulVec (flatten X) = flatten (X*B) := by
  ext p
  rcases p with ⟨i,j⟩
  simp [superRight,flatten, Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.mul_apply,mul_comm]

lemma mix_action (u : ℝ) (A B X : Mat ι) :
    (superMix u A B).mulVec (flatten X) = flatten (((u : ℂ) • (A*X)) +
      (((1-u : ℝ) : ℂ) • (X*B))) := by
  rw [superMix,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,left_action,right_action]
  rfl

lemma left_psd {A : Mat ι} (h : A.PosSemidef) :
    (superLeft A).PosSemidef :=
  h.kronecker Matrix.PosSemidef.one

lemma right_psd {B : Mat ι} (h : B.PosSemidef) :
    (superRight B).PosSemidef :=
  Matrix.PosSemidef.one.kronecker h.transpose

lemma left_pos {A : Mat ι} (h : A.PosDef) :
    (superLeft A).PosDef :=
  h.kronecker Matrix.PosDef.one

lemma right_pos {B : Mat ι} (h : B.PosDef) :
    (superRight B).PosDef :=
  Matrix.PosDef.one.kronecker h.transpose

omit [Fintype ι] in
lemma left_sub (A B : Mat ι) : superLeft (A-B) = superLeft A-superLeft B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [superLeft,Matrix.kroneckerMap_apply,sub_mul]

omit [Fintype ι] in
lemma right_sub (A B : Mat ι) : superRight (A-B) = superRight A-superRight B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [superRight,Matrix.kroneckerMap_apply,mul_sub]

omit [Fintype ι] in
lemma mix_sub (u : ℝ) (A B C D : Mat ι) :
    superMix u (A-C) (B-D) = superMix u A B - superMix u C D := by
  simp only [superMix,left_sub,right_sub,smul_sub]
  abel

lemma mix_psd (u : ℝ) (hu : 0≤u) (hu' : u≤1) {A B : Mat ι}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (superMix u A B).PosSemidef := by
  unfold superMix
  exact ((left_psd hA).smul hu).add ((right_psd hB).smul (sub_nonneg.mpr hu'))

lemma mix_pos (u : ℝ) (hu : 0≤u) (hu' : u≤1) {A B : Mat ι}
    (hA : A.PosDef) (hB : B.PosDef) :
    (superMix u A B).PosDef := by
  by_cases h0 : u=0
  · subst u
    simpa [superMix] using right_pos hB
  unfold superMix
  exact ((left_pos hA).smul (lt_of_le_of_ne hu (Ne.symm h0))).add_posSemidef
    ((right_psd hB.posSemidef).smul (sub_nonneg.mpr hu'))

omit [Fintype ι] in
lemma left_add (A B : Mat ι) : superLeft (A+B) = superLeft A+superLeft B := by
  simp [superLeft,Matrix.add_kronecker]

omit [Fintype ι] in
lemma right_add (A B : Mat ι) : superRight (A+B) = superRight A+superRight B := by
  simp [superRight,Matrix.kronecker_add]

omit [Fintype ι] in
lemma left_smul (t : ℝ) (A : Mat ι) : superLeft (t • A) = t • superLeft A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [superLeft,Matrix.kroneckerMap_apply,mul_assoc]

omit [Fintype ι] in
lemma right_smul (t : ℝ) (B : Mat ι) : superRight (t • B) = t • superRight B := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [superRight,Matrix.kroneckerMap_apply,mul_left_comm]

omit [Fintype ι] in
lemma mix_add (u : ℝ) (A B C D : Mat ι) :
    superMix u (A+C) (B+D) = superMix u A B + superMix u C D := by
  simp only [superMix,left_add,right_add,smul_add]
  abel

omit [Fintype ι] in
lemma mix_smul (u t : ℝ) (A B : Mat ι) :
    superMix u (t • A) (t • B) = t • superMix u A B := by
  simp only [superMix,left_smul,right_smul,smul_add,smul_smul]
  rw [mul_comm u t,mul_comm (1-u) t]

theorem paired_mix_bound (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef)
    (u t : ℝ) (hu : 0≤u) (hu' : u≤1) (ht : 0≤t) (ht' : t<1) :
    (1/2 : ℝ) • ((superMix u (M+t • X) (M+t • X))⁻¹ +
      (superMix u (M-t • X) (M-t • X))⁻¹) ≤ (1-t^2)⁻¹ • (superMix u M M)⁻¹ := by
  rw [mix_add,mix_sub,mix_smul]
  apply paired_congruence_bound _ _ (mix_pos u hu hu' hM hM) _ _ t ht ht'
  · rw [Matrix.le_iff,sub_neg_eq_add,add_comm,← mix_add]
    exact mix_psd u hu hu' hp hp
  · rw [Matrix.le_iff,← mix_sub]
    exact mix_psd u hu hu' hn hn

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def basisChange (U V X : Mat ι) : Mat ι :=
  U.conjTranspose * X * V

lemma basis_change_inverse (U V X : Mat ι)
    (hU : U*U.conjTranspose=1) (hV : V*V.conjTranspose=1) :
    U * basisChange U V X * V.conjTranspose = X := by
  simp only [basisChange,Matrix.mul_assoc]
  rw [hV,Matrix.mul_one,←Matrix.mul_assoc U U.conjTranspose X,hU,Matrix.one_mul]

lemma basis_change_left (U V X : Mat ι) (e : ι → ℝ)
    (hU : U.conjTranspose*U=1) (i j : ι) :
    basisChange U V ((U * diagonal (fun i => (e i : ℂ)) * U.conjTranspose)*X) i j =
      (e i : ℂ)*basisChange U V X i j := by
  unfold basisChange
  have he : U.conjTranspose*(U*diagonal (fun i => (e i : ℂ))*U.conjTranspose*X)*V =
      diagonal (fun i => (e i : ℂ))*(U.conjTranspose*X*V) := by
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc U.conjTranspose U,hU,Matrix.one_mul]
  rw [he,Matrix.diagonal_mul]

lemma basis_change_right (U V X : Mat ι) (f : ι → ℝ)
    (hV : V.conjTranspose*V=1) (i j : ι) :
    basisChange U V (X*(V * diagonal (fun j => (f j : ℂ)) * V.conjTranspose)) i j =
      basisChange U V X i j * (f j : ℂ) := by
  unfold basisChange
  have hf : U.conjTranspose*(X*(V*diagonal (fun j => (f j : ℂ))*V.conjTranspose))*V =
      (U.conjTranspose*X*V)*diagonal (fun j => (f j : ℂ)) := by
    simp only [Matrix.mul_assoc]
    rw [hV,Matrix.mul_one]
  rw [hf,Matrix.mul_diagonal]

noncomputable def unflatten (v : ι × ι → ℂ) : Mat ι :=
  Matrix.of fun i j => v (i,j)

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma flatten_unflatten (v : ι × ι → ℂ) : flatten (unflatten v)=v := rfl

noncomputable def solveMix (u : ℝ) (A B X : Mat ι) : Mat ι :=
  unflatten ((superMix u A B)⁻¹.mulVec (flatten X))

lemma solveMix_eq (u : ℝ) (A B X : Mat ι) (h : (superMix u A B).PosDef) :
    (u : ℂ) • (A*solveMix u A B X) + ((1-u : ℝ) : ℂ) • (solveMix u A B X*B) = X := by
  apply flatten_inj
  rw [← mix_action,solveMix,flatten_unflatten,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),Matrix.one_mulVec]

theorem solveMix_entry (u : ℝ) (A B X U V : Mat ι) (e f : ι → ℝ)
    (ha : A=U*diagonal (fun i => (e i : ℂ))*U.conjTranspose)
    (hb : B=V*diagonal (fun j => (f j : ℂ))*V.conjTranspose)
    (hU : U.conjTranspose*U=1) (hV : V.conjTranspose*V=1)
    (h : (superMix u A B).PosDef) (i j : ι)
    (hd : u*e i+(1-u)*f j≠0) :
    basisChange U V (solveMix u A B X) i j =
      basisChange U V X i j / ((u*e i+(1-u)*f j : ℝ) : ℂ) := by
  have hh := congrArg (fun Y => basisChange U V Y i j) (solveMix_eq u A B X h)
  have h1 : basisChange U V (A*solveMix u A B X) i j =
      (e i : ℂ)*basisChange U V (solveMix u A B X) i j := by
    have hl := basis_change_left U V (solveMix u A B X) e hU i j
    rw [←ha] at hl
    exact hl
  have h2 : basisChange U V (solveMix u A B X*B) i j =
      basisChange U V (solveMix u A B X) i j*(f j : ℂ) := by
    have hr := basis_change_right U V (solveMix u A B X) f hV i j
    rw [←hb] at hr
    exact hr
  have h3 : ∀ (r s : ℂ) (Y Z : Mat ι),
      basisChange U V (r • Y+s • Z) i j =
      r*basisChange U V Y i j+s*basisChange U V Z i j := by
    intro r s Y Z
    simp [basisChange,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  change basisChange U V ((u : ℂ) • (A*solveMix u A B X) + ((1-u : ℝ) : ℂ) • (solveMix u A B X*B)) i j = basisChange U V X i j at hh
  rw [h3,h1,h2] at hh
  apply (eq_div_iff (by exact_mod_cast hd)).mpr
  rw [←hh]
  push_cast
  ring

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cfc_spectral_difference (A B U V : Mat ι) (e f : ι → ℝ)
    (hU : U.conjTranspose*U=1) (hV : V.conjTranspose*V=1)
    (ha : A=U*diagonal (fun i => (e i : ℂ))*U.conjTranspose)
    (hb : B=V*diagonal (fun j => (f j : ℂ))*V.conjTranspose)
    (i j : ι) :
    basisChange U V (A-B) i j =
      ((e i-f j : ℝ) : ℂ)*(U.conjTranspose*V) i j := by
  have h1 : U.conjTranspose*A*V = diagonal (fun i => (e i : ℂ))*(U.conjTranspose*V) := by
    rw [ha]
    simp only [←Matrix.mul_assoc,hU,Matrix.one_mul]
  have h2 : U.conjTranspose*B*V = (U.conjTranspose*V)*diagonal (fun j => (f j : ℂ)) := by
    rw [hb]
    simp only [Matrix.mul_assoc,hV,Matrix.mul_one]
  rw [basisChange,mul_sub,sub_mul,h1,h2,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  push_cast
  ring

noncomputable def spectralU {A : Mat ι} (hA : A.IsHermitian) : Mat ι :=
  hA.eigenvectorUnitary

lemma spectralU_left {A : Mat ι} (hA : A.IsHermitian) :
    (spectralU hA).conjTranspose * spectralU hA = 1 := by
  exact Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property

lemma spectralU_right {A : Mat ι} (hA : A.IsHermitian) :
    spectralU hA * (spectralU hA).conjTranspose = 1 := by
  exact Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property

lemma spectralU_diagonal {A : Mat ι} (hA : A.IsHermitian) :
    A = spectralU hA * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (spectralU hA).conjTranspose := by
  exact hA.spectral_theorem

lemma spectralU_cfc {A : Mat ι} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    cfc g A = spectralU hA * diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) * (spectralU hA).conjTranspose := by
  rw [hA.cfc_eq]
  rfl

theorem solveMix_difference (A B : Mat ι) (hA : A.PosDef) (hB : B.PosDef)
    (u : ℝ) (hu : 0≤u) (hu' : u≤1) (i j : ι) :
    let U := spectralU hA.isHermitian
    let V := spectralU hB.isHermitian
    let a := hA.isHermitian.eigenvalues i
    let b := hB.isHermitian.eigenvalues j
    basisChange U V (solveMix u A B (A-B)) i j =
      (((a-b)/(u*a+(1-u)*b) : ℝ) : ℂ)*(U.conjTranspose*V) i j := by
  dsimp only
  rw [solveMix_entry u A B (A-B) _ _ _ _ (spectralU_diagonal hA.isHermitian)
    (spectralU_diagonal hB.isHermitian) (spectralU_left hA.isHermitian)
    (spectralU_left hB.isHermitian) (mix_pos u hu hu' hA hB)]
  · rw [cfc_spectral_difference A B _ _ _ _ (spectralU_left hA.isHermitian)
      (spectralU_left hB.isHermitian) (spectralU_diagonal hA.isHermitian)
      (spectralU_diagonal hB.isHermitian)]
    push_cast
    ring
  · have ha := hA.eigenvalues_pos i
    have hb := hB.eigenvalues_pos j
    rcases eq_or_lt_of_le hu with rfl|hu
    · simpa using hb.ne'
    · exact (add_pos_of_pos_of_nonneg (mul_pos hu ha)
        (mul_nonneg (sub_nonneg.mpr hu') hb.le)).ne'

end LiuBound

open Real Set intervalIntegral

namespace LiuBound

theorem log_divided_difference (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ u in (0:ℝ)..1, (a-b)/(u*a+(1-u)*b)) = Real.log a-Real.log b := by
  by_cases h : a=b
  · subst b
    simp
  have hc : a-b≠0 := sub_ne_zero.mpr h
  have he : (fun u : ℝ => (a-b)/(u*a+(1-u)*b)) =
    fun u => (a-b)*(((a-b)*u+b)⁻¹) := by
    funext u
    rw [div_eq_mul_inv]
    congr 2
    ring
  rw [he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) hc b]
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel]
  have h0 : (0:ℝ) ∉ Set.uIcc b a := by
    intro hz
    exact (not_le_of_gt (lt_min hb ha)) hz.1
  rw [integral_inv h0,Real.log_div ha.ne' hb.ne',smul_eq_mul]
  field_simp [hc]

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def integrateEntries (a b : ℝ) (F : ℝ → Mat ι) : Mat ι :=
  Matrix.of fun i j => ∫ t in a..b, F t i j

omit [DecidableEq ι] in
lemma integrateEntries_mul_left (a b : ℝ) (U : Mat ι) (F : ℝ → Mat ι)
    (hF : ∀ i j, IntervalIntegrable (fun t => F t i j) volume a b) :
    integrateEntries a b (fun t => U*F t) = U*integrateEntries a b F := by
  ext i j
  simp only [integrateEntries,Matrix.of_apply,Matrix.mul_apply]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
  · intro k _
    exact (hF k j).const_mul _

omit [DecidableEq ι] in
lemma integrateEntries_mul_right (a b : ℝ) (V : Mat ι) (F : ℝ → Mat ι)
    (hF : ∀ i j, IntervalIntegrable (fun t => F t i j) volume a b) :
    integrateEntries a b (fun t => F t*V) = integrateEntries a b F*V := by
  ext i j
  simp only [integrateEntries,Matrix.of_apply,Matrix.mul_apply]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_mul_const]
  · intro k _
    exact (hF i k).mul_const _

omit [Fintype ι] [DecidableEq ι] in
lemma integrateEntries_congr (a b : ℝ) (F G : ℝ → Mat ι)
    (h : ∀ t ∈ Set.uIcc a b, F t=G t) :
    integrateEntries a b F=integrateEntries a b G := by
  ext i j
  simp only [integrateEntries,Matrix.of_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (fun M : Mat ι => M i j) (h t ht)

omit [DecidableEq ι] in
lemma integral_conjugated (a b : ℝ) (U V : Mat ι) (F : ℝ → Mat ι)
    (hF : ∀ i j, IntervalIntegrable (fun t => F t i j) volume a b) :
    integrateEntries a b (fun t => U*F t*V) = U*integrateEntries a b F*V := by
  have hL (i j : ι) : IntervalIntegrable (fun t => (U*F t) i j) volume a b := by
    simp only [Matrix.mul_apply]
    have hs := IntervalIntegrable.sum (f := fun k t => U i k * F t k j) Finset.univ
        (fun k _ => (hF k j).const_mul (U i k))
    have he : (∑ k : ι, fun t => U i k * F t k j) =
        (fun t => ∑ k : ι, U i k * F t k j) := by
      funext t
      simp
    rw [he] at hs
    exact hs
  rw [integrateEntries_mul_right a b V (fun t => U*F t) hL,integrateEntries_mul_left a b U F hF]

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma denom_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) (u : ℝ) (hu : u∈Set.Icc 0 1) :
    0 < u*a+(1-u)*b := by
  rcases eq_or_lt_of_le hu.1 with h|h
  · rw [←h]
    simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hu.2) hb.le)

lemma log_fraction_continuous (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ContinuousOn (fun u : ℝ => (a-b)/(u*a+(1-u)*b)) (Set.Icc 0 1) := by
  apply continuousOn_const.div
  · fun_prop
  · exact fun u hu => (denom_pos a b ha hb u hu).ne'

theorem matrix_log_difference_integral (A B : Mat ι) (hA : A.PosDef) (hB : B.PosDef) :
    cfc Real.log A-cfc Real.log B =
      integrateEntries 0 1 (fun u => solveMix u A B (A-B)) := by
  let U := spectralU hA.isHermitian
  let V := spectralU hB.isHermitian
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  let F (u : ℝ) : Mat ι := Matrix.of fun i j =>
    (((a i-b j)/(u*a i+(1-u)*b j) : ℝ) : ℂ)*(U.conjTranspose*V) i j
  have hFu : ∀ u ∈ Set.uIcc (0:ℝ) 1, solveMix u A B (A-B)=U*F u*V.conjTranspose := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hh : basisChange U V (solveMix u A B (A-B)) = F u := by
      ext i j
      exact solveMix_difference A B hA hB u hu.1 hu.2 i j
    rw [←hh,basis_change_inverse U V _ (spectralU_right hA.isHermitian) (spectralU_right hB.isHermitian)]
  rw [integrateEntries_congr 0 1 _ _ hFu,integral_conjugated]
  · have he : integrateEntries 0 1 F = basisChange U V (cfc Real.log A-cfc Real.log B) := by
      ext i j
      change (∫ u in (0:ℝ)..1, (((a i-b j)/(u*a i+(1-u)*b j) : ℝ) : ℂ)*
        (U.conjTranspose*V) i j) = _
      rw [intervalIntegral.integral_mul_const]
      have hc : (∫ u in (0:ℝ)..1, (((a i-b j)/(u*a i+(1-u)*b j) : ℝ) : ℂ)) =
          Complex.ofReal (∫ u in (0:ℝ)..1, (a i-b j)/(u*a i+(1-u)*b j)) := by
        exact intervalIntegral.integral_ofReal
      rw [hc,log_divided_difference (a i) (b j) (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)]
      symm
      exact cfc_spectral_difference _ _ U V _ _
        (spectralU_left hA.isHermitian) (spectralU_left hB.isHermitian)
        (spectralU_cfc hA.isHermitian Real.log) (spectralU_cfc hB.isHermitian Real.log) i j
    rw [he,basis_change_inverse U V _ (spectralU_right hA.isHermitian) (spectralU_right hB.isHermitian)]
  · intro i j
    have hh := log_fraction_continuous (a i) (b j) (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)
    have hcont : ContinuousOn (fun u : ℝ => F u i j) (Set.Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn hh).mul continuousOn_const
    exact hcont.intervalIntegrable_of_Icc zero_le_one

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma continuous_superLeft : Continuous (superLeft (ι:=ι)) := by
  apply continuous_matrix
  intro i j
  simp only [superLeft,Matrix.kroneckerMap_apply]
  fun_prop

omit [Fintype ι] in
lemma continuous_superRight : Continuous (superRight (ι:=ι)) := by
  apply continuous_matrix
  intro i j
  simp only [superRight,Matrix.kroneckerMap_apply,Matrix.transpose_apply]
  fun_prop

lemma continuous_superMix {Z : Type*} [TopologicalSpace Z]
    (u : Z → ℝ) (A B : Z → Mat ι)
    (hu : Continuous u) (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun z => superMix (u z) (A z) (B z)) := by
  unfold superMix
  exact (hu.smul (continuous_superLeft.comp hA)).add
    ((continuous_const.sub hu).smul (continuous_superRight.comp hB))

lemma continuous_matrix_inv_of_pos {Z : Type*} [TopologicalSpace Z]
    (A : Z → Mat ι) (hA : Continuous A) (hp : ∀ z, (A z).PosDef) :
    Continuous (fun z => (A z)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hdet : (A z).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hp z).isUnit)
  have hi : ContinuousAt Ring.inverse (A z).det := by
    have he : (Ring.inverse : ℂ → ℂ) = Inv.inv := by
      funext x
      exact Ring.inverse_eq_inv x
    rw [he]
    exact continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv (A z) hi).comp hA.continuousAt

lemma continuous_solveMix {Z : Type*} [TopologicalSpace Z] (u : Z → ℝ)
    (A B X : Z → Mat ι) (hu : Continuous u) (hA : Continuous A) (hB : Continuous B)
    (hX : Continuous X) (hp : ∀ z, (A z).PosDef) (hq : ∀ z, (B z).PosDef)
    (hr : ∀ z, 0≤u z) (hs : ∀ z, u z≤1) :
    Continuous (fun z => solveMix (u z) (A z) (B z) (X z)) := by
  have hi := continuous_matrix_inv_of_pos (fun z => superMix (u z) (A z) (B z))
    (continuous_superMix u A B hu hA hB) (fun z => mix_pos _ (hr z) (hs z) (hp z) (hq z))
  apply continuous_matrix
  intro i j
  simp only [solveMix,unflatten,Matrix.of_apply,Matrix.mulVec,dotProduct,flatten]
  exact continuous_finsetSum _ (fun p _ => (hi.matrix_elem (i,j) p).mul
    (hX.matrix_elem p.1 p.2))

noncomputable def integratedMix (A B X : Mat ι) : Mat ι :=
  integrateEntries 0 1 (fun u => solveMix u A B X)

theorem continuous_integratedMix {Z : Type*} [TopologicalSpace Z]
    (A B X : Z → Mat ι) (hA : Continuous A) (hB : Continuous B)
    (hX : Continuous X) (hp : ∀ z, (A z).PosDef) (hq : ∀ z, (B z).PosDef) :
    Continuous (fun z => integratedMix (A z) (B z) (X z)) := by
  let clamp (u : ℝ) := max 0 (min 1 u)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hl (u : ℝ) : 0≤clamp u := le_max_left _ _
  have hh (u : ℝ) : clamp u≤1 := max_le_iff.mpr ⟨zero_le_one,min_le_left _ _⟩
  have he (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : clamp u=u := by
    rw [uIcc_of_le zero_le_one] at hu
    simp only [clamp,min_eq_right hu.2,max_eq_right hu.1]
  have hcon := continuous_solveMix (Z:=Z×ℝ) (fun p => clamp p.2)
    (fun p => A p.1) (fun p => B p.1) (fun p => X p.1)
    (hc.comp continuous_snd) (hA.comp continuous_fst) (hB.comp continuous_fst)
    (hX.comp continuous_fst) (fun p => hp p.1) (fun p => hq p.1)
    (fun p => hl p.2) (fun p => hh p.2)
  apply continuous_matrix
  intro i j
  have h : Continuous (fun z => ∫ u in (0:ℝ)..1, solveMix (clamp u) (A z) (B z) (X z) i j) :=
    continuous_parametric_intervalIntegral_of_continuous' (hcon.matrix_elem i j) 0 1
  have h' : (fun z => integratedMix (A z) (B z) (X z) i j) =
      (fun z => ∫ u in (0:ℝ)..1, solveMix (clamp u) (A z) (B z) (X z) i j) := by
    funext z
    change (∫ u in (0:ℝ)..1, solveMix u (A z) (B z) (X z) i j) = _
    apply intervalIntegral.integral_congr
    intro u hu
    change solveMix u (A z) (B z) (X z) i j = solveMix (clamp u) (A z) (B z) (X z) i j
    rw [he u hu]
  rw [h']
  exact h

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma solveMix_scale (u r : ℝ) (A B X : Mat ι) :
    solveMix u A B (r • X) = r • solveMix u A B X := by
  ext i j
  simp only [solveMix,unflatten,Matrix.of_apply,Matrix.smul_apply,Matrix.mulVec,dotProduct,flatten]
  simp only [Finset.smul_sum, mul_smul_comm]

lemma integratedMix_scale (r : ℝ) (A B X : Mat ι) :
    integratedMix A B (r • X)=r • integratedMix A B X := by
  ext i j
  simp only [integratedMix,integrateEntries,Matrix.of_apply,solveMix_scale,Matrix.smul_apply]
  exact intervalIntegral.integral_smul r (fun u => solveMix u A B X i j)

lemma line_difference (M X : Mat ι) (s t : ℝ) :
    (M+s • X)-(M+t • X) = (s-t) • X := by
  rw [sub_smul]
  abel

theorem line_log_difference (M X : Mat ι) (s t : ℝ)
    (hs : (M+s • X).PosDef) (ht : (M+t • X).PosDef) :
    cfc Real.log (M+s • X)-cfc Real.log (M+t • X) =
      (s-t) • integratedMix (M+s • X) (M+t • X) X := by
  rw [matrix_log_difference_integral _ _ hs ht]
  change integratedMix (M+s • X) (M+t • X) ((M+s • X)-(M+t • X)) = _
  rw [line_difference,integratedMix_scale]

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set Filter MeasureTheory intervalIntegral Topology

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem log_entry_hasDerivAt (M X : Mat ι) (s : Set ℝ) (hs : IsOpen s)
    (hp : ∀ t ∈ s, (M+t • X).PosDef) (t : ℝ) (ht : t∈s) (i j : ι) :
    HasDerivAt (fun r : ℝ => cfc Real.log (M+r • X) i j)
      (integratedMix (M+t • X) (M+t • X) X i j) t := by
  let g (r : ℝ) := integratedMix (M+r • X) (M+t • X) X i j
  have hg : ContinuousOn g s := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hM : Continuous (fun r : s => M+(r : ℝ) • X) := by fun_prop
    have hh := continuous_integratedMix (Z:=s) (fun r : s => M+(r : ℝ) • X)
      (fun _ => M+t • X) (fun _ => X) hM continuous_const continuous_const
      (fun r => hp r r.property) (fun _ => hp t ht)
    exact hh.matrix_elem i j
  have hg' : ContinuousAt g t := hg.continuousAt (hs.mem_nhds ht)
  rw [hasDerivAt_iff_tendsto_slope]
  have hn : ∀ᶠ r in 𝓝[≠] t, r∈s := mem_nhdsWithin_of_mem_nhds (hs.mem_nhds ht)
  have hne : ∀ᶠ r in 𝓝[≠] t, r≠t := self_mem_nhdsWithin
  apply (hg'.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hn,hne] with r hr hrt
  have hd := congrArg (fun A : Mat ι => A i j) (line_log_difference M X r t (hp r hr) (hp t ht))
  change cfc Real.log (M+r • X) i j - cfc Real.log (M+t • X) i j =
    (r-t) • g r at hd
  rw [slope_def_module]
  change g r = (r-t)⁻¹ • (cfc Real.log (M+r • X) i j - cfc Real.log (M+t • X) i j)
  rw [hd,inv_smul_smul₀ (sub_ne_zero.mpr hrt)]

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_solveMix (u : ℝ) (A X : Mat ι) (hA : A.PosDef) (hu : 0≤u) (hv : u≤1) :
    Matrix.trace (A*solveMix u A A X) = Matrix.trace X := by
  have h := congrArg Matrix.trace (solveMix_eq u A A X (mix_pos u hu hv hA hA))
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_mul_comm (solveMix u A A X) A] at h
  simp only [smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one] at h
  calc
    Matrix.trace (A*solveMix u A A X) =
        (u : ℂ)*Matrix.trace (A*solveMix u A A X) +
          (1-(u : ℂ))*Matrix.trace (A*solveMix u A A X) := by ring
    _ = Matrix.trace X := h

lemma trace_integrateEntries (a b : ℝ) (F : ℝ → Mat ι)
    (hF : ∀ i, IntervalIntegrable (fun t => F t i i) volume a b) :
    Matrix.trace (integrateEntries a b F) = ∫ t in a..b, Matrix.trace (F t) := by
  simp only [Matrix.trace,Matrix.diag_apply,integrateEntries,Matrix.of_apply]
  rw [intervalIntegral.integral_finsetSum]
  exact fun i _ => hF i

lemma trace_integratedMix (A X : Mat ι) (hA : A.PosDef) :
    Matrix.trace (A*integratedMix A A X) = Matrix.trace X := by
  have hcont : ContinuousOn (fun u : ℝ => solveMix u A A X) (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_solveMix (Z:=Icc (0:ℝ) 1) Subtype.val (fun _ => A) (fun _ => A) (fun _ => X)
      continuous_subtype_val continuous_const continuous_const continuous_const (fun _ => hA)
      (fun _ => hA) (fun u => u.property.1) (fun u => u.property.2)
  have hentry (i j : ι) : IntervalIntegrable (fun u => solveMix u A A X i j) volume 0 1 := by
    have h : ContinuousOn (fun u => solveMix u A A X i j) (Icc 0 1) :=
      ((continuous_id.matrix_elem i j).continuousOn.comp hcont (mapsTo_univ _ _))
    exact h.intervalIntegrable_of_Icc zero_le_one
  change Matrix.trace (A*integrateEntries 0 1 (fun u => solveMix u A A X)) = _
  rw [←integrateEntries_mul_left 0 1 A _ hentry]
  have hprod : ContinuousOn (fun u : ℝ => A*solveMix u A A X) (Icc 0 1) :=
    continuousOn_const.mul hcont
  rw [trace_integrateEntries]
  · rw [intervalIntegral.integral_congr (g:=fun _ => Matrix.trace X)]
    · simp
    · intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      exact trace_solveMix u A X hA hu.1 hu.2
  · intro i
    have h : ContinuousOn (fun u => (A*solveMix u A A X) i i) (Icc 0 1) :=
      ((continuous_id.matrix_elem i i).continuousOn.comp hprod (mapsTo_univ _ _))
    exact h.intervalIntegrable_of_Icc zero_le_one

lemma line_entry_hasDerivAt (M X : Mat ι) (t : ℝ) (i j : ι) :
    HasDerivAt (fun r : ℝ => (M+r • X) i j) (X i j) t := by
  have h := (hasDerivAt_id t).ofReal_comp.mul_const (X i j)
  have h' := h.const_add (M i j)
  simpa using h'

theorem trace_entropy_derivative (M X : Mat ι) (s : Set ℝ) (hs : IsOpen s)
    (hp : ∀ t ∈ s, (M+t • X).PosDef) (t : ℝ) (ht : t∈s) :
    HasDerivAt (fun r : ℝ => Matrix.trace ((M+r • X)*cfc Real.log (M+r • X)))
      (Matrix.trace (X*cfc Real.log (M+t • X))+Matrix.trace X) t := by
  let A := M+t • X
  let D := integratedMix A A X
  have h (i j : ι) : HasDerivAt
      (fun r : ℝ => (M+r • X) i j*cfc Real.log (M+r • X) j i)
      (X i j*cfc Real.log A j i + A i j*D j i) t := by
    exact (line_entry_hasDerivAt M X t i j).mul (log_entry_hasDerivAt M X s hs hp t ht j i)
  have htrace : HasDerivAt
      (fun r : ℝ => ∑ i, ∑ j, (M+r • X) i j*cfc Real.log (M+r • X) j i)
      (∑ i, ∑ j, (X i j*cfc Real.log A j i + A i j*D j i)) t :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => h i j))
  have hsum : (∑ i, ∑ j, (X i j*cfc Real.log A j i + A i j*D j i)) =
      Matrix.trace (X*cfc Real.log A)+Matrix.trace X := by
    rw [←trace_integratedMix A X (hp t ht)]
    simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,D,Finset.sum_add_distrib]
  rw [hsum] at htrace
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A] using htrace

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def tracePair (X Y : Mat ι) : ℝ := (Matrix.trace (X*Y)).re

noncomputable def entropyLine (M X : Mat ι) (t : ℝ) : ℝ :=
  tracePair (M+t • X) (cfc Real.log (M+t • X))

noncomputable def entropyGradient (M X : Mat ι) (t : ℝ) : ℝ :=
  tracePair X (cfc Real.log (M+t • X)) + (Matrix.trace X).re

noncomputable def entropyHessian (M X : Mat ι) (t : ℝ) : ℝ :=
  tracePair X (integratedMix (M+t • X) (M+t • X) X)

lemma realPart_derivative {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun r => (f r).re) f'.re t := by
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h)

theorem entropyLine_derivative (M X : Mat ι) (s : Set ℝ) (hs : IsOpen s)
    (hp : ∀ t ∈ s, (M+t • X).PosDef) (t : ℝ) (ht : t∈s) :
    HasDerivAt (entropyLine M X) (entropyGradient M X t) t := by
  exact realPart_derivative (trace_entropy_derivative M X s hs hp t ht)

theorem entropyGradient_derivative (M X : Mat ι) (s : Set ℝ) (hs : IsOpen s)
    (hp : ∀ t ∈ s, (M+t • X).PosDef) (t : ℝ) (ht : t∈s) :
    HasDerivAt (entropyGradient M X) (entropyHessian M X t) t := by
  let A := M+t • X
  let D := integratedMix A A X
  have h (i j : ι) : HasDerivAt
      (fun r : ℝ => X i j*cfc Real.log (M+r • X) j i)
      (X i j*D j i) t :=
    (log_entry_hasDerivAt M X s hs hp t ht j i).const_mul (X i j)
  have htrace : HasDerivAt
      (fun r : ℝ => ∑ i, ∑ j, X i j*cfc Real.log (M+r • X) j i)
      (∑ i, ∑ j, X i j*D j i) t :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => h i j))
  have ht' : HasDerivAt (fun r : ℝ => Matrix.trace (X*cfc Real.log (M+r • X)))
      (Matrix.trace (X*D)) t := by
    simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply] using htrace
  exact (realPart_derivative ht').add_const (Matrix.trace X).re

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def quadratic (v : ι → ℂ) (A : Mat ι) : ℝ :=
  (star v ⬝ᵥ A.mulVec v).re

lemma quadratic_mono (v : ι → ℂ) (A B : Mat ι) (h : A≤B) :
    quadratic v A ≤ quadratic v B := by
  have hp := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  have hh : 0 ≤ (star v ⬝ᵥ (B-A).mulVec v).re := by
    exact hp.1
  simp only [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re] at hh
  exact sub_nonneg.mp hh

lemma quadratic_add (v : ι → ℂ) (A B : Mat ι) :
    quadratic v (A+B)=quadratic v A+quadratic v B := by
  simp [quadratic,Matrix.add_mulVec,dotProduct_add]

lemma quadratic_scale (v : ι → ℂ) (r : ℝ) (A : Mat ι) :
    quadratic v (r • A)=r*quadratic v A := by
  simp [quadratic,Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul]

lemma tracePair_solveMix (A B X : Mat ι) (hX : X.IsHermitian) (u : ℝ) :
    tracePair X (solveMix u A B X) = quadratic (flatten X) ((superMix u A B)⁻¹) := by
  unfold tracePair quadratic
  congr 1
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    flatten,solveMix,unflatten,Matrix.of_apply,Fintype.sum_prod_type,Pi.star_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←hX.apply j i]

lemma tracePair_integratedMix (A B X : Mat ι) (hA : A.PosDef) (hB : B.PosDef) :
    tracePair X (integratedMix A B X) =
      ∫ u in (0:ℝ)..1, tracePair X (solveMix u A B X) := by
  have hcont : ContinuousOn (fun u : ℝ => solveMix u A B X) (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_solveMix (Z:=Icc (0:ℝ) 1) Subtype.val (fun _ => A) (fun _ => B) (fun _ => X)
      continuous_subtype_val continuous_const continuous_const continuous_const (fun _ => hA)
      (fun _ => hB) (fun u => u.property.1) (fun u => u.property.2)
  have hentry (i j : ι) : IntervalIntegrable (fun u => solveMix u A B X i j) volume 0 1 :=
    (((continuous_id.matrix_elem i j).continuousOn.comp hcont (mapsTo_univ _ _))).intervalIntegrable_of_Icc zero_le_one
  have hprod : ContinuousOn (fun u : ℝ => X*solveMix u A B X) (Icc 0 1) :=
    continuousOn_const.mul hcont
  have htrace : IntervalIntegrable (fun u => Matrix.trace (X*solveMix u A B X)) volume 0 1 :=
    (continuous_id.matrix_trace.continuousOn.comp hprod (mapsTo_univ _ _)).intervalIntegrable_of_Icc zero_le_one
  unfold tracePair integratedMix
  rw [←integrateEntries_mul_left 0 1 X _ hentry,trace_integrateEntries]
  · exact (Complex.reCLM.intervalIntegral_comp_comm htrace).symm
  · intro i
    exact ((continuous_id.matrix_elem i i).continuousOn.comp hprod (mapsTo_univ _ _)).intervalIntegrable_of_Icc zero_le_one

lemma paired_quadratic (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian)
    (u t : ℝ) (hu : 0≤u) (hv : u≤1) (ht : 0≤t) (ht' : t<1) :
    (tracePair X (solveMix u (M+t • X) (M+t • X) X)+
      tracePair X (solveMix u (M-t • X) (M-t • X) X))/2 ≤
      (1-t^2)⁻¹ * tracePair X (solveMix u M M X) := by
  simp only [tracePair_solveMix _ _ X hX]
  have h := quadratic_mono (flatten X) _ _ (paired_mix_bound M X hM hp hn u t hu hv ht ht')
  rw [quadratic_scale,quadratic_add,quadratic_scale] at h
  linarith only [h]

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set MeasureTheory intervalIntegral

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma line_pos (M X : Mat ι) (hM : M.PosDef) (hp : (M+X).PosSemidef)
    (hn : (M-X).PosSemidef) (t : ℝ) (ht : -1<t) (ht' : t<1) :
    (M+t • X).PosDef := by
  by_cases h : 0≤t
  · have he : M+t • X = (1-t) • M+t • (M+X) := by
      rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul]
    rw [he]
    exact (hM.smul (sub_pos.mpr ht')).add_posSemidef (hp.smul h)
  · have he : M+t • X = (1+t) • M+(-t) • (M-X) := by
      rw [smul_sub,←add_sub_assoc,←add_smul,add_neg_cancel_right,one_smul,neg_smul,sub_neg_eq_add]
    rw [he]
    exact (hM.smul (by linarith)).add_posSemidef (hn.smul (by linarith))

lemma tracePair_solveMix_cont (A B X : Mat ι) (hA : A.PosDef) (hB : B.PosDef) :
    ContinuousOn (fun u : ℝ => tracePair X (solveMix u A B X)) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc := continuous_solveMix (Z:=Icc (0:ℝ) 1) Subtype.val (fun _ => A) (fun _ => B) (fun _ => X)
      continuous_subtype_val continuous_const continuous_const continuous_const (fun _ => hA)
      (fun _ => hB) (fun u => u.property.1) (fun u => u.property.2)
  exact Complex.continuous_re.comp ((continuous_const.mul hc).matrix_trace)

theorem central_hessian_bound (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian)
    (t : ℝ) (ht : 0≤t) (ht' : t<1) :
    (entropyHessian M X t + entropyHessian M X (-t))/2 ≤
      (1-t^2)⁻¹ * entropyHessian M X 0 := by
  have hplus := line_pos M X hM hp hn t (by linarith) ht'
  have hminus := line_pos M X hM hp hn (-t) (by linarith) (by linarith)
  simp only [entropyHessian,zero_smul,add_zero]
  rw [tracePair_integratedMix _ _ X hplus hplus,
    tracePair_integratedMix _ _ X hminus hminus,
    tracePair_integratedMix _ _ X hM hM]
  let f (u : ℝ) := tracePair X (solveMix u (M+t • X) (M+t • X) X)
  let g (u : ℝ) := tracePair X (solveMix u (M+(-t) • X) (M+(-t) • X) X)
  let k (u : ℝ) := tracePair X (solveMix u M M X)
  have hf : IntervalIntegrable f volume 0 1 := (tracePair_solveMix_cont _ _ X hplus hplus).intervalIntegrable_of_Icc zero_le_one
  have hg : IntervalIntegrable g volume 0 1 := (tracePair_solveMix_cont _ _ X hminus hminus).intervalIntegrable_of_Icc zero_le_one
  have hk : IntervalIntegrable k volume 0 1 := (tracePair_solveMix_cont _ _ X hM hM).intervalIntegrable_of_Icc zero_le_one
  change ((∫ u in (0:ℝ)..1, f u)+(∫ u in (0:ℝ)..1, g u))/2 ≤
    (1-t^2)⁻¹*(∫ u in (0:ℝ)..1, k u)
  rw [←intervalIntegral.integral_add hf hg,←intervalIntegral.integral_div,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (hf.add hg).div_const 2
  · exact hk.const_mul _
  · intro u hu
    simpa only [f,g,k,neg_smul,sub_eq_add_neg] using paired_quadratic M X hM hp hn hX u t hu.1 hu.2 ht ht'

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound

noncomputable def binaryGap (t : ℝ) : ℝ :=
  ((1+t)*Real.log (1+t)+(1-t)*Real.log (1-t))/2

noncomputable def binaryGradient (t : ℝ) : ℝ :=
  (Real.log (1+t)-Real.log (1-t))/2

lemma binaryGap_continuous : Continuous binaryGap := by
  unfold binaryGap
  have h₁ := Real.continuous_mul_log.comp (continuous_const.add continuous_id : Continuous fun t : ℝ => 1+t)
  have h₂ := Real.continuous_mul_log.comp (continuous_const.sub continuous_id : Continuous fun t : ℝ => 1-t)
  exact (h₁.add h₂).div_const 2

lemma binaryGap_zero : binaryGap 0=0 := by simp [binaryGap]
lemma binaryGap_one : binaryGap 1=Real.log 2 := by
  unfold binaryGap
  norm_num
lemma binaryGradient_zero : binaryGradient 0=0 := by simp [binaryGradient]

lemma binaryGap_derivative (t : ℝ) (ht : -1<t) (ht' : t<1) :
    HasDerivAt binaryGap (binaryGradient t) t := by
  have hplus : 1+t≠0 := by linarith
  have hminus : 1-t≠0 := by linarith
  have ha : HasDerivAt (fun r : ℝ => 1+r) 1 t := (hasDerivAt_id t).const_add 1
  have hb : HasDerivAt (fun r : ℝ => 1-r) (-1) t := (hasDerivAt_id t).const_sub 1
  have h := ((ha.mul (ha.log hplus)).add (hb.mul (hb.log hminus))).div_const 2
  convert h using 1
  · rfl
  · unfold binaryGradient
    field_simp [hplus,hminus]
    <;> ring

lemma binaryGradient_derivative (t : ℝ) (ht : -1<t) (ht' : t<1) :
    HasDerivAt binaryGradient (1-t^2)⁻¹ t := by
  have hplus : 1+t≠0 := by linarith
  have hminus : 1-t≠0 := by linarith
  have hprod : 1-t^2≠0 := by nlinarith
  have ha : HasDerivAt (fun r : ℝ => 1+r) 1 t := (hasDerivAt_id t).const_add 1
  have hb : HasDerivAt (fun r : ℝ => 1-r) (-1) t := (hasDerivAt_id t).const_sub 1
  have h := ((ha.log hplus).sub (hb.log hminus)).div_const 2
  convert h using 1
  · rfl
  · field_simp [hplus,hminus,hprod]
    <;> ring

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix Set

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def centralGap (M X : Mat ι) (t : ℝ) : ℝ :=
  (entropyLine M X t + entropyLine M X (-t))/2-entropyLine M X 0

noncomputable def centralGradient (M X : Mat ι) (t : ℝ) : ℝ :=
  (entropyGradient M X t-entropyGradient M X (-t))/2

lemma centralGap_zero (M X : Mat ι) : centralGap M X 0=0 := by
  simp [centralGap]

lemma centralGradient_zero (M X : Mat ι) : centralGradient M X 0=0 := by
  simp [centralGradient]

lemma centralGap_derivative (M X : Mat ι) (hM : M.PosDef) (hp : (M+X).PosSemidef)
    (hn : (M-X).PosSemidef) (t : ℝ) (ht : -1<t) (ht' : t<1) :
    HasDerivAt (centralGap M X) (centralGradient M X t) t := by
  let s := Ioo (-1:ℝ) 1
  have hpos (r : ℝ) (hr : r∈s) := line_pos M X hM hp hn r hr.1 hr.2
  have h₁ := entropyLine_derivative M X s isOpen_Ioo hpos t ⟨ht,ht'⟩
  have h₂ := entropyLine_derivative M X s isOpen_Ioo hpos (-t) ⟨by linarith,by linarith⟩
  have h := ((h₁.add (h₂.comp t (hasDerivAt_neg t))).div_const 2).sub_const (entropyLine M X 0)
  unfold centralGap centralGradient
  simpa only [Function.comp_def,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,mul_neg, mul_one,sub_eq_add_neg] using h

lemma centralGradient_derivative (M X : Mat ι) (hM : M.PosDef) (hp : (M+X).PosSemidef)
    (hn : (M-X).PosSemidef) (t : ℝ) (ht : -1<t) (ht' : t<1) :
    HasDerivAt (centralGradient M X) ((entropyHessian M X t+entropyHessian M X (-t))/2) t := by
  let s := Ioo (-1:ℝ) 1
  have hpos (r : ℝ) (hr : r∈s) := line_pos M X hM hp hn r hr.1 hr.2
  have h₁ := entropyGradient_derivative M X s isOpen_Ioo hpos t ⟨ht,ht'⟩
  have h₂ := entropyGradient_derivative M X s isOpen_Ioo hpos (-t) ⟨by linarith,by linarith⟩
  have h := (h₁.sub (h₂.comp t (hasDerivAt_neg t))).div_const 2
  unfold centralGradient
  simpa only [Function.comp_def,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,mul_neg,mul_one,sub_eq_add_neg,neg_neg] using h

lemma compare_on_Icc (f f' : ℝ → ℝ) (r : ℝ) (hr : 0≤r)
    (h : ∀ t∈Icc 0 r, HasDerivAt f (f' t) t)
    (h' : ∀ t∈Icc 0 r, 0≤f' t) :
    f 0≤f r := by
  have hm : MonotoneOn f (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(h t (interior_subset ht)).deriv]
      exact h' t (interior_subset ht)
  exact hm ⟨le_rfl,hr⟩ ⟨hr,le_rfl⟩ hr

theorem central_gap_bound (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian)
    (r : ℝ) (hr : 0≤r) (hr' : r<1) :
    centralGap M X r ≤ entropyHessian M X 0 * binaryGap r := by
  let C := entropyHessian M X 0
  have hgradient (t : ℝ) (ht : 0≤t) (ht' : t<1) :
      centralGradient M X t ≤ C*binaryGradient t := by
    have h := compare_on_Icc (fun u => C*binaryGradient u-centralGradient M X u)
      (fun u => C*(1-u^2)⁻¹-(entropyHessian M X u+entropyHessian M X (-u))/2)
      t ht
      (fun u hu => ((binaryGradient_derivative u (by linarith [hu.1]) (lt_of_le_of_lt hu.2 ht')).const_mul C).sub
        (centralGradient_derivative M X hM hp hn u (by linarith [hu.1]) (lt_of_le_of_lt hu.2 ht')))
      (fun u hu => sub_nonneg.mpr (by
        simpa [C,mul_comm] using central_hessian_bound M X hM hp hn hX u hu.1 (lt_of_le_of_lt hu.2 ht')))
    simp only [binaryGradient_zero,centralGradient_zero,mul_zero,sub_zero] at h
    exact sub_nonneg.mp h
  have h := compare_on_Icc (fun u => C*binaryGap u-centralGap M X u)
    (fun u => C*binaryGradient u-centralGradient M X u) r hr
    (fun u hu => ((binaryGap_derivative u (by linarith [hu.1]) (lt_of_le_of_lt hu.2 hr')).const_mul C).sub
      (centralGap_derivative M X hM hp hn u (by linarith [hu.1]) (lt_of_le_of_lt hu.2 hr')))
    (fun u hu => sub_nonneg.mpr (hgradient u hu.1 (lt_of_le_of_lt hu.2 hr')))
  simp only [binaryGap_zero,centralGap_zero,mul_zero,sub_zero] at h
  exact sub_nonneg.mp h

end LiuBound

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix Set Filter Topology

namespace LiuBound
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma entropy_cfc (A : Mat ι) (hA : A.IsHermitian) :
    A*cfc Real.log A = cfc (fun x : ℝ => x*Real.log x) A := by
  have hc : (spectrum ℝ A).Finite := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  change A*cfc Real.log A = cfc (fun x : ℝ => id x*Real.log x) A
  rw [cfc_mul id Real.log A (hc.continuousOn _) (hc.continuousOn _),cfc_id ℝ (a:=A) hA.isSelfAdjoint]

lemma entropyLine_continuous (M X : Mat ι) (hM : M.IsHermitian) (hX : X.IsHermitian) :
    Continuous (entropyLine M X) := by
  have hp (t : ℝ) : (M+t • X).IsHermitian := by
    exact hM.add (hX.smul (k:=t) (by rfl))
  have hcont : Continuous (fun t : ℝ => M+t • X) := by fun_prop
  have hc := Continuous.cfc_of_mem_nhdsSet (A:=Mat ι) (s:=Set.univ)
    (fun x : ℝ => x*Real.log x) (Filter.univ_mem) hcont
    (fun t => (hp t).isSelfAdjoint) Real.continuous_mul_log.continuousOn
  have he : entropyLine M X = fun t : ℝ => (Matrix.trace
      (cfc (fun x : ℝ => x*Real.log x) (M+t • X))).re := by
    funext t
    simp only [entropyLine,tracePair,entropy_cfc _ (hp t)]
  rw [he]
  exact Complex.continuous_re.comp hc.matrix_trace

theorem central_gap_endpoint (M X : Mat ι) (hM : M.PosDef)
    (hp : (M+X).PosSemidef) (hn : (M-X).PosSemidef) (hX : X.IsHermitian) :
    centralGap M X 1 ≤ entropyHessian M X 0 * Real.log 2 := by
  have hc : Continuous (centralGap M X) := by
    unfold centralGap
    have h := entropyLine_continuous M X hM.isHermitian hX
    exact ((h.add (h.comp continuous_neg)).div_const 2).sub continuous_const
  have hd : Continuous (fun t => entropyHessian M X 0 * binaryGap t) :=
    continuous_const.mul binaryGap_continuous
  have hclosed : IsClosed {t : ℝ | centralGap M X t ≤ entropyHessian M X 0 * binaryGap t} :=
    isClosed_le hc hd
  have hh : Ioo (0:ℝ) 1 ⊆ {t : ℝ | centralGap M X t ≤ entropyHessian M X 0 * binaryGap t} :=
    fun t ht => central_gap_bound M X hM hp hn hX t ht.1.le ht.2
  have h1 : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  have he := hclosed.closure_subset_iff.mpr hh h1
  change centralGap M X 1 ≤ entropyHessian M X 0*binaryGap 1 at he
  simpa only [binaryGap_one] using he

end LiuBound
