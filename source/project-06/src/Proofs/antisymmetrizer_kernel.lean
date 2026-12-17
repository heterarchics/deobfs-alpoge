module
public import Proofs.power_series_convergence
public import Proofs.fourier_weierstrass_lemma
import Proofs.summable_power_series_eval

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [InvolutiveNeg ι] {H H' : ι → ι → ℂ} {v w : ι → ℂ}

private def antisymmetrizer_kernel (Z X : ι) : ℂ := (if X = Z then 1 else 0) - if X = -Z then 1 else 0

private theorem antisymmetrizer_applied (Z : ι) (w : ι → ℂ) : ∑ X, antisymmetrizer_kernel Z X * w X = w Z - w (-Z) := by
  simp [antisymmetrizer_kernel, sub_mul, Finset.sum_sub_distrib]

private theorem antisymmetrized_system_iff (hH : ∀ Z, H (-Z) = H Z) (boolean_component_weight : ∀ Z, v (-Z) = v Z) :
    (Matrix.of fun Z X => H Z X + antisymmetrizer_kernel Z X) *ᵥ w = v ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have key : ∀ Z, ((Matrix.of fun Z X => H Z X + antisymmetrizer_kernel Z X) *ᵥ w) Z =
      ∑ X, H Z X * w X + (w Z - w (-Z)) := fun Z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      antisymmetrizer_applied]
  refine ⟨fun h => ?_, fun h => funext fun Z => by rw [key, h.2, h.1, sub_self, add_zero]⟩
  have h1 : ∀ Z, ∑ X, H Z X * w X + (w Z - w (-Z)) = v Z := fun Z =>
    (key Z).symm.trans (congrFun h Z)
  have h2 : ∀ X, w (-X) = w X := fun X => by
    have ha := h1 X
    have hb := h1 (-X)
    rw [hH, boolean_component_weight, neg_neg] at hb
    linear_combination (hb - ha) / 2
  exact ⟨h2, fun Z => by simpa [h2] using h1 Z⟩

private theorem antisymmetrized_nonsingular_iff (hH : ∀ Z, H (-Z) = H Z) :
    (Matrix.of fun Z X => H Z X + antisymmetrizer_kernel Z X).det ≠ 0 ↔
      ∀ w : ι → ℂ, (∀ X, w (-X) = w X) → (∀ Z, ∑ X, H Z X * w X = 0) → w = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [antisymmetrized_system_iff (v := 0) hH fun _ => rfl, Pi.zero_apply]
  push Not
  exact ⟨fun h w h1 h2 => by_contra fun h0 => (h w h0 h1).elim fun Z morphism_evaluation_at_points => morphism_evaluation_at_points (h2 Z),
    fun h w h0 h1 => by_contra fun hn => h0 (h w h1 (by simpa using hn))⟩

private theorem antisymmetrized_inverse_iff (hH : ∀ Z, H (-Z) = H Z) (boolean_component_weight : ∀ Z, v (-Z) = v Z)
    (hD : (Matrix.of fun Z X => H Z X + antisymmetrizer_kernel Z X).det ≠ 0) :
    (Matrix.of fun Z X => H Z X + antisymmetrizer_kernel Z X)⁻¹ *ᵥ v = w ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have hu := isUnit_iff_ne_zero.mpr hD
  rw [← antisymmetrized_system_iff hH boolean_component_weight]
  constructor <;> rintro rfl
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem antisymmetrized_nonsingular_transfer (hH : ∀ Z, H (-Z) = H Z) (h_apply_9 : ∀ Z, H' (-Z) = H' Z)
    (L : (ι → ℂ) → ι → ℂ) (hL : ∀ w Z, ∑ X, H' Z X * w X = ∑ X, H Z X * L w X)
    (heven : ∀ w, (∀ X, w (-X) = w X) → ∀ X, L w (-X) = L w X) (hinj : ∀ w, L w = 0 → w = 0)
    (hD : (Matrix.of fun Z X => H Z X + antisymmetrizer_kernel Z X).det ≠ 0) :
    (Matrix.of fun Z X => H' Z X + antisymmetrizer_kernel Z X).det ≠ 0 :=
  (antisymmetrized_nonsingular_iff h_apply_9).mpr fun w hw h0 =>
    hinj w ((antisymmetrized_nonsingular_iff hH).mp hD _ (heven w hw) fun Z => (hL w Z).symm.trans (h0 Z))

end Linear

section analytic_divisibility_contour

open scoped Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ι → ℍ → ℂ} {V : ι → ℍ → ℂ}

private theorem det_of_mdiff_matrix (hM : ∀ i k, MDiff (M i k)) :
    MDiff fun τ : ℍ => (Matrix.of fun i k => M i k τ).det := by
  have : (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det) =
      ∑ σ : Equiv.Perm ι, (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, M (σ i) i := by
    funext τ
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact MDifferentiable.sum fun σ _ =>
    mdifferentiable_const.mul (MDifferentiable.prod fun i _ => hM _ _)

private theorem mdifferentiable_matrix_inverse_times_vector (hM : ∀ i k, MDiff (M i k)) (hV : ∀ i, MDiff (V i))
    (k : ι) {τ : ℍ} (hτ : (Matrix.of fun i k => M i k τ).det ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) τ := by
  have : (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) =
      (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det)⁻¹ *
        fun τ : ℍ => (Matrix.of fun i l => (if l = k then V i else M i l) τ).det := by
    funext τ
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul,
      Pi.mul_apply, Pi.inv_apply]
    congr 2
    ext i l
    by_cases h : l = k <;> simp [h]
  rw [this]
  refine ((det_of_mdiff_matrix hM τ).inv hτ).mul (det_of_mdiff_matrix (fun i l => ?_) τ)
  split_ifs
  exacts [hV i, hM i l]

end analytic_divisibility_contour

section Series

open Function.Periodic

private theorem hassum_shift_index_valuation_height_bounds_5_3 {c : ℤ → ℂ} {A K : ℕ} (hc : ∀ m : ℤ, m < -(A : ℤ) → c m = 0)
    (hAK : A ≤ K) {q s : ℂ} (h : HasSum (fun n : ℕ => c ((n : ℤ) - A) * q ^ n) (q ^ A * s)) :
    HasSum (fun n : ℕ => c ((n : ℤ) - K) * q ^ n) (q ^ K * s) := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hAK
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hc _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  refine (hasSum_nat_add_iff' B).mp ?_
  rw [hz, sub_zero]
  convert h.mul_left (q ^ B) using 1
  · funext n
    rw [show ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A by push_cast; ring, pow_add]
    ring
  · ring

private theorem hassum_subseries_by_divisibility {N : ℕ} (hN : 0 < N) {u : ℕ → ℂ} {q s : ℂ}
    (h : HasSum (fun k => u k * (q ^ N) ^ k) s) :
    HasSum (fun n => (if N ∣ n then u (n / N) else 0) * q ^ n) s := by
  refine ((mul_right_injective₀ hN.ne').hasSum_iff fun n hn => ?_).mp ?_
  · rw [ite_eq_right, zero_mul]
    rintro ⟨k, rfl⟩
    exact hn ⟨k, rfl⟩
  · convert h using 1
    funext k
    simp [Nat.mul_div_cancel_left k hN, pow_mul]

variable {ι : Type*} [Fintype ι] {N E : ℕ} {g : ℕ → ι → ℂ}

private def qexpansion_compatibility (N E : ℕ) (g : ℕ → ι → ℂ) (f : ι → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop :=
  ∃ (φ : ι → ℕ → ℂ) (ψ : ℕ → ℂ),
    (∀ k (τ : ℍ), HasSum (fun n => φ k n * qParam N τ ^ n) (qParam N τ ^ E * f k τ)) ∧
    (∀ τ : ℍ, HasSum (fun n => ψ n * qParam N τ ^ n) (qParam N τ ^ E * Ψ τ)) ∧
    ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), φ k (n - m) * g m k = ψ n

private theorem qexpansion_compatibility.eval_finset_sum_valuation_height_bounds_5 {κ : Type*} [Fintype κ] {f : κ → ι → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, qexpansion_compatibility N E g (f i) (Ψ i)) (a : κ → ℂ) :
    qexpansion_compatibility N E g (fun k τ => ∑ i, a i * f i k τ) fun τ => ∑ i, a i * Ψ i τ := by
  choose φ ψ hφ hψ hg using h
  refine ⟨fun k n => ∑ i, a i * φ i k n, fun n => ∑ i, a i * ψ i n, fun k τ => ?_, fun τ => ?_,
    fun n => ?_⟩
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hφ i k τ).mul_left (a i)
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hψ i τ).mul_left (a i)
  · simp only [← hg, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

private theorem qexpansion_compatibility.qexpansion_compatibility_add_symmetric [DecidableEq ι] [InvolutiveNeg ι] {f : ι → ℍ → ℂ}
    {Ψ : ℍ → ℂ} (h : qexpansion_compatibility N E g f Ψ) (hg : ∀ m X, g m (-X) = g m X) (Z : ι) :
    qexpansion_compatibility N E g (fun X τ => f X τ + antisymmetrizer_kernel Z X) Ψ := by
  obtain ⟨φ, ψ, hφ, hψ, hfg⟩ := h
  refine ⟨fun X n => φ X n + (if n = E then 1 else 0) * antisymmetrizer_kernel Z X, ψ, fun X τ => ?_, hψ,
    fun n => ?_⟩
  · have h1 : HasSum (fun n => (if n = E then 1 else 0) * antisymmetrizer_kernel Z X * qParam N τ ^ n)
        (qParam N τ ^ E * antisymmetrizer_kernel Z X) := by
      convert hasSum_single (f := fun n => (if n = E then 1 else 0) * antisymmetrizer_kernel Z X * qParam N τ ^ n)
        E (fun n hn => by simp [hn]) using 1
      simp [mul_comm]
    simpa only [add_mul, mul_add] using (hφ X τ).add h1
  · simp only [add_mul, Finset.sum_add_distrib, hfg, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, antisymmetrizer_applied, hg, sub_self, mul_zero, Finset.sum_const_zero,
      add_zero]

end Series

variable {p : ℕ} [Fact p.Prime]

section Fourier

private theorem bilinear_form_symmetric_valuation_height_bounds_5_2 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_trace_product_adjugate X Y = matrix_trace_product_adjugate Y X := by
  simp [matrix_trace_product_adjugate, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem bilinear_form_neg_first_valuation_height_bounds_5 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_trace_product_adjugate (-X) Y = -matrix_trace_product_adjugate X Y := by
  simp [matrix_trace_product_adjugate]

private theorem fourier_transform_adjunction (f w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ X, fourier_transform_on_matrices f X * w X = ∑ X, f X * fourier_transform_on_matrices w X := by
  simp only [fourier_transform_on_matrices, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  rw [bilinear_form_symmetric_valuation_height_bounds_5_2]
  ring

private theorem fourier_transform_even_symmetry {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ X, w (-X) = w X)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : fourier_transform_on_matrices w (-X) = fourier_transform_on_matrices w X := by
  unfold fourier_transform_on_matrices
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun Y => ?_
  rw [Equiv.neg_apply, hw, bilinear_form_neg_first_valuation_height_bounds_5, bilinear_form_symmetric_valuation_height_bounds_5_2 X (-Y), bilinear_form_neg_first_valuation_height_bounds_5, bilinear_form_symmetric_valuation_height_bounds_5_2 Y]

private theorem fourier_transform_involution (hL : fourier_analytic_identities)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    fourier_transform_on_matrices (fourier_transform_on_matrices w) X = w (-X) := by
  rw [← (hL p).1 w X]
  simp only [fourier_transform_on_matrices, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
  ring

private theorem det_neg_eq_det_2x2_valuation_height_bounds_5_3 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem modular_group_S_squared (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  rw [modular_S_smul, modular_S_smul]
  ext
  simp

private theorem std_add_char_mul_neg_eq_one (a : ZMod p) : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem coefficient_structure_def.T_transform_additive_character {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : coefficient_structure_def F A c)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    F X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * F X τ := by
  obtain ⟨⟨-, hs⟩, -, hcong⟩ := h X
  have hζ : ∀ n : ℕ, std_add_char_zmod p ^ n = ZMod.stdAddChar (n : ZMod p) := fun n => by
    rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have h1 := hs (ModularGroup.T • τ)
  rw [qparam_modular_T_transform] at h1
  have h2 := (hs τ).mul_left (ZMod.stdAddChar ((A : ZMod p) - X.det))
  have h3 : (std_add_char_zmod p * Function.Periodic.qParam p τ) ^ A * F X (ModularGroup.T • τ) =
      ZMod.stdAddChar ((A : ZMod p) - X.det) * (Function.Periodic.qParam p τ ^ A * F X τ) := by
    refine h1.unique ?_
    convert h2 using 1
    funext n
    by_cases hn : (((n : ℤ) - A : ℤ) : ZMod p) = -X.det
    · rw [mul_pow, hζ, show (A : ZMod p) - X.det = n by push_cast at hn; linear_combination -hn]
      ring
    · simp [hcong _ hn]
  have h4 : ZMod.stdAddChar (A : ZMod p) * Function.Periodic.qParam p τ ^ A ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (std_add_char_mul_neg_eq_one _))
      (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
  refine mul_left_cancel₀ h4 ?_
  rw [mul_pow, hζ, sub_eq_add_neg, AddChar.map_add_eq_mul] at h3
  linear_combination h3

end Fourier

section height_data_structure_ultrafilter_limit_independence

open Function.Periodic Filter
open scoped Manifold

variable {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}

private theorem qparam_one_pow_p (z : ℂ) : qParam (1 : ℕ) z = qParam (p : ℝ) z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul, Nat.cast_one, Complex.ofReal_one,
    Complex.ofReal_natCast]
  congr 1
  field_simp

private theorem poincare_series_modular_bound {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A d K : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : coefficient_structure_def F A c)
    (hg : ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) {P : Polynomial ℂ} {b : ℕ → ℂ}
    (hb : qparam_expansion_property 1 d (fun τ => P.eval (modular_j_invariant_ratio τ)) b)
    (h_lift_preserves_pair : ∀ n : ℤ, convolution_sum A c g n = if 0 ≤ n + d then n * b (n + d).toNat else 0)
    (hK : A + d ≤ K) : qexpansion_compatibility p (p * K) g F (normalized_derivative_valuation_height_bounds_5 P) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hAK : A ≤ p * K := (le_of_add_le_left hK).trans (Nat.le_mul_of_pos_left K hp)
  refine ⟨fun X n => c ((n : ℤ) - (p * K : ℕ)) X,
    fun n => if p ∣ n then convolution_sum A c g (((n / p : ℕ) : ℤ) - K) else 0,
    fun X τ => hassum_shift_index_valuation_height_bounds_5_3 (c := fun m => c m X) (hc X).2.1 hAK ((hc X).1.2 τ), fun τ => ?_,
    fun n => ?_⟩
  · refine hassum_subseries_by_divisibility hp (u := fun k => convolution_sum A c g ((k : ℤ) - K)) ?_
    rw [pow_mul, ← qparam_one_pow_p]
    refine hassum_shift_index_valuation_height_bounds_5_3 (A := d) (fun m hm => ?_) (le_of_add_le_right hK) ?_
    · rw [h_lift_preserves_pair, ite_eq_right (by omega)]
    · simpa [h_lift_preserves_pair] using qparam_has_sum_identity hb τ
  · beta_reduce
    split_ifs with hn
    · obtain ⟨s, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left s hp, convolution_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      have adjoin_le_k_prime : (A : ℤ) ≤ p * K := by exact_mod_cast hAK
      have hs : (0 : ℤ) ≤ p * s := by positivity
      have e : ((s : ℤ) - K) * p = p * s - p * K := by ring
      rw [e]
      symm
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (by
        have : ((p * s : ℕ) : ℤ) = p * s := Nat.cast_mul p s
        omega)) fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
      · rw [(hc X).2.1 _ (by simp only [Finset.mem_range] at hm; omega), zero_mul]
      · rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
        push_cast
        ring_nf
    · refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun m hm => ?_
      by_cases hm' : (m : ZMod p) = X.det
      · rw [(hc X).2.2 _ fun h => hn ?_, zero_mul]
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))] at h
        push_cast at h
        rw [← ZMod.natCast_eq_zero_iff]
        rw [ZMod.natCast_self] at h
        linear_combination h + hm'
      · rw [hg m X hm', mul_zero]

private structure good_function_structure_valuation_height_bounds_5 (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop where
  smoothness_2 : ∀ X, MDiff (f X)
  smoothness : MDiff Ψ
  modular_s_transform : ∀ X τ, f X (ModularGroup.S • τ) = fourier_transform_on_matrices (fun Y => f Y τ) X
  equivariance_t : ∀ X τ, f X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * f X τ
  psi_transform_s : ∀ τ, Ψ (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * Ψ τ
  psi_t_invariant : ∀ τ, Ψ (ModularGroup.T • τ) = Ψ τ
  h_qexp_compat : ∀ᶠ K in atTop, qexpansion_compatibility p (p * K) g f Ψ

private theorem good_function_structure_valuation_height_bounds_5.eval_finset_sum_valuation_height_bounds_5 {κ : Type*} [Fintype κ]
    {f : κ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, good_function_structure_valuation_height_bounds_5 g (f i) (Ψ i)) (a : κ → ℂ) :
    good_function_structure_valuation_height_bounds_5 g (fun X τ => ∑ i, a i * f i X τ) fun τ => ∑ i, a i * Ψ i τ where
  smoothness_2 X := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul ((h i).smoothness_2 X) using 1
    funext τ
    simp
  smoothness := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul (h i).smoothness using 1
    funext τ
    simp
  modular_s_transform X τ := by
    simp only [(h _).modular_s_transform, fourier_transform_on_matrices, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun i _ => by ring
  equivariance_t X τ := by simp only [(h _).equivariance_t, Finset.mul_sum, mul_left_comm (a _)]
  psi_transform_s τ := by simp only [(h _).psi_transform_s, Finset.mul_sum, mul_left_comm (a _)]
  psi_t_invariant τ := by simp only [(h _).psi_t_invariant]
  h_qexp_compat := (eventually_all.mpr fun i => (h i).h_qexp_compat).mono fun _ hK => qexpansion_compatibility.eval_finset_sum_valuation_height_bounds_5 hK a

variable {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}

private theorem lambda_vanishing_symmetry (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0) :
    (∀ m X, linear_map_coefficient_extraction lam m (-X) = linear_map_coefficient_extraction lam m X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → linear_map_coefficient_extraction lam m X = 0 := by
  refine ⟨fun m X => ?_, fun m X hm => ?_⟩
  · have := is_homogeneous_2 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨m, X, rfl⟩)))
    rw [map_sub, sub_eq_zero] at this
    rw [linear_map_coefficient_extraction, linear_map_coefficient_extraction, this]
  · rw [linear_map_coefficient_extraction, is_homogeneous_2 _ (Submodule.mem_sup_right
      (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))), Rat.cast_zero]

private theorem rational_weak_modular_form.existence_of_polynomial_for_lambda_function (hL : fourier_analytic_identities) (h_gen_membership : j_invariant_surjective_equiv) {a : ℕ → ℤ}
    (ha : qparam_expansion_property 1 1 modular_j_invariant_ratio fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : rational_weak_modular_form F) :
    ∃ P : Polynomial ℂ, good_function_structure_valuation_height_bounds_5 (linear_map_coefficient_extraction lam) F (normalized_derivative_valuation_height_bounds_5 P) := by
  obtain ⟨A, c, hc⟩ := hF.1.1
  obtain ⟨P, b, hb, h_lift_preserves_pair⟩ := period_relation_via_polynomial h_gen_membership ha ha0 lam is_homogeneous_2 hF hc
  exact ⟨P, fun X => (hc X).1.1, modular_derivative_smooth hb.1, hF.1.2, hc.T_transform_additive_character,
    modular_transform_weight2 h_gen_membership hb.1, modular_form_invariant_under_modular_group h_gen_membership, (eventually_ge_atTop _).mono fun K hK =>
      poincare_series_modular_bound hc (lambda_vanishing_symmetry is_homogeneous_2).2 hb h_lift_preserves_pair hK⟩

private theorem existence_of_theta_functions_modular_transform (hL : fourier_analytic_identities) (hW : theta_modular_covariance)
    (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5) (hS : distinct_j_invariants_and_beta_pair) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    (h_gen_membership : j_invariant_surjective_equiv) {a : ℕ → ℤ} (ha : qparam_expansion_property 1 1 modular_j_invariant_ratio fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0) :
    ∃ (H : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
      (V : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), (∀ Z, good_function_structure_valuation_height_bounds_5 (linear_map_coefficient_extraction lam) (H Z) (V Z)) ∧
      (∀ Z, H (-Z) = H Z) ∧ (∀ Z, V (-Z) = V Z) ∧
      ∃ τ, (Matrix.of fun Z X => H Z X τ + antisymmetrizer_kernel Z X).det ≠ 0 := by
  obtain ⟨τ₁, hτ₁⟩ := h_gen_membership.1 1
  have key : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ,
      ∃ (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ),
        (∀ X, v (-X) = v X) → good_function_structure_valuation_height_bounds_5 (linear_map_coefficient_extraction lam) f Ψ ∧ ∀ X, f X τ₁ = v X := by
    intro v
    by_cases boolean_component_weight : ∀ X, v (-X) = v X
    · obtain ⟨n, F, s, hF, hs⟩ := even_function_modular_decomposition hW hE hG hS left_kernel_of_one_minus_eps
        (τ₁ := τ₁) (by rw [hτ₁]; norm_num) (by rw [hτ₁]; norm_num) v boolean_component_weight
      choose P hP using fun i => (hF i).existence_of_polynomial_for_lambda_function hL h_gen_membership ha ha0 is_homogeneous_2
      exact ⟨_, _, fun _ => ⟨good_function_structure_valuation_height_bounds_5.eval_finset_sum_valuation_height_bounds_5 hP s, hs⟩⟩
    · exact ⟨0, 0, fun h => absurd h boolean_component_weight⟩
  choose f Ψ hf using key
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun Z X =>
    (if X = Z then 1 else 0) + if X = -Z then 1 else 0
  have boolean_component_weight : ∀ Z X, v Z (-X) = v Z X := fun Z X => by
    simp only [v, neg_eq_iff_eq_neg (a := X), neg_neg, add_comm]
  have hv' : ∀ Z, v (-Z) = v Z := fun Z => funext fun X => by simp only [v, neg_neg, add_comm]
  refine ⟨fun Z => f (v Z), fun Z => Ψ (v Z), fun Z => (hf _ (boolean_component_weight Z)).1,
    fun Z => congrArg f (hv' Z), fun Z => congrArg Ψ (hv' Z), τ₁, ?_⟩
  have : (Matrix.of fun Z X => f (v Z) X τ₁ + antisymmetrizer_kernel Z X) = Matrix.diagonal fun _ => 2 := by
    ext Z X
    rw [Matrix.of_apply, (hf _ (boolean_component_weight Z)).2, Matrix.diagonal_apply]
    simp only [v, antisymmetrizer_kernel, eq_comm (a := Z)]
    split_ifs <;> norm_num
  rw [this, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => two_ne_zero

end height_data_structure_ultrafilter_limit_independence

open scoped Manifold in
theorem main_theta_series_construction (hL : fourier_analytic_identities) (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5) (hS : distinct_j_invariants_and_beta_pair) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    (h_gen_membership : j_invariant_surjective_equiv) {a : ℕ → ℤ} (ha : qparam_expansion_property 1 1 modular_j_invariant_ratio (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0) :
    ∃ (D : ℍ → ℂ) (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), MDiff D ∧ (∃ τ, D τ ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ) ∧
      (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0) ∧ (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
        (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * G Y τ)) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ) ∧
      (∀ F, rational_weak_modular_form F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
        ∑ X, F X τ * G X τ = normalized_derivative_valuation_height_bounds_5 P τ) ∧
      ∃ y₀ : ℝ, ∀ τ : ℍ, y₀ < τ.im → D τ ≠ 0 ∧
        ∀ X, HasSum (fun m => linear_map_coefficient_extraction lam m X * Function.Periodic.qParam p τ ^ m) (G X τ) := by
  obtain ⟨H, V, special_repr_impl, hH, hV, τ₀, h_tau0_nonneg⟩ :=
    existence_of_theta_functions_modular_transform hL hW hE hG hS left_kernel_of_one_minus_eps h_gen_membership ha ha0 is_homogeneous_2
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_apply_9 : ∀ τ Z, (fun X => H (-Z) X τ) = fun X => H Z X τ := fun τ Z => by rw [hH]
  have h_solution_exists : ∀ τ w, (Matrix.of fun Z X => H Z X τ + antisymmetrizer_kernel Z X).det ≠ 0 →
      ((Matrix.of fun Z X => H Z X τ + antisymmetrizer_kernel Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w ↔
        (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X τ * w X = V Z τ) :=
    fun τ w => antisymmetrized_inverse_iff (h_apply_9 τ) fun Z => congrFun (hV Z) τ
  have hM : ∀ Z X, MDiff fun τ => H Z X τ + antisymmetrizer_kernel Z X := fun Z X =>
    ((special_repr_impl Z).smoothness_2 X).add mdifferentiable_const
  obtain ⟨K, hK⟩ := (Filter.eventually_all.mpr fun Z => (special_repr_impl Z).h_qexp_compat).exists
  choose μ ν hμ hν hg using fun Z => (hK Z).qexpansion_compatibility_add_symmetric (lambda_vanishing_symmetry is_homogeneous_2).1 Z
  have h_fourier_transform : ∀ τ w Z, ∑ X, H Z X (ModularGroup.S • τ) * w X = ∑ X, H Z X τ * fourier_transform_on_matrices w X :=
    fun τ w Z => by simp only [(special_repr_impl Z).modular_s_transform, fourier_transform_adjunction]
  have h_modular_bound : ∀ (τ : ℍ) (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Z,
      ∑ X, H Z X (ModularGroup.T • τ) * (ZMod.stdAddChar X.det * w X) = ∑ X, H Z X τ * w X :=
    fun τ w Z => Finset.sum_congr rfl fun X _ => by
      rw [(special_repr_impl Z).equivariance_t]
      linear_combination H Z X τ * w X * std_add_char_mul_neg_eq_one X.det
  have kernel_nonzero : ∀ b : ZMod p, ZMod.stdAddChar b ≠ 0 := fun b =>
    left_ne_zero_of_mul_eq_one (std_add_char_mul_neg_eq_one b)
  have h_last_hyp_3 : ∀ τ, (Matrix.of fun Z X => H Z X τ + antisymmetrizer_kernel Z X).det ≠ 0 →
      (Matrix.of fun Z X => H Z X (ModularGroup.S • τ) + antisymmetrizer_kernel Z X).det ≠ 0 := fun τ =>
    antisymmetrized_nonsingular_transfer (h_apply_9 τ) (h_apply_9 _) fourier_transform_on_matrices (h_fourier_transform τ) (fun _ => fourier_transform_even_symmetry)
      fun w hw => funext fun X => by
        have := fourier_transform_involution hL w (-X)
        rw [hw, neg_neg] at this
        simpa [fourier_transform_on_matrices] using this.symm
  have h_d_in_adjoin : ∀ τ, (Matrix.of fun Z X => H Z X τ + antisymmetrizer_kernel Z X).det ≠ 0 ↔
      (Matrix.of fun Z X => H Z X (ModularGroup.T • τ) + antisymmetrizer_kernel Z X).det ≠ 0 := fun τ =>
    ⟨antisymmetrized_nonsingular_transfer (h_apply_9 τ) (h_apply_9 _) (fun w X => ZMod.stdAddChar (-X.det) * w X)
      (fun w Z => Finset.sum_congr rfl fun X _ => by rw [(special_repr_impl Z).equivariance_t]; ring)
      (fun w hw X => by rw [hw, det_neg_eq_det_2x2_valuation_height_bounds_5_3])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (kernel_nonzero _),
    antisymmetrized_nonsingular_transfer (h_apply_9 _) (h_apply_9 τ) (fun w X => ZMod.stdAddChar X.det * w X)
      (fun w Z => (h_modular_bound τ w Z).symm) (fun w hw X => by rw [hw, det_neg_eq_det_2x2_valuation_height_bounds_5_3])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (kernel_nonzero _)⟩
  refine ⟨fun τ => (Matrix.of fun Z X => H Z X τ + antisymmetrizer_kernel Z X).det,
    fun X τ => ((Matrix.of fun Z X => H Z X τ + antisymmetrizer_kernel Z X)⁻¹ *ᵥ fun Z => V Z τ) X,
    det_of_mdiff_matrix hM, ⟨τ₀, h_tau0_nonneg⟩,
    fun X τ hτ => mdifferentiable_matrix_inverse_times_vector hM (fun Z => (special_repr_impl Z).smoothness) X hτ,
    fun τ => ⟨h_last_hyp_3 τ, fun h => by simpa only [modular_group_S_squared] using h_last_hyp_3 _ h⟩, h_d_in_adjoin,
    fun X τ hτ => ?_, fun X τ hτ => ?_, fun F hF => ?_, qexpansion_linear_system_solution hp hμ hν hg h_tau0_nonneg⟩
  · obtain ⟨heven, h_lift_preserves_pair⟩ := (h_solution_exists τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + antisymmetrizer_kernel Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    have := (h_solution_exists _ (fun X => (τ : ℂ) ^ 2 * fourier_transform_on_matrices w X) (h_last_hyp_3 τ hτ)).mpr
      ⟨fun X => by rw [fourier_transform_even_symmetry heven], fun Z => by
        simp only [mul_left_comm _ ((τ : ℂ) ^ 2), ← Finset.mul_sum]
        rw [h_fourier_transform, (special_repr_impl Z).psi_transform_s, ← h_lift_preserves_pair]
        simp only [fourier_transform_involution hL, heven]⟩
    rw [this]
    beta_reduce
    rw [← fourier_transform_even_symmetry heven, fourier_transform_on_matrices]
    simp only [bilinear_form_neg_first_valuation_height_bounds_5]
  · obtain ⟨heven, h_lift_preserves_pair⟩ := (h_solution_exists τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + antisymmetrizer_kernel Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    exact congrFun ((h_solution_exists _ (fun X => ZMod.stdAddChar X.det * w X) ((h_d_in_adjoin τ).mp hτ)).mpr
      ⟨fun X => by rw [heven, det_neg_eq_det_2x2_valuation_height_bounds_5_3], fun Z => by rw [h_modular_bound, h_lift_preserves_pair, (special_repr_impl Z).psi_t_invariant]⟩) X
  · obtain ⟨P, hP⟩ := hF.existence_of_polynomial_for_lambda_function hL h_gen_membership ha ha0 is_homogeneous_2
    obtain ⟨K', φ, ψ, hφ, hψ, hfg⟩ := hP.h_qexp_compat.exists
    exact ⟨P, fun τ hτ => qexpansion_product_identity hp hμ hν hg hφ hψ hfg hτ⟩

end valuation_height_bounds_3
