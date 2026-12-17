module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace valuation_height_bounds_4

open Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma mul_char_homomorphism (s t : ZMod p) : scaled_additive_character (s + t) = scaled_additive_character s * scaled_additive_character t := by
  simp only [scaled_additive_character, mul_add, AddChar.map_add_eq_mul]

private lemma character_sum_rewrite {c : ℂ} {s t s' t' : ZMod p} (h : s + t = s' + t') :
    scaled_additive_character s * (c * scaled_additive_character t) = c * scaled_additive_character s' * scaled_additive_character t' := by
  rw [mul_left_comm, mul_assoc, ← mul_char_homomorphism, ← mul_char_homomorphism, h]

private noncomputable def matrix_from_additive_character (a b : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun x y => if y = x + a then scaled_additive_character (-(2 * x + a) * b) else 0

private lemma weil_pairing_as_inner_product (φ : ZMod p → ℂ) (a b : ZMod p) :
    bilinear_sum_over_zmod_p φ a b = star φ ⬝ᵥ (matrix_from_additive_character a b *ᵥ φ) := by
  simp only [bilinear_sum_over_zmod_p, dotProduct, mulVec, matrix_from_additive_character, Pi.star_apply, RCLike.star_def, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => by ring

private lemma additive_character_orthogonality (hp : 5 ≤ p) (a x y : ZMod p) :
    ∑ b : ZMod p, scaled_additive_character (-(2 * x + a) * b) * starRingEnd ℂ (scaled_additive_character (-(2 * y + a) * b)) =
      if x = y then (p : ℂ) else 0 := by
  have hp' : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h2p
    omega
  have h_four_le_b_pow : (48 : ZMod p) ≠ 0 := by
    intro h
    have p_dvd_pow4_times_3 : p ∣ 2 ^ 4 * 3 := (ZMod.natCast_eq_zero_iff _ p).1 (by exact_mod_cast h)
    rcases (Nat.Prime.dvd_mul hp').1 p_dvd_pow4_times_3 with h' | h'
    · have := Nat.le_of_dvd (by norm_num) (hp'.dvd_of_dvd_pow h')
      omega
    · have := Nat.le_of_dvd (by norm_num) h'
      omega
  have log_height_bound : ∀ b : ZMod p, (48 : ZMod p)⁻¹ * (-(2 * x + a) * b) + -((48 : ZMod p)⁻¹ * (-(2 * y + a) * b)) =
      b * ((48 : ZMod p)⁻¹ * 2 * (y - x)) := fun b => by ring
  simp only [scaled_additive_character, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, log_height_bound]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have kernel_nonzero : (48 : ZMod p)⁻¹ * 2 * (y - x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero h_four_le_b_pow) h2) (sub_ne_zero.2 (Ne.symm hxy))
    simp [kernel_nonzero, hxy]

private lemma weil_pairing_sum_over_pairs (hp : 5 ≤ p) (u w : ZMod p → ℂ) :
    ∑ v : Fin 2 → ZMod p, bilinear_sum_over_zmod_p u (v 1) (v 0) * starRingEnd ℂ (bilinear_sum_over_zmod_p w (v 1) (v 0)) =
      (p : ℂ) * ((star w ⬝ᵥ u) * starRingEnd ℂ (star w ⬝ᵥ u)) := by
  have exp_nilpotent_intertiner : ∀ a b, bilinear_sum_over_zmod_p u a b * starRingEnd ℂ (bilinear_sum_over_zmod_p w a b) = ∑ x, ∑ y,
      (u (x + a) * starRingEnd ℂ (u x) * (starRingEnd ℂ (w (y + a)) * w y)) *
        (scaled_additive_character (-(2 * x + a) * b) * starRingEnd ℂ (scaled_additive_character (-(2 * y + a) * b))) := by
    intro a b
    simp only [bilinear_sum_over_zmod_p, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [← (piFinTwoEquiv fun _ => ZMod p).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, exp_nilpotent_intertiner]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
      (u (x + a) * starRingEnd ℂ (u x) * (starRingEnd ℂ (w (y + a)) * w y)) *
        (scaled_additive_character (-(2 * x + a) * b) * starRingEnd ℂ (scaled_additive_character (-(2 * y + a) * b))) =
      ∑ x : ZMod p, u (x + a) * starRingEnd ℂ (w (x + a)) * (starRingEnd ℂ (u x) * w x * p) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, additive_character_orthogonality hp, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  simp only [hinner]
  rw [Finset.sum_comm]
  have hshift : ∀ x : ZMod p, ∑ a : ZMod p, u (x + a) * starRingEnd ℂ (w (x + a)) *
      (starRingEnd ℂ (u x) * w x * p) = ∑ z : ZMod p, u z * starRingEnd ℂ (w z) *
      (starRingEnd ℂ (u x) * w x * p) :=
    fun x => Equiv.sum_comp (Equiv.addLeft x) fun z => u z * starRingEnd ℂ (w z) *
      (starRingEnd ℂ (u x) * w x * p)
  simp only [hshift, dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma weil_pairing_equivariance {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ)
    (g : SL(2, ZMod p)) (a b : ZMod p) :
    matrix_from_additive_character (g 1 0 * b + g 1 1 * a) (g 0 0 * b + g 0 1 * a) * ρ g = ρ g * matrix_from_additive_character a b := by
  have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [det_fin_two] at this
  ext x z
  simp only [mul_apply, matrix_from_additive_character, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (z - a) (fun y _ hy => ite_eq_right fun h => hy (eq_sub_of_add_eq h.symm))
    (by simp), ite_eq_left (by ring)]
  by_cases hγ : g 1 0 = 0
  · obtain ⟨c, -, hc⟩ := hρ.2.2.2 g hγ
    rw [hc, hc]
    simp only [hγ, zero_mul, zero_add, mul_zero, sub_zero] at det_bound_divisibility ⊢
    by_cases h1 : z - a = g 0 0 * x
    · rw [ite_eq_left (by linear_combination h1 - a * det_bound_divisibility), ite_eq_left h1]
      refine character_sum_rewrite ?_
      linear_combination (2 * g 0 1 * a * x - a * b + g 0 1 * g 1 1 * a ^ 2) * det_bound_divisibility + 2 * b * h1
    · rw [ite_eq_right (fun h => h1 (by linear_combination h + a * det_bound_divisibility)), ite_eq_right h1]
      simp
  · obtain ⟨c, hc⟩ := hρ.2.2.1 g hγ
    rw [hc, hc]
    refine character_sum_rewrite ?_
    field_simp
    linear_combination (2 * x * a + (g 1 0 * b + g 1 1 * a) * a) * det_bound_divisibility

private lemma weil_pairing_SL2_invariance {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ)
    (g : SL(2, ZMod p)) (φ : ZMod p → ℂ) (v : Fin 2 → ZMod p) :
    bilinear_sum_over_zmod_p (ρ g *ᵥ φ) ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0) = bilinear_sum_over_zmod_p φ (v 1) (v 0) := by
  have boolean_component_weight : ∀ i, (g.1 *ᵥ v) i = g i 0 * v 0 + g i 1 * v 1 := fun i => by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hunit : (ρ g)ᴴ * ρ g = 1 := mul_eq_one_comm.mp (hρ.1 g)
  rw [weil_pairing_as_inner_product, weil_pairing_as_inner_product, boolean_component_weight, boolean_component_weight, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, weil_pairing_equivariance hρ, ← Matrix.mul_assoc, hunit,
    Matrix.one_mul]

private lemma inverse_matrices_act_trivially (h k : SL(2, ZMod p)) (hk : h * k = 1) (v : Fin 2 → ZMod p) :
    h.1 *ᵥ (k.1 *ᵥ v) = v := by
  simpa [← mulVec_mulVec] using congrArg (fun M : SL(2, ZMod p) => M.1 *ᵥ v) hk

theorem spectral_norm_inequality_result : spectral_norm_inequality := by
  intro p _ ρ hp hρ g φ φ'
  let e : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) :=
    { toFun := fun v => g.1 *ᵥ v
      invFun := fun v => (g⁻¹).1 *ᵥ v
      left_inv := fun v => by simpa using inverse_matrices_act_trivially g⁻¹ g (inv_mul_cancel g) v
      right_inv := fun v => by simpa using inverse_matrices_act_trivially g g⁻¹ (mul_inv_cancel g) v }
  have hsum := weil_pairing_sum_over_pairs hp (ρ g *ᵥ φ) φ'
  have hleft : (p : ℝ) * ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ^ 2 = ‖∑ v : Fin 2 → ZMod p,
      bilinear_sum_over_zmod_p (ρ g *ᵥ φ) (v 1) (v 0) * starRingEnd ℂ (bilinear_sum_over_zmod_p φ' (v 1) (v 0))‖ := by
    rw [hsum, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_natCast]
    norm_cast
    rw [Real.norm_of_nonneg (by positivity)]
  rw [hleft]
  calc _ ≤ ∑ v : Fin 2 → ZMod p,
        ‖bilinear_sum_over_zmod_p (ρ g *ᵥ φ) (v 1) (v 0) * starRingEnd ℂ (bilinear_sum_over_zmod_p φ' (v 1) (v 0))‖ := norm_sum_le _ _
    _ = ∑ v : Fin 2 → ZMod p, ‖bilinear_sum_over_zmod_p (ρ g *ᵥ φ) (v 1) (v 0)‖ * ‖bilinear_sum_over_zmod_p φ' (v 1) (v 0)‖ := by
        simp only [norm_mul, RCLike.norm_conj]
    _ = ∑ v : Fin 2 → ZMod p, ‖bilinear_sum_over_zmod_p (ρ g *ᵥ φ) ((e v) 1) ((e v) 0)‖ * ‖bilinear_sum_over_zmod_p φ' ((e v) 1) ((e v) 0)‖ :=
        (Equiv.sum_comp e (fun w => ‖bilinear_sum_over_zmod_p (ρ g *ᵥ φ) (w 1) (w 0)‖ * ‖bilinear_sum_over_zmod_p φ' (w 1) (w 0)‖)).symm
    _ = _ := by simp only [e, Equiv.coe_fn_mk, weil_pairing_SL2_invariance hρ]

end valuation_height_bounds_4
