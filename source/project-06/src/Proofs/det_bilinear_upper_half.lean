module
public import Proofs.modular_form_fourier
public import Proofs.modular_form_quotient

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace modular_forms_core.weighted_finsupp_sum_def
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem det_sub_formula (X Y : mat2_zmod_p p) : matrix_trace_product_adjugate X Y = (X + Y).det - X.det - Y.det := by
  simp only [matrix_trace_product_adjugate, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Matrix.add_apply]
  ring

theorem det_sub_symmetric (X Y : mat2_zmod_p p) : matrix_trace_product_adjugate X Y = matrix_trace_product_adjugate Y X := by
  rw [det_sub_formula, det_sub_formula, add_comm]; ring

theorem det_sub_add_left (X X' Y : mat2_zmod_p p) : matrix_trace_product_adjugate (X + X') Y = matrix_trace_product_adjugate X Y + matrix_trace_product_adjugate X' Y := by
  simp [matrix_trace_product_adjugate, add_mul]

theorem sub_neg_iff (U : Sub p) (X : mat2_zmod_p p) : is_orthogonal_family U (-X) ↔ is_orthogonal_family U X := by
  simp [is_orthogonal_family, matrix_trace_product_adjugate]

theorem add_char_sum_over_subspace (U : Sub p) (Y : mat2_zmod_p p) :
    ∑ X, (if X ∈ U then ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) else 0) =
      if is_orthogonal_family U Y then (p : ℂ) ^ finrank (ZMod p) U else 0 := by
  split_ifs with h
  · have e : ∀ X, (if X ∈ U then ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) else 0) = if X ∈ U then (1 : ℂ) else 0 := by
      intro X
      split_ifs with hX
      · rw [det_sub_symmetric, h X hX]; simp
      · rfl
    simp only [e, Finset.sum_boole]
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := U)
    rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  · simp only [is_orthogonal_family, not_forall] at h
    obtain ⟨Z, morphism_evaluation_at_points, kernel_nonzero⟩ := h
    have h1 : ZMod.stdAddChar (-matrix_trace_product_adjugate Z Y) ≠ 1 := by
      intro h
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h
      exact kernel_nonzero (by rw [det_sub_symmetric]; exact neg_eq_zero.1 (ZMod.injective_stdAddChar h))
    have h2 := Equiv.sum_comp (Equiv.addLeft Z)
      fun X => (if X ∈ U then ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) else 0)
    simp only [Equiv.coe_addLeft, U.add_mem_iff_right morphism_evaluation_at_points, det_sub_add_left, neg_add, AddChar.map_add_eq_mul,
      ← mul_ite_zero, ← Finset.mul_sum] at h2
    by_contra h3
    exact h1 (mul_right_cancel₀ h3 (h2.trans (one_mul _).symm))

def scaled_y0 (t : ℝ) (ht : 0 < t) : ℍ := UpperHalfPlane.mk (Complex.I * t) (by simpa using ht)

theorem upper_half_plane_point_sq (t : ℝ) (ht : 0 < t) : (scaled_y0 t ht : ℂ) ^ 2 = -((t ^ 2 : ℝ) : ℂ) := by
  simp [scaled_y0, mul_pow]

omit [Fact p.Prime] in
theorem q_param_power_at_imaginary_point (t : ℝ) (ht : 0 < t) (m : ℕ) :
    Function.Periodic.qParam p (scaled_y0 t ht) ^ m = ((exp (-2 * π * m * t / p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  simp only [scaled_y0, UpperHalfPlane.coe_mk]
  push_cast
  linear_combination (2 * π * m * t / p : ℂ) * Complex.I_sq

theorem modular_group_s_action_on_imaginary_point (t : ℝ) (ht : 0 < t) : ModularGroup.S • scaled_y0 t ht = scaled_y0 t⁻¹ (inv_pos.2 ht) := by
  rw [UpperHalfPlane.modular_S_smul]
  ext1
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [scaled_y0, UpperHalfPlane.coe_mk]
  push_cast
  apply inv_eq_of_mul_eq_one_right
  field_simp
  simp

def q_coeff_base (y m : ℕ) : ℝ := exp (-2 * π * m / √y)
def q_coeff_weighted (p i y m : ℕ) : ℝ := y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2)

theorem constraint_vector {G : mat2_zmod_p p → ℍ → ℂ} {g : ℕ → mat2_zmod_p p → ℂ} (hG : eigenform_coefficient_property_def G g) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    ∃ s, HasSum (fun m => (q_coeff_base y m : ℂ) * ∑ X, if X ∈ U then g m X else 0) s ∧
      HasSum (fun m => (q_coeff_weighted p i y m : ℂ) * ∑ X, if is_orthogonal_family U X then g m X else 0) (-s) := by
  obtain ⟨exp_nilpotent_intertiner, -, hS⟩ := hG
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hs : 0 < √(y : ℝ) := sqrt_pos.2 hy0
  have ht : 0 < √(y : ℝ) / p := by positivity
  have key : ∀ (S : mat2_zmod_p p → Prop) t (ht : 0 < t), HasSum
      (fun m : ℕ => ((exp (-2 * π * m * t / p) : ℝ) : ℂ) * ∑ X, if S X then g m X else 0)
      (∑ X, if S X then G X (scaled_y0 t ht) else 0) := fun S t ht => by
    simp only [Finset.mul_sum]
    refine hasSum_sum fun X _ => ?_
    split_ifs
    · have h := (exp_nilpotent_intertiner X).2 (scaled_y0 t ht)
      simp only [pow_zero, one_mul, q_param_power_at_imaginary_point] at h
      simpa only [mul_comm] using h
    · simp [hasSum_zero]
  refine ⟨_, by
    convert key (· ∈ U) _ (inv_pos.2 ht) using 4 with m
    unfold q_coeff_base
    congr 1
    field_simp, ?_⟩
  have h := (key (is_orthogonal_family U) _ ht).mul_left ((y / p ^ (4 - i) : ℝ) : ℂ)
  convert h using 1
  · funext m
    rw [← mul_assoc, ← Complex.ofReal_mul]
    unfold q_coeff_weighted
    congr 4
    field_simp
  · have hX : ∀ X, (if X ∈ U then G X (scaled_y0 _ (inv_pos.2 ht)) else 0) = (scaled_y0 _ ht : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
        ∑ Y, (if X ∈ U then ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) else 0) * G Y (scaled_y0 _ ht)) := fun X => by
      rw [← modular_group_s_action_on_imaginary_point _ ht, hS]
      split_ifs <;> simp
    simp only [hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, add_char_sum_over_subspace, hU]
    simp only [upper_half_plane_point_sq, div_pow, sq_sqrt hy0.le, ite_mul, zero_mul, ← mul_ite_zero, ← Finset.mul_sum]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have e : (p : ℂ) ^ 4 = p ^ i * p ^ (4 - i) := by rw [← pow_add]; congr 1; omega
    generalize (∑ X : mat2_zmod_p p, if is_orthogonal_family U X then G X (scaled_y0 _ ht) else 0) = z
    push_cast
    field_simp
    rw [e]; ring

end
end modular_forms_core.weighted_finsupp_sum_def
