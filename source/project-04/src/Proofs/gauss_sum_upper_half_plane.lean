module
public import Proofs.rational_modular_forms

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma hasSum_fintype_prod_swap {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {F : ι → ℕ → E} {s : ι → E}
    (h : ∀ i, HasSum (F i) (s i)) : HasSum (fun det_of_composed_matrix : ℕ × ι => F det_of_composed_matrix.2 det_of_composed_matrix.1) (∑ i, s i) := by
  have hF : (fun det_of_composed_matrix : ℕ × ι => F det_of_composed_matrix.2 det_of_composed_matrix.1) = fun det_of_composed_matrix => ∑ i, if det_of_composed_matrix.2 = i then F i det_of_composed_matrix.1 else 0 := by
    funext det_of_composed_matrix
    simp
  rw [hF]
  refine hasSum_sum fun i _ => ?_
  have hinj : Function.Injective (fun m : ℕ => (m, i)) := fun a b hab => (Prod.mk.inj hab).1
  rw [← hinj.hasSum_iff]
  · simpa [Function.comp_def] using h i
  · rintro ⟨m, j⟩ h_m_le_j
    have hji : j ≠ i := fun hji => h_m_le_j ⟨m, by simp [hji]⟩
    simp [hji]

private lemma bilinear_form_neg_antisym (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_trace_product_adjugate (-Y) X = -matrix_trace_product_adjugate X Y := by
  simp only [matrix_trace_product_adjugate, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

private lemma gauss_sum_proportional_matrix (hL : fourier_analytic_identities) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ X, (if matrix_trace_product_adjugate X ψ = 0 then ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) else 0) =
      (p : ℂ) ^ 3 * (if ∃ k : ZMod p, Y = k • ψ then 1 else 0) := by
  have h := (hL p).2 ψ hψ (-Y)
  have has_deriv_at_smul_single : (∃ k : ZMod p, -Y = k • ψ) ↔ ∃ k : ZMod p, Y = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [hk, _root_.neg_smul]⟩
  simp only [bilinear_form_neg_antisym, has_deriv_at_smul_single] at h
  exact h

variable (p) in
private noncomputable def upper_half_plane_sqrt_p : ℍ :=
  UpperHalfPlane.mk (Complex.I * (((√p)⁻¹ : ℝ) : ℂ)) (by
    have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
    simp [this, (Fact.out : p.Prime).pos])

private lemma sqrt_ne_zero' : (√(p : ℝ) : ℂ) ≠ 0 := by
  have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  exact_mod_cast this.ne'

omit [Fact p.Prime] in
private lemma sqrt_p_squared_eq_p : (√(p : ℝ) : ℂ) ^ 2 = p := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

private lemma tau_squared_eq_neg_inv_p : ((upper_half_plane_sqrt_p p : ℂ)) ^ 2 = -((p : ℂ))⁻¹ := by
  simp only [upper_half_plane_sqrt_p, UpperHalfPlane.coe_mk, mul_pow, Complex.I_sq, Complex.ofReal_inv, inv_pow,
    sqrt_p_squared_eq_p]
  ring

private lemma q_param_at_tau :
    Function.Periodic.qParam p (upper_half_plane_sqrt_p p) = ((exp (-2 * π / (p * √p)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [upper_half_plane_sqrt_p, UpperHalfPlane.coe_mk]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma qparam_periodic_at_smul :
    Function.Periodic.qParam p ((ModularGroup.S • upper_half_plane_sqrt_p p : ℍ) : ℂ) = ((exp (-2 * π / √p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, UpperHalfPlane.modular_S_smul]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) = (√(p : ℝ) : ℂ) ^ 2 := sqrt_p_squared_eq_p.symm
  simp only [upper_half_plane_sqrt_p, UpperHalfPlane.coe_mk]
  push_cast
  rw [hp]
  field_simp

private lemma real_exp_pow_nat (a : ℝ) (m : ℕ) : ((exp a : ℝ) : ℂ) ^ m = ((exp (m * a) : ℝ) : ℂ) := by
  rw [Real.exp_nat_mul, Complex.ofReal_pow]

theorem s_transformed_form.summable_hassum_zero_poincare (hL : fourier_analytic_identities) {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hG : s_transformed_form G g) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0) :
    Summable (fun zero_constant_coeff_in_span_vars : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => ‖(orbital_integral_weight ψ zero_constant_coeff_in_span_vars.2 zero_constant_coeff_in_span_vars.1 : ℂ) * g zero_constant_coeff_in_span_vars.1 zero_constant_coeff_in_span_vars.2‖) ∧
      HasSum (fun zero_constant_coeff_in_span_vars : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => (orbital_integral_weight ψ zero_constant_coeff_in_span_vars.2 zero_constant_coeff_in_span_vars.1 : ℂ) * g zero_constant_coeff_in_span_vars.1 zero_constant_coeff_in_span_vars.2) 0 := by
  classical
  obtain ⟨exp_nilpotent_intertiner, -, hS⟩ := hG
  have h_pow_bound_5 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / √p) : ℝ) : ℂ) * g m X)
      (G X (ModularGroup.S • upper_half_plane_sqrt_p p)) := by
    intro X
    have h := (exp_nilpotent_intertiner X).2 (ModularGroup.S • upper_half_plane_sqrt_p p)
    simp only [pow_zero, one_mul, qparam_periodic_at_smul, real_exp_pow_nat] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  have ideal_restriction_norm_bound : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / (p * √p)) : ℝ) : ℂ) * g m X)
      (G X (upper_half_plane_sqrt_p p)) := by
    intro X
    have h := (exp_nilpotent_intertiner X).2 (upper_half_plane_sqrt_p p)
    simp only [pow_zero, one_mul, q_param_at_tau, real_exp_pow_nat] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  set s : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun X =>
    (if matrix_trace_product_adjugate X ψ = 0 then G X (ModularGroup.S • upper_half_plane_sqrt_p p) else 0) +
      (if ∃ k : ZMod p, X = k • ψ then G X (upper_half_plane_sqrt_p p) else 0) with h_s_def
  have hf : ∀ X, HasSum (fun m : ℕ => (orbital_integral_weight ψ X m : ℂ) * g m X) (s X) := by
    intro X
    have h := ((h_pow_bound_5 X).mul_left (if matrix_trace_product_adjugate X ψ = 0 then 1 else 0)).add
      ((ideal_restriction_norm_bound X).mul_left (if ∃ k : ZMod p, X = k • ψ then 1 else 0))
    convert h using 1
    · funext m
      simp only [orbital_integral_weight]
      split_ifs <;> push_cast <;> ring
    · simp only [h_s_def]
      split_ifs <;> simp
  have hsum : ∑ X, s X = 0 := by
    have hX : ∀ X, (if matrix_trace_product_adjugate X ψ = 0 then G X (ModularGroup.S • upper_half_plane_sqrt_p p) else 0) =
        ((upper_half_plane_sqrt_p p : ℂ)) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
          ∑ Y, (if matrix_trace_product_adjugate X ψ = 0 then ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) else 0) * G Y (upper_half_plane_sqrt_p p)) := by
      intro X
      rw [hS]
      split_ifs <;> simp
    simp only [h_s_def, Finset.sum_add_distrib, hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, gauss_sum_proportional_matrix hL hψ, mul_assoc, ← Finset.mul_sum, boole_mul,
      tau_squared_eq_neg_inv_p]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · exact (hasSum_fintype_prod_swap fun X => (summable_norm_iff.mpr (hf X).summable).hasSum).summable
  · have h := hasSum_fintype_prod_swap hf
    rw [hsum] at h
    exact h

end valuation_height_bounds_4
