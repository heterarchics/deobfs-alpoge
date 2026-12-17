import Proofs.theta_function_lattice_2
import Proofs.lattice_congruence_analytic
import Proofs.theta_two_modular
import Proofs.empty_module

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

variable {g : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem theta_structure_matrix_quadratic_forms.shift (h : theta_structure_matrix_quadratic_forms f Λ) (v : Fin g → ℂ) : theta_structure_matrix_quadratic_forms (fun z => f (z + v)) Λ := by
  obtain ⟨K, hK, cover⟩ := h.compact
  refine ⟨h.differentiable.comp (differentiable_id.add_const v), fun _ => h.ne_zero _, fun z t c e => ?_,
    fun z w => by rw [h.fibre, add_sub_add_right_eq_sub], K, hK, cover⟩
  rw [fderiv_comp_add_right] at e
  exact h.fderiv_condition _ _ _ e

private theorem doubled_theta_identity (h : symmetric_positive_definite_imaginary Ω) (w : Fin g → ℂ) : ∃ d : ℂ, d ≠ 0 ∧ ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2,
    theta_function_gaussian_theta_transformations_3 2 Ω ((2 : ℂ) • w) b = d * bilinear_form_evaluation_matrix_quadratic_forms b * discrete_gaussian_lattice 2 Ω w b := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨a, rfl⟩ := P.surjective w
  obtain ⟨c, c₀, hc⟩ := theta_two_scaling_proportionality h a
  obtain ⟨d, d₀, hd⟩ := theta_function_proportional_to_lattice_sum (M := 2) h ((2 : ℝ) • a)
  refine ⟨d * c, mul_ne_zero d₀ c₀, fun b => ?_⟩
  have e := hd b
  rw [omega_form_smul, Complex.ofReal_ofNat, hc, Pi.smul_apply, smul_eq_mul] at e
  rw [hP, theta_function_gaussian_theta_transformations_3, e]
  ring

private theorem doubled_theta_equivalence (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω') (w w' : Fin g → ℂ) :
    theta_proportional_gaussian_theta_transformations_3 2 Ω Ω' ((2 : ℂ) • w) ((2 : ℂ) • w') ↔ ∃ a : ℂ, discrete_gaussian_lattice 2 Ω w = a • discrete_gaussian_lattice 2 Ω' w' := by
  obtain ⟨d, d₀, hd⟩ := doubled_theta_identity h w
  obtain ⟨d', d₁, hd'⟩ := doubled_theta_identity h' w'
  constructor
  · rintro ⟨κ, infinite_place_coefficient_data, e⟩
    refine ⟨d' / (κ * d), funext fun b => ?_⟩
    have e₁ := congrFun e b
    have n : bilinear_form_evaluation_matrix_quadratic_forms b ≠ 0 := complex_exp_ne_zero_complex_exponential_fundamentals _
    rw [Pi.smul_apply, hd, hd', smul_eq_mul] at e₁
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero infinite_place_coefficient_data d₀)]
    exact mul_left_cancel₀ n (by linear_combination -e₁)
  · rintro ⟨a, e⟩
    have a₀ : a ≠ 0 := fun o => (theta_two_modular_property h).ne_zero w (by rw [e, o, zero_smul])
    refine ⟨d' / (d * a), div_ne_zero d₁ (mul_ne_zero d₀ a₀), funext fun b => ?_⟩
    rw [Pi.smul_apply, hd, hd', e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

theorem theta_equivalence_is_affine : theta_equiv_is_affine := by
  intro g Ω Ω' h h' k
  have pair_of_fin2 (z : Fin g → ℂ) : (2 : ℂ) • (2 : ℂ)⁻¹ • z = z := smul_inv_smul₀ two_ne_zero z
  have k₁ (w) : ∃ w', ∃ a : ℂ, discrete_gaussian_lattice 2 Ω w = a • discrete_gaussian_lattice 2 Ω' w' := by
    obtain ⟨z', e⟩ := k ((2 : ℂ) • w)
    exact ⟨_, (doubled_theta_equivalence h h' w _).1 (pair_of_fin2 z' ▸ e)⟩
  obtain ⟨v, ratio_le_sum_cross⟩ := k₁ 0
  obtain ⟨T, -, hT⟩ := (theta_two_modular_property h).lattice_linear_equiv ((theta_two_modular_property h').shift v)
    (fun w => by
      obtain ⟨w', e⟩ := k₁ w
      exact ⟨w' - v, by rwa [sub_add_cancel]⟩) (by rwa [zero_add])
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • v, fun z => ?_⟩
  have e := (doubled_theta_equivalence h h' _ _).2 (hT ((2 : ℂ)⁻¹ • z))
  rwa [smul_add, map_smul, pair_of_fin2, pair_of_fin2, ← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix'_mulVec] at e

end matrix_quadratic_forms_2
