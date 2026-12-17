import Proofs.modular_form_lattice_map
import Proofs.rationality_periodicity_forms

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

namespace integrality_condition_matrix_quadratic_forms_2

theorem mono {R' : Subring ℂ} (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (le : R ≤ R') : integrality_condition_matrix_quadratic_forms_2 r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem rat_sym_ex (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (hx : IsRat x) (hz : IsRat z) (t : ℤ) : ex (t * sym x z) ∈ R := by
  obtain ⟨q, e⟩ := symmetric_form_is_rational hx hz
  simpa [e] using b.2.1 (t * q)

theorem kappa_in_R (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (hx : IsRat x) : κ * relation_data_fast_growing_bounds_algebraic W x ∈ R := by
  obtain ⟨a, rfl⟩ := torsion_element_lifts_theta_galois_modular_2 hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - vanishing_ideal_cone_geometry.project_to_tail c)).2.1 c

theorem exists_unit_inverse (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (hx : IsRat x) : ∃ l, ∃ u ∈ R, u * (κ * relation_data_fast_growing_bounds_algebraic W (x + main_result_degree_four r l)) = 1 := by
  obtain ⟨a, rfl⟩ := torsion_element_lifts_theta_galois_modular_2 hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨up c, _, h₁, ?_⟩
  rw [main_result_degree_four, ← eq_scaled_up, ← eval_inclusion, ← eval_additive_on_positive_definite_manifold]
  exact div_mul_cancel₀ _ h₀

theorem in_R (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (k₀ : k ≠ 0) (hx : IsRat x) (l) :
    scaled_lattice_function_definition W κ k x l ∈ R := by
  have u : IsRat (main_result_degree_four k l) := inverse_scalar_preserves_rational (is_rat_theta_exponential_symmetry_2 l) k₀
  rw [scaled_lattice_function_definition, sqrt_eight_lambda_eta, mul_left_comm]
  exact R.mul_mem (by simpa using b.rat_sym_ex u hx 1) (b.kappa_in_R (is_rat_add hx u))

theorem shift_factorization (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (hW : symmetric_positive_definite_imaginary W) (k₀ : k ≠ 0) (l) : ∃ u ∈ R, ∃ c : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) k,
    ∀ z, scaled_lattice_function_definition W κ k z l = u * scaled_lattice_function_definition W κ k z (up c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := subgroup_map (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) k) = 0 by ext <;> simp [up], zero_add, zero_add] at hm
  have e₁ : main_result_degree_four k l = scaled_y0 c + lattice_span m := by
    rw [main_result_degree_four, hm, isogeny_addition_formula, embed_int_smul, smul_add, eq_scaled_up, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := gaussian_shift_composition 1 (scaled_y0 c) (lattice_span m) (relation_data_fast_growing_bounds_algebraic W)
  rw [hW.gaussian_shift_on_base, smul_compat_theta_exponential_symmetry, ← exp_int_one, ← inv_smul_eq_iff₀ (exp_complex_nonzero _)] at e₂
  refine ⟨_, R.mul_mem (b.rat_sym_ex (is_rat_theta_exponential_symmetry_2 m) (is_rat_theta_exponential_symmetry_3 c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [scaled_lattice_function_definition, scaled_lattice_function_definition, e₁, ← e₂, main_result_degree_four, ← eq_scaled_up]
  simp only [Pi.smul_apply, smul_eq_mul, ex, ← Complex.exp_neg]
  push_cast
  ring_nf

end integrality_condition_matrix_quadratic_forms_2

end matrix_quadratic_forms_2
