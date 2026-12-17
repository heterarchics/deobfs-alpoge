import Proofs.transcendence_bounded_freeness_3
import Proofs.bounded_field_degree_2
import Proofs.iterative_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix hiding inv_zpow
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter
open MvPolynomial hiding funext
open frobenius_lift_framework (rule_entry Eqv map_int_to_rat complex_structure_matrix trace_JAJA integrated)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d M k κ j : ℕ} {α β : sq_matrix D.n ℚ} {f : vec_2 D.n ℝ → ℂ} {x : vec_2 D.n ℝ}
theorem opaque_implication_from_special_linear_action (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) : main_theorem_statement_field_extension_approximation_3 := fun fiber_norm_scaling cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := multiplier_structure D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (e_is_idempotent k β (C.θ 3 · i) y) ≤ p ^ a * trace_JAJA C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (scaled_hom_implies_lattice_hom b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((fiber_norm_scaling D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (e_is_idempotent k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact bound_monotone_in_modulus (s k _ (coordinate_projection_preserves_bound w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (sup_valuation_norm_pos v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (trace_JAJA C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, multiplier_structure D D (p ^ j) α → ∀ y ∈ D.X, trace_JAJA C v (transpose_2 α y) ≤ p ^ a * trace_JAJA C v y * v.ν (D.twisted_determinant (le_pow_base_bound α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : multiplier_structure D D (p ^ j) β := by
      have := mul_integral_extension_automorphism_3 (unit_for (inv_mem g)) b
      rwa [e, ← mul_assoc, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (L.gl_int_to_matrix_R_inv γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := sup_valuation_norm_pos (C := C) v (x := transpose_2 α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← twist_valuation_invariance cn (coordinate_projection_preserves_bound w i) g b' z, ← e, e_is_idempotent, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (nonvanishing_and_multiplicativity cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, coordinate_projection_preserves_bound w, fun α b y z y' z' => ?_⟩
  have double_submodule_via_product := u _ (inv_integral_extension_automorphism b) (transpose_2 α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((nonvanishing_and_multiplicativity cn b z').2 α⁻¹)
  simp only [left_inv_2 b, one_integral_extension_automorphism, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← hom_composition_action, left_inv_2 b, hom_identity_action] at double_submodule_via_product
  have n1 := (sup_valuation_norm_pos (C := C) v z).1
  have shift_two := (sup_valuation_norm_pos (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left double_submodule_via_product (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (trace_JAJA C v (transpose_2 α y') * (v.ν (D.twisted_determinant (le_pow_base_bound α) y) ^ k * trace_JAJA C v y))) * c⟩
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
