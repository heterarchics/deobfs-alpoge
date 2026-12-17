import Proofs.intertwining_properties
import Proofs.ackermann_function_growth
import Proofs.ackermann_growth_bounds
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
open almost_complex_lattice_automorphic Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.descent_approximation_framework.cone_pullback_descent Function
open W (irreducibility_and_nonzero theta_functoriality derivation_as_end integrality_conditions_main)
open matrix_determinant_diophantine_approximation (map_int_to_rat poly_degree_bound_structure filtration_pair domain_regular_axiom)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V group_action_preserves_subset)
open gl_scaling_invariance (base_three_property_automorphism_valuation_transfer ring_hom_agreement_on_vanishing_elements nat_poly_bound_growth_bound_predicates filter_mul_step A_factorial_bound)
variable {F : ℕ → ℕ} {R B a k : ℕ} {D D' : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : vec_2 D.n ℝ}

theorem coprime_denominator_is_trivial {σ τ : Type} {α : Matrix σ τ ℚ} (h : neighborhood_structure R α) (i j) : (R.factorial : ℚ) * α i j ∈ (⊥ : Subring ℚ) := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos
    ((K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality R (α i j) (K.dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
  exact Subring.mem_bot.2 ⟨k * (α i j).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
theorem p_adic_bound_sum {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : growth_param_conditions R) (c : Fintype.card ι ≤ R) (h : ∀ i, vanishing_ideal_cone_geometry R (f i)) :
    vanishing_ideal_cone_geometry (A 1 R) (∑ i, f i) := elem_pred_monotone (tower_exp_and_integral_bounds.bounded_finsum c fun i _ => h i) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k b)
theorem p_adic_bound_product {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : growth_param_conditions R) (c : Fintype.card ι ≤ R) (h : ∀ i, vanishing_ideal_cone_geometry R (f i)) :
    vanishing_ideal_cone_geometry (A 1 R) (∏ i, f i) := elem_pred_monotone (tower_exp_and_integral_bounds.bounded_finprod c fun i _ => h i) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k b)
theorem root_bound_transfer (b : growth_param_conditions R) (n : D.n ≤ R) (h : neighborhood_structure R α) (s : coordinate_integrality ℝ R y) : coordinate_integrality ℝ (A 2 R) (map_to_real_x α *ᵥ y) := fun j =>
  p_adic_bound_sum (R := A 1 R) (gl_scaling_invariance.tower_one_lower_bound b) (base_three_property_automorphism_valuation_transfer ((Fintype.card_fin _).trans_le n)) fun i => elem_pred_monotone (tower_exp_and_integral_bounds.set_closed_under_mul_representation_galois_scaled_hom
    (K.dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℝ) (h j.1 i)) (s (i, ())) (le_trans (by norm_num) b)) (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k b)
theorem tower_bound_triple_composition (g : fast_growing_structure F) {j : ℕ} (h : a ≤ A j (F (F (F B)))) (l : j ≤ 9 := by omega) : a ≤ iterate_99 F B :=
  (h.trans (ackermann_level_ordering l _)).trans ((g.le _).trans (iterate_monotone_in_steps g (j := 4) (k := 99) (by omega) B))
theorem toF (g : fast_growing_structure F) {j : ℕ} (h : a ≤ A j B) (l : j ≤ 9 := by omega) : a ≤ F B := (h.trans (ackermann_level_ordering l _)).trans (g.le _)
theorem nonvanishing_under_condition_structured_decomposition_partition (embed_to_r_vector : matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_matrix_properties) {κ : Type} [Fintype κ] {u : vec_2 D.n ℝ → κ → ℂ} (h : data_structure_height_bounds_and_theta_series_approximation D k u) (hy : y ∈ D.X) : u y ≠ 0 := fun z => by
  obtain ⟨g, O, o, -, t⟩ := embed_to_r_vector D 3 three_pos dvd_rfl y hy
  obtain ⟨E, e1, e2, -⟩ := t 1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).one_mem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin hy o)).eventually_ne one_ne_zero))
  obtain ⟨p, q⟩ := hN (k * (N + 1)) (N.le_succ.trans (Nat.le_mul_of_pos_left _ h.1))
  obtain ⟨C, c⟩ := h.2 _ _ p.1
  exact left_ne_zero_of_mul q (by simpa [z] using c y hy)

end fast_growing_bounds_algebraic.irreducible_triple_structure.structured_decomposition_partition
