import Proofs.integral_basis_eigenvector
import Proofs.growth_bound_predicates_2
import Proofs.inductive_quadratic_bounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data)
open N.A (quasi_parallelogram_law quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist)
open scoped N.special_point_condition
theorem eigenvalue_vector_existence (w : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (z : bounded_integer_orthogonality_property) : generic_parametric_bound_scheme (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 11)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X => ∀ (B : ℕ) (α : Fin 2 → sq_matrix D.n ℚ) x, 0 < B → (∀ i, D.matroid_isomorphism D (α i) ∧ denominators_bounded_by B (α i) ∧
    integrality_conditions_main (α i) x = x) → section_data D B x → ∃ v a : Fin D.n → vec_2 D.n ℤ, (∀ j, (∀ i, over_morphism_component_properties (α i) *ᵥ int_to_real_matrix_map (v j) = int_to_real_matrix_map (v j) ∧
      over_morphism_component_properties (α i) *ᵥ int_to_real_matrix_map (a j) = int_to_real_matrix_map (a j)) ∧ evaluation_norm_bound D x (int_to_real_matrix_map (a j)) ≤ (X + B + 2) ^ c) ∧ ∀ u, (∀ i, over_morphism_component_properties (α i) *ᵥ u = u) →
        (∀ j, ad D.L ℝ u *ᵥ int_to_real_matrix_map (a j) = 0) ∧ ((∀ j, ad D.L ℝ (int_to_real_matrix_map (v j)) *ᵥ u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => int_to_real_matrix_map (a j))) := fun n => by
  obtain ⟨c, w⟩ := polynomial_bound_existence_main_reduction_assembly w n
  obtain ⟨c1, integer_matrix_one⟩ := inductive_step_power_bound z n 4
  obtain ⟨c2, total_scale⟩ := inductive_step_power_bound z n (4 + c1)
  refine ⟨c * c2, fun D X l s d B α x e_base_sequence h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have bound_iterated : (1 : ℝ) ≤ B := Nat.one_le_cast.2 e_base_sequence
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  rw [pow_mul]
  generalize (X + B + 2 : ℝ) ^ c = T at S tb ⊢
  have t := S.2.1
  have C := matrix_entry_bound_conjTranspose S.1
  choose q q0 q_bracket_bound bounded_of_succ using fun i => (h i).2.1
  let A : Fin 2 → vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ := fun i => (q i : ℝ) • ((over_morphism_component_properties (α i)).mulVecLin - LinearMap.id)
  have fx : ∀ i u, A i u = 0 ↔ over_morphism_component_properties (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (over_morphism_component_properties (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  have sz : ∀ i j, A i (fin2_to_int_embedding P j) ∈ int_lattice_subgroup D.n ∧ quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D x) (A i (fin2_to_int_embedding P j)) (A i (fin2_to_int_embedding P j)) ≤ T ^ (4 + 1) := fun i j => by
    show (q i : ℝ) • (over_morphism_component_properties (α i) *ᵥ fin2_to_int_embedding P j - fin2_to_int_embedding P j) ∈ _ ∧ quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D x) ((q i : ℝ) • (over_morphism_component_properties (α i) *ᵥ fin2_to_int_embedding P j - fin2_to_int_embedding P j)) ((q i : ℝ) • _) ≤ _
    have := quadratic_form_invariance_under_group (rational_point_implies_lattice_condition (h i).1).1 x (fin2_to_int_embedding P j) (fin2_to_int_embedding P j)
    have a := sum_le_pow_succ t (S.one_2 j) (S.one_2 j)
    rw [show over_morphism_component_properties (α i) *ᵥ x = x from (h i).2.2] at this
    exact ⟨smul_sub (q i : ℝ) _ (fin2_to_int_embedding P j) ▸ sub_mem (scaled_rational_matrix_maps_lattice_into_lattice (bounded_of_succ i) (basis_vector_in_lattice j)) (int_scalar_maps_lattice_into_lattice ⟨q i, rfl⟩ (basis_vector_in_lattice j)), (quadratic_form_scalar_homogeneity_filtration_weight_decomposition _ _).trans_le
      ((product_le_pow_sum t (square_power_bound t (q i).cast_nonneg ((Nat.cast_le.2 (q_bracket_bound i)).trans tb)) ((C.f_subadditivity_property _ _).trans
        (by linarith [sum_le_pow_succ t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.twisted_form_nonneg _)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))⟩
  obtain ⟨v, v1, v2, -⟩ := integer_matrix_one D x P T _ A l S sz
  obtain ⟨a, a1, a2, -⟩ := total_scale D x P T _ (Sum.elim A fun j => N.A.ad (v j)) l S (Sum.forall.2
    ⟨fun i j => ⟨(sz i j).1, (sz i j).2.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))⟩, fun j i => ⟨lattice_closed_under_bracket (v1 j).1 (basis_vector_in_lattice i),
      (C.has_transition _ _).trans ((product_le_pow_sum t (v1 j).2.1 (S.one_2 i) (C.twisted_form_nonneg _)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))⟩⟩)
  choose v' boolean_component_weight using fun j => (v1 j).1
  choose a' ha using fun j => (a1 j).1
  obtain rfl : (fun j => int_to_real_matrix_map (v' j)) = v := funext boolean_component_weight
  obtain rfl : (fun j => int_to_real_matrix_map (a' j)) = a := funext ha
  refine ⟨v', a', fun j => ⟨fun i => ⟨(fx _ _).1 ((v1 j).2.2 i), (fx _ _).1 ((a1 j).2.2 (.inl i))⟩, (quadratic_form_equals_bilinear _ _).trans_le (a1 j).2.1⟩,
    fun u f => ⟨fun j => ?_, fun p => a2 u (Sum.forall.2 ⟨fun i => (fx i u).2 (f i), p⟩)⟩⟩
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
  refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (int_to_real_matrix_map (a' j))).mulVecLin)).2 ?_ (v2 u fun i => (fx i u).2 (f i))
  rintro _ ⟨i, rfl⟩
  exact (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 ((a1 j).2.2 (.inr i)))
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
