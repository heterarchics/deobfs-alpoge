module
public import Proofs.bounded_linear_iteration
public import Proofs.trivial_size_measure
public import Proofs.good_reduction_bounds
import all Proofs.good_reduction_bounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type} {ψ φ : Type}

private theorem extended_structure_with_pivot.size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_4 (hG : good_function_structure_probabilistic_independence_bounds G) {R : Type} [Field R] {ν : subadditive_monotone_functional R} {c : extended_structure_with_pivot s ψ φ}
    (hs : s.model_bounded b) (hc : c.model_bounded b) {q : R} (hq : ν.size q ≤ b) (h_inv_ge_one : ν.size q⁻¹ ≤ b) (f : φ)
    (j : extended_fiber_index s.σ.g) : ν.size (c.loc_scale q q⁻¹ f j) ≤ G^[5] b := by
  rcases j with j | (_ | _)
  · have z_sub_x_ne_zero : 8 * (8 * s.σ.g - 8) ≤ G^[4] b :=
      hG.entropy_subadditive (hG.iterate_bound_1000 (i := 1) (by norm_num)) (eight_g_minus_eight_bound hG (i := 0) hs.model.genus_2)
    have he : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.epsilon_upper_bound_one_over_hundred f)).trans (by rw [mul_one]; exact z_sub_x_ne_zero)
    have hA : c.A * c.ε f ≤ G^[4] b :=
      (Nat.mul_le_mul_left _ (c.epsilon_upper_bound_one_over_hundred f)).trans (by rw [mul_one]; exact hG.weight_dominate 4 hc.graded_unit_scaling_alg_hom)
    simp only [extended_structure_with_pivot.loc_scale]
    exact ν.size_ite_le_iterated_bound hG (ν.two_pow_q_le_C hG (hG.weight_dominate 4 hq) he) (ν.two_pow_q_le_C hG (hG.weight_dominate 4 h_inv_ge_one) hA)
  · exact ν.size_zero_le_iterated_bound hG
  · exact ν.lam_ge_1 hG

private theorem hilbert_iancu_auxiliary_data.element_size_bound_iterated (hG : good_function_structure_probabilistic_independence_bounds G) {R : Type} [CommRing R] {ν : subadditive_monotone_functional R} {κ : Type}
    {N i : ℕ} {t : hilbert_iancu_auxiliary_data κ N R} (ht : t.model_bounded ν (G^[i] b)) {z : R} (hz : z ∈ t.bad_prime_set) :
    ν.size z ≤ G^[i + 2] b := by
  rcases hz with hz | hz
  · obtain ⟨c, ⟨k, l⟩, rfl⟩ := Set.mem_iUnion.1 hz
    exact ν.coeff_bound_via_house hG (ν.product_ball.coeff_bound_via_house hG (ht.eqn c) l) k
  · obtain ⟨γ, k, rfl⟩ := Set.mem_iUnion.1 hz
    exact hG.up (ν.coeff_bound_via_house hG (ht.trace γ) k) (by omega)

theorem global_covering_structure.extended_spectrum_data.size_le_iff {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
    {e : Fin (basis_count_formula s.σ.g d) → X.K} {C : global_covering_structure la X e} {c : extended_structure_with_pivot s ψ φ} {lam : fiber_index_type s.σ.g → ℝ}
    {B J : ℝ} (F : C.extended_spectrum_data c lam B) (hB : 0 ≤ B) (left_kernel_of_one_minus_eps : B ≤ J) :
    (make_size_from_height_scaled X.F J).size (F.U : X.F) ≤ 1 ∧ (make_size_from_height_scaled X.F J).size (F.q : X.F) ≤ 1 := by
  have h_bound_cj : B ≤ ((1 : ℕ) : ℝ) * max 1 J := by rw [Nat.cast_one, one_mul]; exact left_kernel_of_one_minus_eps.trans (le_max_right _ _)
  exact ⟨size_nat_le_of_log_bound ((F.log_numerator_bound_linear_recurrence_and_polynomial_bounds hB).trans h_bound_cj), size_nat_le_of_log_bound (F.log_denominator_bound.trans h_bound_cj)⟩

theorem global_covering_structure.canonical_table_structure.size_le_iff (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (hd : d ≤ b) {V : reduced_family_structure hT s d Ω}
    (hV : V.model_bounded b) {c : extended_structure_with_pivot s ψ φ} (hc : c.model_bounded b) {o : Ω} {U q : ℕ} {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ (V.X o).F}
    (ht : (V.C o).canonical_table_structure c (V.f o) U q t) (hU : (make_size_from_height_scaled (V.X o).F (V.J o)).size (U : (V.X o).F) ≤ b)
    (hq : (make_size_from_height_scaled (V.X o).F (V.J o)).size (q : (V.X o).F) ≤ b) :
    t.classes.model_bounded (trivial_size_measure _) (iterated_99_composition^[7] G b) ∧
      (∀ f, ∀ z ∈ t.curry_at_pair c (.inr f), (make_size_from_height_scaled (V.X o).F (V.J o)).size z ≤ iterated_99_composition^[7] G b) ∧
      ∀ f, (make_size_from_height_scaled (V.X o).F (V.J o)).size (t.summand_weight c f) ≤ iterated_99_composition^[7] G b := by
  set ν := make_size_from_height_scaled (V.X o).F (V.J o) with hν
  have hH : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[6] G) := hG.iterate_pair_distinct 6
  have h_inv_ge_one : ν.size (q : (V.X o).F)⁻¹ ≤ b := by rw [hν, size_inv_eq_size]; exact hq
  have w_lower_bound : b ≤ (iterated_99_composition^[6] G)^[5] b := hH.weight_dominate 5 le_rfl
  have h_log_height_4 : ∀ f η, (t.classes.table f η).model_bounded ν ((iterated_99_composition^[6] G)^[6] b) := fun f η =>
    (reduced_family_structure.model_bounded.pivot_count_bound hG (hs.mono w_lower_bound) (hd.trans w_lower_bound) (hV.mono w_lower_bound) o η
      (fun j => extended_structure_with_pivot.size_bound_iterated_growth_linear_recurrence_and_polynomial_bounds_4 hH hs hc hq h_inv_ge_one f j) (ht.canonical f η)).mono
      (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 le_rfl le_rfl)
  have h_j_bound_5 : ∀ f, ν.size (t.small c f) ≤ (iterated_99_composition^[6] G)^[0] b := fun f => by
    rw [full_data_linear_recurrence_and_polynomial_bounds.small]
    split_ifs
    · rw [ht.U_eq]; exact hU
    · rw [ht.base_inverse, hν, size_inv_eq_size]; exact hU
  have h_size_bound_4 : ∀ f, ν.size (t.complement_value c f) ≤ (iterated_99_composition^[6] G)^[0] b := fun f => by
    rw [full_data_linear_recurrence_and_polynomial_bounds.complement_value]
    split_ifs
    · rw [ht.base_inverse, hν, size_inv_eq_size]; exact hU
    · rw [ht.U_eq]; exact hU
  have h_inv_comp : ∀ f, ν.size (t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ≤ (iterated_99_composition^[6] G)^[2] b := fun f => by
    rw [ht.inv_computable]
    exact ν.two_pow_q_le_C hH (hH.weight_dominate 1 h_inv_ge_one) ((c.epsilon_upper_bound_one_over_hundred f).trans (hH.lam_ge_1 (i := 0)))
  have ha : ∀ k, ν.size ((V.C o).a k) ≤ (iterated_99_composition^[6] G)^[0] b := fun k => hV.model_bounded_2.value o k
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ f j k, ν.size (t.part f j k) ≤ (iterated_99_composition^[6] G)^[3] b := fun f j k => by
    rw [ht.fiber_count_function_evaluation, scaled_power_quotient]
    refine (size_div_le_add _ _).trans (hH.c_plus_8_le_C ?_ ?_)
    · exact ν.entropy_subadditive hH (ν.height_bound_sub hH (ha k) (ha j)) (ν.two_pow_q_le_C hH (h_j_bound_5 f) (hc.raise f j k))
    · exact hH.up (ν.two_pow_q_le_C hH (h_j_bound_5 f) (hc.lower f j k)) (by omega)
  refine ⟨⟨fun f j => trivial_size_le_n _, fun f η => (h_log_height_4 f η).frame_degree.mono (hG.bounded_composite_iterate_bound (by norm_num) le_rfl)⟩,
    fun f z hz => hG.bounded_composite_iterate_bound (n := 8) (by norm_num) ?_, fun f => hG.bounded_composite_iterate_bound (n := 8) (by norm_num) ?_⟩
  · rcases hz with rfl | ((((rfl | hz) | ⟨r, hr, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩)
    · exact hH.up (h_j_bound_5 f) (by omega)
    · exact hH.up (h_inv_comp f) (by omega)
    · obtain ⟨η, hz⟩ := Set.mem_iUnion.1 hz
      obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
      exact hilbert_iancu_auxiliary_data.element_size_bound_iterated hH (h_log_height_4 f η) hz
    · have hinv := eq_inv_of_mul_eq_one_right (ht.proj_to_spec_satisfies_scheme_covering.cone_membership_from_bound.branch.inverse _ _ (c.ne_of_mem f r hr))
      have frame_derivative_formula : ∀ k, ν.size (t.base.gen_element_of_index_schanuel_main_existence k) ≤ (iterated_99_composition^[6] G)^[0] b := fun k => by
        rw [ht.proj_to_spec_satisfies_scheme_covering.value]; exact ha k
      rw [coefficient_data.ratio_def, hinv]
      refine hH.up (ν.entropy_subadditive hH (ν.height_bound_sub hH (frame_derivative_formula _) (frame_derivative_formula _)) ?_) (by omega)
      rw [hν, size_inv_eq_size]
      exact ν.height_bound_sub hH (frame_derivative_formula _) (frame_derivative_formula _)
    · exact hH.up (valuation_bound_estimate_discriminant_solution_decomposition f j k) (by omega)
    · show ν.size (t.coeff_map_4 f j k) ≤ _
      rw [ht.table_eq_small_div_part]
      exact hH.up ((size_div_le_add _ _).trans (hH.c_plus_8_le_C (hH.up (h_j_bound_5 f) (by omega)) (valuation_bound_estimate_discriminant_solution_decomposition f j k)))
        (by omega)
  · rcases f with p | f
    · show ν.size t.base.h_coefficient_2 ≤ _
      rw [ht.base_inverse, hν, size_inv_eq_size]
      exact hH.weight_dominate 8 hU
    · exact hH.up (ν.entropy_subadditive hH (hH.up (h_size_bound_4 f) (by omega)) (h_inv_comp f)) (by omega)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
