module
public import Proofs.bounded_dependence_predicates
public import Proofs.regulator_embedding_matrix
public import Proofs.fast_growing_iterate_bounds
public import Proofs.height_integrality_etale
import Proofs.homogeneous_aeval_scaling_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding bounded_dependence_predicates

variable {r : ℕ} {B : Finset (Fin (r + 1))}

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

abbrev approximation_data_structure_extension_existence_and_growth_bounds.mk_indep_data (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀) : alg_indep_data_algebraic_independence_bounding :=
  ⟨group_action_orbit_separation.Z.K, group_action_orbit_separation.T, fun t => group_action_orbit_separation.w t, group_action_orbit_separation.indep⟩

variable (group_action_orbit_separation : approximation_data_structure_extension_existence_and_growth_bounds G θ ρ μ qs e z o B m₀)

include group_action_orbit_separation in
theorem approximation_data_structure_extension_existence_and_growth_bounds.index_o_is_nonzero : z o ≠ 0 := by
  intro h0
  have h1 : group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image o) = 1 := by rw [group_action_orbit_separation.w_eq_zeta, group_action_orbit_separation.special_coordinate_equals_one]
  have h := group_action_orbit_separation.spec (X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image o) - 1) (by simp [h1])
  simp [eval_scaled_polynomial_at_ratios, quotient_mk_xb_eq_one_and_sigma_vanishes, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image, h0] at h

include group_action_orbit_separation in
theorem approximation_data_structure_extension_existence_and_growth_bounds.normalized_evaluation_nonzero (hs : (main_theorem_41 θ qs).IsHomogeneous e)
    (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (main_theorem_41 θ qs) ≠ 0) :
    aeval (fun l => z l / z o) (main_theorem_41 θ qs) ≠ 0 := by
  have h := hs.aeval_homogeneous_scaling_aeval_scaling (z o)⁻¹ z
  simp only [← div_eq_inv_mul] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero group_action_orbit_separation.index_o_is_nonzero)) log_height_upper_bound_height_bounds_and_monotonicity

theorem approximation_data_structure_extension_existence_and_growth_bounds.weight_nonzero_on_B (hs : (main_theorem_41 θ qs).IsHomogeneous e)
    (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (main_theorem_41 θ qs) ≠ 0) (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) :
    group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) ≠ 0 := by
  intro h0
  have h := group_action_orbit_separation.spec (X (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b)) (by simp [h0])
  simp only [aeval_X, eval_scaled_polynomial_at_ratios, quotient_mk_xb_eq_one_and_sigma_vanishes, variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent, div_eq_zero_iff,
    pow_eq_zero_iff', ne_eq] at h
  rcases h with h | ⟨h, -⟩
  · exact group_action_orbit_separation.normalized_evaluation_nonzero hs log_height_upper_bound_height_bounds_and_monotonicity h
  · exact h.elim ((hB b).mp b.2) group_action_orbit_separation.index_o_is_nonzero

theorem approximation_data_structure_extension_existence_and_growth_bounds.height_bound_for_evaluated_polynomial (h_closed_bound : size_bound_class.entropy_admissibility G) {g : ℕ}
    {q : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : bounded_height_number_field_structure g q) (hg : g ≤ G group_action_orbit_separation.m) :
    bounded_dependence_with_constant (G^[2] group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y (aeval group_action_orbit_separation.Z.ξ (main_theorem_41 θ q)) := by
  have boolean_component_weight : ∀ o' : Option (Fin (r + 1)),
      bounded_dependence_with_constant (G group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y (o'.elim (group_action_orbit_separation.w variable_index_type_extension_existence_and_growth_bounds.root_element) group_action_orbit_separation.Z.ξ) := by
    rintro (_ | l)
    · exact group_action_orbit_separation.size _
    · rw [Option.elim_some, ← group_action_orbit_separation.w_eq_zeta]
      exact group_action_orbit_separation.size _
  refine (h_closed_bound.bounded_degree_polynomial_representation_height_integrality_etale_results group_action_orbit_separation.mk_indep_data _ _).1 _ _ boolean_component_weight
    ⟨q, 1, bounded_height_number_field_structure.mono hg hq, one_is_approximable_at_every_degree _, by simp, ?_⟩
  rw [map_one, one_mul, aeval_option_map, group_action_orbit_separation.sq_norm_eq]

theorem approximation_data_structure_extension_existence_and_growth_bounds.height_bound_for_derivatives (hG : good_function_structure_probabilistic_independence_bounds G) (hr : r + 1 ≤ group_action_orbit_separation.m) (i : Fin group_action_orbit_separation.Z.n) :
    group_action_orbit_separation.mk_indep_data.good_tuple_structure_truncated_gauge_approximation (G group_action_orbit_separation.m) fun t => group_action_orbit_separation.Z.D i (group_action_orbit_separation.mk_indep_data.y t) := by
  have hm : r + 1 ≤ G group_action_orbit_separation.m := hr.trans (hG.lower_tail_sup _).le
  have hT : Fintype.card group_action_orbit_separation.T ≤ G group_action_orbit_separation.m := (Nat.le_succ_of_le group_action_orbit_separation.card_fintype_le_r).trans hm
  refine ⟨hT, hT, fun t =>
    bounded_dependence_with_constant.mono ((Nat.le_add_left 2 group_action_orbit_separation.m).trans (hG.grows_at_least_b_plus_two _))
      (zero_one_in_set _ ?_)⟩
  have h := group_action_orbit_separation.dual i (group_action_orbit_separation.free.symm t)
  rw [Equiv.apply_symm_apply] at h
  change group_action_orbit_separation.Z.D i (group_action_orbit_separation.w t) = 0 ∨ group_action_orbit_separation.Z.D i (group_action_orbit_separation.w t) = 1
  rw [h]
  split_ifs <;> simp

theorem approximation_data_structure_extension_existence_and_growth_bounds.height_bound_for_composed_derivatives (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : size_bound_class.entropy_admissibility G) (hr : r + 1 ≤ group_action_orbit_separation.m)
    (i : Fin group_action_orbit_separation.Z.n) (j : variable_index_type_extension_existence_and_growth_bounds r B) :
    bounded_dependence_with_constant (G^[2] group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y (group_action_orbit_separation.Z.D i (group_action_orbit_separation.w j)) :=
  h_closed_bound.expand_by_count group_action_orbit_separation.mk_indep_data _ (group_action_orbit_separation.Z.D i) _ (group_action_orbit_separation.height_bound_for_derivatives hG hr i) (group_action_orbit_separation.size j)

theorem approximation_data_structure_extension_existence_and_growth_bounds.height_bound_for_coefficient_construction (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : size_bound_class.entropy_admissibility G) (hr : r + 1 ≤ group_action_orbit_separation.m)
    {ω : gluing_data ρ} {g : ℕ} (hg : g ≤ G group_action_orbit_separation.m)
    (hc : ∀ a b l, ∃ q, bounded_height_number_field_structure g q ∧ main_theorem_41 θ q = ω.c a b l) (a : Fin ω.g)
    (i : Fin group_action_orbit_separation.Z.n) : bounded_dependence_with_constant (G^[3] group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y (number_field_embedding_matrix group_action_orbit_separation.Z ω a i) := by
  let u : Fin (r + 1) ⊕ Fin (r + 1) → group_action_orbit_separation.Z.K :=
    Sum.elim (fun l => aeval group_action_orbit_separation.Z.ξ (ω.c a group_action_orbit_separation.Z.o l)) fun l => group_action_orbit_separation.Z.D i (group_action_orbit_separation.Z.ξ l)
  have hu : ∀ j, bounded_dependence_with_constant (G^[2] group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y (u j) := by
    rintro (l | l)
    · obtain ⟨q, hq, hq'⟩ := hc a group_action_orbit_separation.Z.o l
      simpa [u, ← hq'] using group_action_orbit_separation.height_bound_for_evaluated_polynomial h_closed_bound hq hg
    · simpa [u, ← group_action_orbit_separation.w_eq_zeta] using group_action_orbit_separation.height_bound_for_composed_derivatives hG h_closed_bound hr i (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l)
  have hb : r + 1 + 2 ≤ G^[2] group_action_orbit_separation.m :=
    (Nat.add_le_add_right hr 2).trans
      ((hG.grows_at_least_b_plus_two _).trans (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl))
  refine (h_closed_bound.bounded_degree_polynomial_representation_height_integrality_etale_results group_action_orbit_separation.mk_indep_data _ _).1 u _ hu ⟨∑ l, X (Sum.inl l) * X (Sum.inr l), 1,
    bounded_height_number_field_structure.mono (by simpa using hb) (mvpoly_sum_product_property Finset.univ _ _), one_is_approximable_at_every_degree _,
    by simp, ?_⟩
  simp [u, number_field_embedding_matrix, number_field_data_structure_derivations_and_power_series_independence.submodule_x]

theorem approximation_data_structure_extension_existence_and_growth_bounds.derivative_evaluation_formula_extension_existence_and_growth_bounds (b : B) (j : Fin group_action_orbit_separation.Z.n) :
    group_action_orbit_separation.Z.scaled_w_function (aeval group_action_orbit_separation.Z.ξ (main_theorem_41 θ qs)) e b j =
      group_action_orbit_separation.Z.D j (group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b)) / group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) := by
  have h : aeval group_action_orbit_separation.Z.ξ (main_theorem_41 θ qs) / group_action_orbit_separation.Z.ξ b ^ e = group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) := by
    rw [← group_action_orbit_separation.power_evaluation_identity b, mul_div_cancel_right₀ _ (pow_ne_zero _ (group_action_orbit_separation.xi_nonzero b))]
  simp only [number_field_data_structure_derivations_and_power_series_independence.scaled_w_function, h, Pi.smul_apply, smul_eq_mul, number_field_data_structure_derivations_and_power_series_independence.braid_vector]
  rw [inv_mul_eq_div]

open Classical in
theorem approximation_data_structure_extension_existence_and_growth_bounds.height_bound_for_elements (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : size_bound_class.entropy_admissibility G) (hr : r + 1 ≤ group_action_orbit_separation.m)
    {ω : gluing_data ρ} {g : ℕ} (hg : g ≤ G group_action_orbit_separation.m)
    (hc : ∀ a b l, ∃ q, bounded_height_number_field_structure g q ∧ main_theorem_41 θ q = ω.c a b l)
    (hs : (main_theorem_41 θ qs).IsHomogeneous e) (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (main_theorem_41 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f : group_action_orbit_separation.Z.K}
    (hf : f ∈ group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) (aeval group_action_orbit_separation.Z.ξ (main_theorem_41 θ qs)) e b) :
    bounded_dependence_with_constant (G^[4] group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y f := by
  have hW := group_action_orbit_separation.height_bound_for_coefficient_construction hG h_closed_bound hr hg hc
  have hn : Fintype.card (Fin group_action_orbit_separation.Z.n) ≤ G^[3] group_action_orbit_separation.m := by
    rw [Fintype.card_fin]
    exact (Nat.le_succ_of_le group_action_orbit_separation.n_le_g).trans (hr.trans (hG.le_iterate_self 3 _))
  have h1 : 1 ≤ G^[2] group_action_orbit_separation.m := le_trans (by omega) (hr.trans (hG.le_iterate_self 2 _))
  have hdl : ∀ j, bounded_dependence_with_constant (G^[3] group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y
      (group_action_orbit_separation.Z.scaled_w_function (aeval group_action_orbit_separation.Z.ξ (main_theorem_41 θ qs)) e b j) := by
    intro j
    rw [group_action_orbit_separation.derivative_evaluation_formula_extension_existence_and_growth_bounds b j]
    exact ratio_of_growing_elements h_closed_bound _ h1 (group_action_orbit_separation.height_bound_for_composed_derivatives hG h_closed_bound hr j _)
      (bounded_dependence_with_constant.mono (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) (group_action_orbit_separation.size _))
      (group_action_orbit_separation.weight_nonzero_on_B hs log_height_upper_bound_height_bounds_and_monotonicity hB b)
  rw [number_field_data_structure_derivations_and_power_series_independence.candidate_roots_set, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hf
  rcases hf with ⟨I, -, rfl⟩ | ⟨⟨J, i₀⟩, -, rfl⟩
  · exact (h_closed_bound.bounded_degree_polynomial_representation_height_integrality_etale_results _ _ (Fin group_action_orbit_separation.Z.n)).2 _ hn fun i j => hW _ _
  · refine (h_closed_bound.bounded_degree_polynomial_representation_height_integrality_etale_results _ _ (Fin group_action_orbit_separation.Z.n)).2 _ hn fun i j => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · exact hdl j
    · exact hW _ _

open Classical in
theorem approximation_data_structure_extension_existence_and_growth_bounds.height_bound_for_ratio_power (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : size_bound_class.entropy_admissibility G) (hr : r + 1 ≤ group_action_orbit_separation.m)
    {ω : gluing_data ρ} {g : ℕ} (hg : g ≤ G group_action_orbit_separation.m)
    (hc : ∀ a b l, ∃ q, bounded_height_number_field_structure g q ∧ main_theorem_41 θ q = ω.c a b l)
    (hs : (main_theorem_41 θ qs).IsHomogeneous e) (log_height_upper_bound_height_bounds_and_monotonicity : aeval z (main_theorem_41 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : group_action_orbit_separation.Z.K}
    (hf₀ : f₀ ∈ group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) (aeval group_action_orbit_separation.Z.ξ (main_theorem_41 θ qs)) e b)
    (rational_in_zmultiples_implies_zero : f₀ ≠ 0) (I : Fin group_action_orbit_separation.Z.n → Fin ω.g) :
    bounded_dependence_with_constant (G^[7] group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y
      ((group_action_orbit_separation.Z.cross_product_symmetry (number_field_embedding_matrix group_action_orbit_separation.Z ω) I / f₀) ^ (G^[6] group_action_orbit_separation.m) / group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b)) := by
  have h1 : 1 ≤ G^[4] group_action_orbit_separation.m := le_trans (by omega) (hr.trans (hG.le_iterate_self 4 _))
  have hs0 := group_action_orbit_separation.weight_nonzero_on_B hs log_height_upper_bound_height_bounds_and_monotonicity hB b
  have hx : bounded_dependence_with_constant (G^[5] group_action_orbit_separation.m) group_action_orbit_separation.mk_indep_data.y (group_action_orbit_separation.Z.cross_product_symmetry (number_field_embedding_matrix group_action_orbit_separation.Z ω) I / f₀) :=
    ratio_of_growing_elements h_closed_bound _ h1 (group_action_orbit_separation.height_bound_for_elements hG h_closed_bound hr hg hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))))
      (group_action_orbit_separation.height_bound_for_elements hG h_closed_bound hr hg hc hs log_height_upper_bound_height_bounds_and_monotonicity hB b hf₀) rational_in_zmultiples_implies_zero
  have h_pow_le_pow : G^[5] group_action_orbit_separation.m ≤ G^[6] group_action_orbit_separation.m := hG.lift_iterate_monotone (by norm_num) le_rfl
  have pow_k_eq_16 : G group_action_orbit_separation.m ≤ G^[6] group_action_orbit_separation.m := hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
  refine (h_closed_bound.bounded_degree_polynomial_representation_height_integrality_etale_results group_action_orbit_separation.mk_indep_data (G^[6] group_action_orbit_separation.m) (Fin 2)).1
    ![group_action_orbit_separation.Z.cross_product_symmetry (number_field_embedding_matrix group_action_orbit_separation.Z ω) I / f₀, group_action_orbit_separation.w (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b)] _
    (fun j => by fin_cases j; exacts [bounded_dependence_with_constant.mono h_pow_le_pow hx, bounded_dependence_with_constant.mono pow_k_eq_16 (group_action_orbit_separation.size _)])
    ⟨X 0 ^ G^[6] group_action_orbit_separation.m, X 1, bounded_X_pow _ _,
      bounded_height_number_field_structure.mono (h1.trans (hG.lift_iterate_monotone (by norm_num) le_rfl)) (poly_variable_degree_bound _),
      by simpa using hs0, ?_⟩
  simp [mul_div_cancel₀ _ hs0]

end algebraic_independence_bounding

end valuation_height_bounds_4.derivations_and_power_series_independence
