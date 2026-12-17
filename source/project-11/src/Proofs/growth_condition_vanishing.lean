import Proofs.polynomial_growth_bounds
import Proofs.witt_ghost_ideal_membership
import Proofs.basis_existence_good_poly

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.bounded_solvability_iteration
open bounded_height_framework entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

set_option maxHeartbeats 4000000 in
private theorem G_satisfies_under_growth_conditions {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (total_coeff_degree : ∀ d N n k a a' κ E s grand_bound_to_the_eight : ℕ,
      grand_bound_to_the_eight ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + grand_bound_to_the_eight ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    height_bound_main.coefficient_vanishing_statement G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨grand_bound_to_the_eight, h_degree_eq, hD⟩ :=
    witt_vector_height_assembly.step_finite_decomposition.polynomial_growth_fourth_power d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at h_degree_eq
  have hk₀ := (total_coeff_degree d N n k a a' κ E _ grand_bound_to_the_eight h_degree_eq).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden h_nat_degree_bound hsurj hτ aeval_homogeneous_scaling_span_integrality_transcendence h_forall_b_y h_diag_bound hγ
    x hx
  obtain ⟨-, -, -, h_intro_var_15, -⟩ := main_result_19 p K (m + 1)
  have from_membership : 1 ≤ k' := by omega
  have degree_le_x : k ≤ k' := by omega
  have h_degree_eq : (grand_bound_to_the_eight : ℝ) ≤ k' := by exact_mod_cast (show grand_bound_to_the_eight ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have coeff_map_2 : (d * (k + (E * N + κ * a' + k) + E) + grand_bound_to_the_eight : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + grand_bound_to_the_eight ≤ k' by omega)
  have h_e_eq_zero : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h_a_ne_zero_2 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have height_of_finite_family_nonneg : 0 ≤ t := (g_nonzero_tau (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold approximation_teichmuller.number_field_p_adic_transfer.auxiliary_existence_condition_height_function_properties at h_forall_b_y
  choose 𝒳 h_x_exists h_form hloc form h_form_2 h_choose_5 h_form_property using h_forall_b_y
  set τ' := fun q : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → computable_with_exp_bound K (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set automorphic_form_group_action_relations := evaluation_submodule_bounded_height_framework p K (m + 1) k' (height_bound_main.witt_vector_evaluation.witt_vector_eval_construction p K (m + 1) den num e u a E
      mon) with term_ebckvh
  set Z := fun j => null p K (m + 1) k' (height_bound_main.witt_vector_evaluation.witt_vector_eval_construction p K
      (m + 1) den num e u a E mon) τ' γ U j with morphism_evaluation_at_points
  have hx' : ∀ Q ∈ Z (d + 1), ev K
      (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) x Q = 0 := hx
  set rank_bound_condition_rank_bound_group_action := fun i : Fin d => map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with approx_comap_prop
  set combined_structural_conditions_analytic_coordinate_subalgebra := fun i : Fin d => map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with h_combined_conditions
  set exists_le_witness := fun i : Fin d => map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with b_in_k0
  set weight_bracket_coefficients := fun i : Fin d => map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with h_bound_40
  set ub := fun i : Fin d => map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with select_local_pick_structure
  set integrally_bounded := fun i : Fin d => map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
    (rename (fun l => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) i (Sum.inl l))
        (map (approximation_teichmuller.number_field_p_adic_transfer.iterate_frobenius_comp_const K m) (den i))) with renamed_map
  set derivation_height_bounds_2 := fun i : Fin d => map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
    (rename (fun s => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) i (Sum.inl (e s)))
        (form i)) with h_renamed_form
  set P := fun i : Fin d => number_field_height_closure.witt_poly_algebra_map p K (m + 1)
      (height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have h_bound_24 : U 0 () = ∏ i, exists_le_witness i := by simp only [hU, b_in_k0, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, weight_bracket_coefficients i) ^ Γ j := fun j => by
    simp only [hU, h_bound_40, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ) (i : Fin d),
      map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
               (X (l, i)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 :=
    fun l i => approximation_teichmuller.number_field_p_adic_transfer.variable_in_valuation_filter_level_one m 1 (l, i) zero_le_one
  have h_var_index : ∀ (l : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ) (i : Fin d),
      map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X (l, i)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ'
               (τ l) :=
    fun l i => approximation_teichmuller.number_field_p_adic_transfer.variable_in_valuation_filter_level_one m τ' (l, i) (g_nonzero_tau l)
  have integrally_bounded_2 : ∀ i, integrally_bounded i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
      (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine number_field_height_closure.valuation_module_monotone_in_gamma ?_ (approximation_teichmuller.number_field_p_adic_transfer.bounded_eval_membership m
      (rename (fun l => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) i (Sum.inl l))
          (map (approximation_teichmuller.number_field_p_adic_transfer.iterate_frobenius_comp_const K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun l => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((approximation_teichmuller.number_field_p_adic_transfer.map_totalDegree_le_tower_exponential_bounds (approximation_teichmuller.number_field_p_adic_transfer.iterate_frobenius_comp_const K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have h_int_bound : ∀ i, integrally_bounded i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
      (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine number_field_height_closure.valuation_module_monotone_in_gamma ?_ (approximation_teichmuller.number_field_p_adic_transfer.bounded_eval_membership m
      (rename (fun l => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) i (Sum.inl l))
          (map (approximation_teichmuller.number_field_p_adic_transfer.iterate_frobenius_comp_const K m) (den i))) τ' t height_of_finite_family_nonneg fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun l => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((approximation_teichmuller.number_field_p_adic_transfer.map_totalDegree_le_tower_exponential_bounds (approximation_teichmuller.number_field_p_adic_transfer.iterate_frobenius_comp_const K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) height_of_finite_family_nonneg
  have derivation_height_in_weight : ∀ i, derivation_height_bounds_2 i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
      (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine number_field_height_closure.valuation_module_monotone_in_gamma ?_ (approximation_teichmuller.number_field_p_adic_transfer.bounded_eval_membership m
      (rename (fun s => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) i (Sum.inl (e s))) (form i)) 1
          1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun s => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (h_choose_5 i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have h_in_weight_le_submodule : ∀ i, derivation_height_bounds_2 i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
      (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine number_field_height_closure.valuation_module_monotone_in_gamma ?_ (approximation_teichmuller.number_field_p_adic_transfer.bounded_eval_membership m
      (rename (fun s => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) i (Sum.inl (e s))) (form i))
          τ' t height_of_finite_family_nonneg fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun s => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (h_choose_5 i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) height_of_finite_family_nonneg
  have hR1 : ∀ i, rank_bound_condition_rank_bound_group_action i - combined_structural_conditions_analytic_coordinate_subalgebra i * integrally_bounded i ∈ automorphic_form_group_action_relations :=
      fun i => height_bound_main.witt_vector_evaluation.den_relation_in_ideal den num e u a E mon m k' from_membership i
  have valuation_compat : ∀ i, exists_le_witness i - ub i ^ a * rank_bound_condition_rank_bound_group_action i ^ E ∈ automorphic_form_group_action_relations :=
    fun i => height_bound_main.witt_vector_evaluation.ghost_component_relation_in_ideal den num e u a E mon m k' from_membership i
  have hPdeg : ∀ i (ω : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => m + 1) K (ω ∘ height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) i) c →
        P i A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K ω c :=
    fun i => (h_intro_var_15 (height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index i)
        (height_bound_main.witt_vector_evaluation.left_inclusion_injective i)).1
  have h_forall_i : ∀ i,
      (evaluation_submodule_bounded_height_framework p K (m + 1) k (number_field_height_closure.witt_poly_element p K (m + 1) (den i) (num i))).map (P
          i).toLinearMap ≤ automorphic_form_group_action_relations :=
    fun i => (Submodule.map_mono (number_field_height_closure.weight_monotone_in_index degree_le_x _)).trans
      (height_bound_main.witt_vector_evaluation.ideal_map_le_ideal den num e u a E mon (m + 1) k' h_intro_var_15 i)
  have p_mem_prime : ∀ i (M : Submodule K (computable_with_exp_bound K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * weight_le_submodule_graded_ideal_witt_constructions_2 p
              (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have h_witt_denominator_bound : ∀ i, P i (number_field_height_closure.witt_poly_invertibility_element p K (m + 1) (β := β) (den i)) = integrally_bounded i :=
      fun i => by
    rw [approximation_teichmuller.number_field_p_adic_transfer.witt_poly_degree_shift]
    exact height_bound_main.witt_vector_evaluation.wittpolymap_commutes_with_rename (m + 1) h_intro_var_15 i Sum.inl _
  have surj_witness : ∀ i, P i (number_field_height_closure.witt_coeff_power p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [approximation_teichmuller.number_field_p_adic_transfer.witt_poly_variable_eq_X, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (height_bound_main.witt_vector_evaluation.wittpolymap_commutes_with_rename (m + 1) h_intro_var_15 i Sum.inl (X u)).trans
        (by rw [rename_X]; try rfl)
  have h_nonvanishing_3 : ∀ i, P i (map_stab p _ K (rename (fun s => Sum.inl (e s)) (form i))) = derivation_height_bounds_2 i :=
    fun i => height_bound_main.witt_vector_evaluation.wittpolymap_commutes_with_rename (m + 1) h_intro_var_15 i _ _
  have h_k_upper : ∀ i, V i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (h_x_exists i hQ))
  have v_le_weight_submodule : ∀ i, V i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (h_form i hQ))
  have h_forall_q : ∀ q : Fin d → computable_with_exp_bound K
      (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, rank_bound_condition_rank_bound_group_action i ^ E * q i ∈ Z 1 := by
    intro q hq
    have q_in_weight_submodule : ∀ i, q i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 k :=
      fun i => h_k_upper i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
        (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 k ∧
        rank_bound_condition_rank_bound_group_action i ^ E * q i - exists_le_witness i * B ∈ automorphic_form_group_action_relations * weight_le_submodule_graded_ideal_witt_constructions_2 p
            (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have pi_eq_q : P i Q = q i := hQq
      obtain ⟨B, hB, h_loc_result⟩ := hloc i Q hQ
      have theta_in_nonunits : P i B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, theta_in_nonunits, ?_⟩
      have hrel : integrally_bounded i ^ E * (q i - ub i ^ a * P i B) ∈ automorphic_form_group_action_relations * weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 k := by
        have h1 := p_mem_prime i _ k _ h_loc_result
        simp only [map_mul, map_pow, map_sub] at h1
        rw [h_witt_denominator_bound, surj_witness, pi_eq_q] at h1
        exact mul_le_mul' (h_forall_i i) le_rfl h1
      have hx1 : rank_bound_condition_rank_bound_group_action i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 (N + 1) :=
        number_field_height_closure.valuation_module_monotone_in_gamma (by linarith) (hX1 _ i)
      have hy1 : combined_structural_conditions_analytic_coordinate_subalgebra i * integrally_bounded i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 (N + 1) :=
        number_field_height_closure.valuation_module_monotone_in_gamma (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _ i) (integrally_bounded_2 i))
      have house_pow_le_pow_house := approximation_teichmuller.number_field_p_adic_transfer.pow_diff_mem_valuation (M := automorphic_form_group_action_relations) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (number_field_height_closure.valuation_module_monotone_in_gamma (by linarith) (q_in_weight_submodule i)) ?_
        exact number_field_height_closure.valuation_module_monotone_in_gamma (le_of_eq (by ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _ i) a) theta_in_nonunits)
      have e1 : rank_bound_condition_rank_bound_group_action i ^ E * q i - exists_le_witness i * P i B =
          (rank_bound_condition_rank_bound_group_action i ^ E - (combined_structural_conditions_analytic_coordinate_subalgebra i * integrally_bounded i) ^ E) * (q i - ub i ^ a * P i B) +
            (integrally_bounded i ^ E * (q i - ub i ^ a * P i B)) * combined_structural_conditions_analytic_coordinate_subalgebra i ^ E -
              (exists_le_witness i - ub i ^ a * rank_bound_condition_rank_bound_group_action i ^ E) * P i B := by ring
      have h_nonneg_8 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact number_field_height_closure.submodule_valuation_module_monotone le_rfl
          (by linarith) (number_field_height_closure.submodule_times_valuation_module_additive house_pow_le_pow_house hdiff)
      · exact number_field_height_closure.submodule_valuation_module_monotone le_rfl
          (by linarith) (number_field_height_closure.submodule_times_valuation_module_additive hrel (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _ i) E))
      · exact number_field_height_closure.submodule_valuation_module_monotone le_rfl
          (by linarith) (number_field_height_closure.submodule_times_valuation_module_additive
              (number_field_height_closure.submodule_in_valuation_module_nonneg le_rfl (valuation_compat i)) theta_in_nonunits)
    choose B hB h_y_b using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := approximation_teichmuller.number_field_p_adic_transfer.finset_prod_diff_mem_valuation (M := automorphic_form_group_action_relations) Finset.univ (fun i => rank_bound_condition_rank_bound_group_action i ^ E * q i)
        (fun i => exists_le_witness i * B i) hc0
      (fun i _ => number_field_height_closure.valuation_module_monotone_in_gamma (by linarith)
          (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _ i) E) (q_in_weight_submodule i)))
      (fun i _ => number_field_height_closure.valuation_module_monotone_in_gamma (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _ i) (hB i)))
          (fun i _ => h_y_b i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have h_prod_in_set : ∏ i, exists_le_witness i * B i ∈
        Submodule.span K {∏ i, exists_le_witness i} * weight_le_submodule_graded_ideal_witt_constructions_2 p
            (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := approximation_teichmuller.number_field_p_adic_transfer.product_in_valued_set Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine number_field_height_closure.null_space_step_induction (j := 0) ?_ ?_ ?_
    · have h1 := approximation_teichmuller.number_field_p_adic_transfer.product_in_valued_set Finset.univ (fun i => rank_bound_condition_rank_bound_group_action i ^ E * q i)
          (fun _ => (E + k : ℝ))
        fun i _ =>
        number_field_height_closure.valuation_module_monotone_in_gamma (le_of_eq (by ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _ i) E) (q_in_weight_submodule i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact number_field_height_closure.valuation_module_monotone_in_gamma hA1 h1
    · have h1 := approximation_teichmuller.number_field_p_adic_transfer.product_in_valued_set Finset.univ (fun i => rank_bound_condition_rank_bound_group_action i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          number_field_height_closure.valuation_module_monotone_in_gamma (le_of_eq
              (by ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h_var_index _ i) E) (v_le_weight_submodule i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact number_field_height_closure.valuation_module_monotone_in_gamma h_diag_bound h1
    · intro f
      cases f
      rw [h_bound_24]
      have e2 : ∏ i, rank_bound_condition_rank_bound_group_action i ^ E * q i =
          ∏ i, exists_le_witness i * B i + (∏ i, rank_bound_condition_rank_bound_group_action i ^ E * q i - ∏ i, exists_le_witness i * B i) := by ring
      rw [e2]
      refine add_mem (number_field_height_closure.submodule_valuation_module_monotone (le_sup_left.trans le_sup_left) ?_ h_prod_in_set)
        (number_field_height_closure.submodule_valuation_module_monotone (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) moller_character_formula
        linarith
      · linarith
  have h_integrally_bounded : ∀ i, integrally_bounded i ^ E * derivation_height_bounds_2 i ^ a' ∈
      (V i ⊔ automorphic_form_group_action_relations) * weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := p_mem_prime i _ k _ (h_form_property i)
    simp only [map_mul, map_pow] at h1
    rw [h_witt_denominator_bound, h_nonvanishing_3, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (h_forall_i i)) le_rfl h1
  have h_product_in_set : ∏ i, rank_bound_condition_rank_bound_group_action i ^ E * (integrally_bounded i ^ E * derivation_height_bounds_2 i ^ a') ∈
      (Z 1 ⊔ automorphic_form_group_action_relations) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := approximation_teichmuller.number_field_p_adic_transfer.product_submodule_ball_bound V automorphic_form_group_action_relations (Z 1) (fun i => rank_bound_condition_rank_bound_group_action i ^ E)
        (fun i => integrally_bounded i ^ E * derivation_height_bounds_2 i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) transition_matrix_existence hc₁ h_e_eq_zero
      (fun i => (h_k_upper i).trans (number_field_height_closure.valuation_module_monotone_in_gamma (by
        have := mul_nonneg h_e_eq_zero valuation_bound_submodule_2
        have := mul_nonneg h_nonneg_expression h_a_ne_zero_2
        linarith)))
      (fun i => number_field_height_closure.valuation_module_monotone_in_gamma (le_of_eq (by ring)) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _ i) E))
      h_forall_q h_integrally_bounded
      (fun i => number_field_height_closure.valuation_module_monotone_in_gamma (by linarith)
          (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (integrally_bounded_2 i) E) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (derivation_height_in_weight i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, rank_bound_condition_rank_bound_group_action i ^ E * integrally_bounded i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
             (X (.inr (.inr (.inr (b i, j, true))), i))
             with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
             (X (.inr (.inr (.inl (b i))), i)) with h_norm_sq_nonneg
  set psi_beta := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
             (X (.inr (.inr (.inr (b i, j, false))), i))
             with h_mul_self_sqrt
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, weight_bracket_coefficients i' ^ Γ i else derivation_height_bounds_2 i ^ a'
        with hF'
  have h_derivation_height_eq_sum : ∀ i, derivation_height_bounds_2 i = ∑ j, α' i j • map_stab p
      (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
      (rename (fun s => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) i (Sum.inl (e s)))
          (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg
        (fun F => map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
      (rename (fun s => height_bound_main.witt_vector_evaluation.sum_inl_pair_with_index (μ := μ) i (Sum.inl (e s))) F))
          (height_bound_main.witt_vector_evaluation.homogeneous_poly_decomposition_witt_vector_eval_construction_group mon h_nat_degree_bound hsurj (h_choose_5 i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have h_group_relations : ∀ b i, ℓ b i - (tt b i * derivation_height_bounds_2 i + weight_bracket_coefficients i * psi_beta b i) ∈ automorphic_form_group_action_relations := fun b i => by
    rw [h_derivation_height_eq_sum i]
    simp only [hℓ, h_mul_self_sqrt]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (height_bound_main.witt_vector_evaluation.ghost_component_relation_with_rename_in_ideal den num e u a E mon m
        k' from_membership i (b i) j)
  have h_entropy_bound_5 : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have h_nonneg_product_7 : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have one_le_nat_expr : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [h_entropy_bound_5]; linarith
  have h_g_d_bound : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := approximation_teichmuller.number_field_p_adic_transfer.product_in_valued_set Finset.univ (fun i => rank_bound_condition_rank_bound_group_action i ^ E * integrally_bounded i ^ E)
        (fun _ => (E + E * N : ℝ))
        fun i _ =>
      number_field_height_closure.valuation_module_monotone_in_gamma (le_of_eq
          (by ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _ i) E) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (integrally_bounded_2 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact number_field_height_closure.valuation_module_monotone_in_gamma (by rw [h_entropy_bound_5]; linarith) h1
  have h_sum_bound_11 : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K
               (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1
                                                              ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (number_field_height_closure.valuation_module_monotone_in_gamma one_le_nat_expr (hX1 _ i))
  have h_weight_le_submodule : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 grand_bound_to_the_eight ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, weight_bracket_coefficients i) ^ Γ j} ⊔ automorphic_form_group_action_relations ⊔ Submodule.span K {F' b j}) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 grand_bound_to_the_eight :=
    fun b => hD p K (approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d) (m + 1) automorphic_form_group_action_relations g derivation_height_bounds_2 (ℓ b) (tt b) weight_bracket_coefficients
        (psi_beta b) h_g_d_bound fun i =>
      ⟨number_field_height_closure.valuation_module_monotone_in_gamma (by rw [h_entropy_bound_5]; linarith) (derivation_height_in_weight i), h_sum_bound_11 b i true,
        number_field_height_closure.valuation_module_monotone_in_gamma one_le_nat_expr (hX1 _ i), number_field_height_closure.valuation_module_monotone_in_gamma one_le_nat_expr (hX1 _ i),
            h_sum_bound_11 b i false, h_group_relations b i⟩
  have h_mem_graded_ideal : g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := approximation_teichmuller.number_field_p_adic_transfer.product_in_valued_set Finset.univ (fun i => rank_bound_condition_rank_bound_group_action i ^ E * integrally_bounded i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        mul_mem_valuation_set_graded_ideal_witt_constructions_2 (number_field_height_closure.valuation_module_monotone_in_gamma (mul_le_mul_of_nonneg_left (hτ _).2 h_e_eq_zero) (pow_mem_valuation_set_graded_ideal_witt_constructions_2
            (h_var_index _ i) E))
          (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h_int_bound i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have fin_d_bound : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j h_j_def
    have moller_column_decomposition : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with h_good_sequence
    set integral_valuation_lift : ℝ := (a' : ℝ) * (t * κ) with h_divisibility_2
    have valuation_compat_2 : 0 ≤ integral_valuation_lift := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, weight_bracket_coefficients i' ^ Γ i
        else derivation_height_bounds_2 i ^ a') ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else integral_valuation_lift) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have mem_weight_submodule : ℓ b i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
            (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (number_field_height_closure.valuation_module_monotone_in_gamma (aeval_homogeneous_scaling_span_integrality_transcendence (b i) j) (h_var_index _ i))
        have h1 := approximation_teichmuller.number_field_p_adic_transfer.product_in_valued_set (Finset.univ.erase i) (fun i' => weight_bracket_coefficients i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h_var_index _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 mem_weight_submodule (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h_in_weight_le_submodule i) a'
    have H_product_rule := approximation_teichmuller.number_field_p_adic_transfer.product_in_valued_set Finset.univ _
        (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else integral_valuation_lift)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else integral_valuation_lift) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * integral_valuation_lift := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else integral_valuation_lift) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + integral_valuation_lift) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have h_a_2 : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [h_good_sequence]
        push_cast [Nat.cast_sub moller_column_decomposition]
        ring
    have h_gamma_applied := hγ j h_j_def
    push_cast at h_gamma_applied
    have h_bound_22 : (d : ℝ) * integral_valuation_lift = d * a' * t * κ := by rw [h_divisibility_2]; ring
    refine number_field_height_closure.valuation_module_monotone_in_gamma ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_mem_graded_ideal H_product_rule)
    linarith [hsum, h_a_2, h_gamma_applied, h_bound_22]
  have derivation_coefficient_uniqueness : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ automorphic_form_group_action_relations) * weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, rank_bound_condition_rank_bound_group_action i ^ E * (integrally_bounded i ^ E * derivation_height_bounds_2 i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact h_product_in_set
    | succ j ih =>
      intro hj
      have h_j_def : j < d := hj
      have ih1 := (ih h_j_def.le).1
      obtain ⟨total_coeff_degree, h_deformation⟩ := h_weight_le_submodule b ⟨j, h_j_def⟩
      have hle : (Submodule.span K {(∏ i, weight_bracket_coefficients i) ^ Γ j} ⊔ automorphic_form_group_action_relations ⊔ Submodule.span K {F' b j}) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 grand_bound_to_the_eight ≤
          (Submodule.span K {(∏ i, weight_bracket_coefficients i) ^ Γ j} ⊔ automorphic_form_group_action_relations ⊔ Z (j + 1)) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (number_field_height_closure.valuation_module_monotone_in_gamma h_degree_eq)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (number_field_height_closure.valuation_module_monotone_in_gamma h_degree_eq)
        · exact (approximation_teichmuller.number_field_p_adic_transfer.span_single_element_mul_ball_submodule_bound ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (number_field_height_closure.valuation_module_monotone_in_gamma coeff_map_2))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine number_field_height_closure.null_space_step_induction (j := j + 1) (number_field_height_closure.valuation_module_monotone_in_gamma h_degree_eq total_coeff_degree)
            (fin_d_bound b j h_j_def) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle h_deformation
      exact ⟨number_field_height_closure.submodule_in_valuation_module_nonneg hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have h_eventually_eq_neg_imag : ∀ l, ev K (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) x
      (map_stab p (fun _ : approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ × Fin d => m + 1) K (X l)) =
          (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [height_bound_main.witt_vector_evaluation.ev_coeff_zero_pow_p_m, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with moller_character_formula | moller_column_decomposition
  · subst moller_character_formula
    exfalso
    have h1 := hx' 1 (number_field_height_closure.null_space_step_induction (j := 0) (number_field_height_closure.one_in_valuation_module_nonneg
        (Nat.cast_nonneg _))
      (number_field_height_closure.one_in_valuation_module_nonneg (by simpa using h_diag_bound)) fun f => by
        cases f
        rw [h_bound_24, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : computable_with_exp_bound K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ automorphic_form_group_action_relations) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k' : ℝ) :=
          number_field_height_closure.valuation_module_in_span_join ⊥ automorphic_form_group_action_relations (number_field_height_closure.one_in_valuation_module_nonneg (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact number_field_height_closure.submodule_valuation_module_monotone le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have det_bound_divisibility : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← det_bound_divisibility]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply h_form_2 i
    rw [height_bound_main.witt_vector_evaluation.homogeneous_poly_decomposition_witt_vector_eval_construction_group mon h_nat_degree_bound hsurj (h_choose_5 i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have height_bound_bilinear : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have h_statement :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← cubic_diophantine_bound_for_helper_fn b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h_coeff_product := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, h_coeff_product]
      exact h_statement
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using height_bound_bilinear
  have homogeneous_form_eval_diophantine_approximation_main_2 := hx' _ ((derivation_coefficient_uniqueness b d le_rfl).2 moller_column_decomposition)
  have lift_upper_half_plane : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, weight_bracket_coefficients i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [lift_upper_half_plane, hg, map_mul, map_prod, map_prod] at homogeneous_form_eval_diophantine_approximation_main_2
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) homogeneous_form_eval_diophantine_approximation_main_2
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [approx_comap_prop]
      rw [h_eventually_eq_neg_imag]
      exact pow_ne_zero _ (hnz i).1
    · simp only [renamed_map]
      rw [height_bound_main.witt_vector_evaluation.ev_coeff_zero_pow_p_m, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [height_bound_main.witt_vector_evaluation.coeff_zero_pow_p_m_eval_map] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, h_eventually_eq_neg_imag]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [h_bound_40]
      rw [h_eventually_eq_neg_imag]
      exact pow_ne_zero _ (hnz i').2.2.1

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.bounded_solvability_iteration
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework witt_vector_height_assembly.bounded_solvability_iteration

theorem algorithm_requirements_bundle.opaque_equality_instance : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_main.coefficient_vanishing_statement := fun _ _ _ h =>
  G_satisfies_under_growth_conditions (linear_bound_via_growth_function h) (complex_polynomial_bound_via_growth h)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
