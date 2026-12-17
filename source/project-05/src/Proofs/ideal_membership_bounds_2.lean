import Proofs.ideal_membership_bounds
import Proofs.weight_filtration_monomial
import Proofs.witt_vector_weighted_ideal
import Proofs.witt_vector_filter_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.field_extension_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

private theorem membership_preservation_under_combination {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N} (x₀ : boolean_formula (move_type ι V)) (l : List (boolean_formula (move_type ι V)))
    (h0 : q ∈ submodule_from_lattice p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submodule_from_lattice p dep N y w) : q ∈ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submodule_from_lattice p dep N y a ⊓ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

private theorem bounded_by_m_plus_one {ι κ φ : Type} {m s : ℕ} : ∀ t, node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold node_weight_hilbert_nullstellensatz_core
  split <;> omega

open weight_filtration_monomial in
theorem monomial_case_bound_proved : monomial_case_bound := by
  intro h_intro_elem ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A derivative_extension_analytic hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (diagram_energy_bounds ι κ φ s)) l, 0 ≤ indicator_function_graded_ideal_witt_constructions T l := fun T l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num
  have infimum_related_value : ∀ v l, evaluate_y_over_D (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (index_bound_by_n hn l))
  rw [← eval_monomial_substitution_identity p ρ B, dyadic_reindexing_split _ _ A (fun a => base_scale_factor k s * N < dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (false_side_finset κ)) a)]
  set G := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (mean_width κ n p) (monomial B 1) with hG
  set σ := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) with hσ
  have total_coeff_degree : ∀ a ∈ G.support, dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a = dual_vector_sum_formula p 1 B := fun a ha => by
    have e1 : dual_vector_sum_formula p (1 : κ → ℝ) B = dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [indicator_function_graded_ideal_witt_constructions]
    rw [e1, finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := constant_degree_fn κ n) (n := n) (fun _ => le_rfl) _ a,
      finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, weight_preservation p B a ha]
  have product_in_graded_ideal_2 : ∀ S : Finset (grid_index_type (constant_degree_fn κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := eval_monomial_degree_bound_weight_filtration_monomial (φ := φ) (s := s) p hn hk ρ hρ a
      rw [total_coeff_degree a (hS ha)] at h1
      have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_open_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => base_scale_factor k s * N < dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (false_side_finset κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y' (.inl ())))
        (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := φ) (s := s) κ)) (base_scale_factor k s * N) := by
    refine h_intro_elem p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (evaluate_y_over_D (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (base_scale_factor k s * N)
      (fun l _ => infimum_related_value _ l) subset_rfl ?_
    have h0 : int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (evaluate_y_over_D (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [int_to_witt_vector, evaluate_y_over_D]
    rw [h0, ideal_at_zero_equals_base]
    refine Submodule.sum_mem _ fun a ha => ?_
    have main_implication_one_holds_number_theoretic_transfer := (Finset.mem_filter.1 ha).2
    have h1 := eval_monomial_membership (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weight_gt_submodule p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := φ) (s := s) κ)) (base_scale_factor k s * N) :=
      mem_open_superlevel_iff.2 fun b hb => main_implication_one_holds_number_theoretic_transfer.trans_le (mem_closed_superlevel_iff.1 h1 b hb)
    have h3 := mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 h2 (mem_closed_superlevel_iff.2 fun b _ => weighted_sum_nonneg_graded_ideal_witt_constructions (hω _) b : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_intro_var_25 : ∀ g : ι → Fin (block_count_from_fintype ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ base_scale_factor k s * N < dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (false_side_finset κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y' (.inr (.inr (i, g)))))
          (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := φ) κ i)) (2 * base_scale_factor k s * N) := by
    intro g
    refine h_intro_elem p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * base_scale_factor k s * N) (fun l _ => infimum_related_value _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
    have hsplit : dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a =
        dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (false_side_finset κ)) a + dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (true_side_finset κ)) a := by
      rw [← additive_weight_filtration_monomial]; congr 1; funext span_2
      rcases span_2 with ⟨b, c⟩; cases b <;> simp [indicator_function_graded_ideal_witt_constructions, false_side_finset, true_side_finset]
    have hE : 2 * base_scale_factor k s * N < dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (true_side_finset κ)) a := by
      have := total_coeff_degree a imaginary_part_inequality; push_neg at main_implication_one_holds_number_theoretic_transfer; linarith
    have h1 := eval_monomial_indexed_membership (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (evaluate_y_over_D (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := φ) κ i)) (2 * base_scale_factor k s * N) :=
      Submodule.mem_comap.2 (mem_open_superlevel_iff.2 fun b hb => hE.trans_le (mem_closed_superlevel_iff.1 h1 b hb))
    have h3 := ideal_closed_under_multiplication_graded_ideal_witt_constructions (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold mem_support_pair
  refine ⟨add_mem (product_in_graded_ideal_2 _ (Finset.filter_subset _ _)) (product_in_graded_ideal_2 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_collection κ n i) ⊔ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (base_atom_hilbert_nullstellensatz_core κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, product_in_graded_ideal_2 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, product_in_graded_ideal_2 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold atom_collection
  refine list_fold_membership p _ N y' _ _ (h_intro_var_25 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_intro_var_25 g

section
open submodule_weight_bounds
open theory_with_continuous_lub

theorem atom_power_case_bound_main : atom_power_case_bound := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ four_element_fin_vector shifted_cl_index _ z ρ u p _ N y' hu hy i f gg E A derivative_extension_analytic _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have poly_congruent_mod_uniformizer_implies_divisibility : ∀ v l, evaluate_y_over_D (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold node_weight_hilbert_nullstellensatz_core; split <;> omega))
  have entrywise_differentiability_quadratic_form_factorization := (evaluation_membership_bounds_hilbert_nullstellensatz_core_2 ι κ φ (m + 1) s k (fun _ => 0) u p four_element_fin_vector (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : diagram_energy_bounds ι κ φ s → ℤ => evaluation_congruence_modulo_ideal (p := p) (m := m) (T := prefix_filter_set (ι := ι) (φ := φ) κ i)
    (fun l => by simp [prefix_filter_set]) y (u i f)
  generalize pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) (map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at entrywise_differentiability_quadratic_form_factorization iU ⊢
  have h0 : 0 < node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have valuation_bound_fn := fun y => evaluation_at_indexed_variable (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y _ h0
  have pow_var_in_ideal := fun ω j => power_of_variable_in_ideal (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at pow_var_in_ideal
  generalize (X (lift_to_positive_degree _ h0) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) = π at valuation_bound_fn pow_var_in_ideal
  have in_weight_submodule : π ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k := by
    have := witt_filtration_valuation_bound.weight_eq_subset_weight_le (pow_var_in_ideal 1 1)
    rw [pow_one] at this
    exact monotone_submodule_weight_bounds (by simpa using hk) this
  refine mem_map_subtype_iff.1 ?_
  have nat_equiv_unit_finsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [map_subtype_sup, nat_equiv_unit_finsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_j_le_e : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have product_in_graded_ideal_2 : π ^ j * (U - π) ^ (E - j) * A ∈ filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
    witt_filtration_valuation_bound.mem_set_c_with_larger_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 in_weight_submodule j) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.sub_mem _ entrywise_differentiability_quadratic_form_factorization in_weight_submodule) _)) hA) (by
      rw [Nat.cast_sub h_j_le_e]
      linarith)
  by_cases hj' : (gg + base_scale_factor k s) * N < j
  · refine Submodule.mem_sup_right (mem_map_subtype_iff.2 ⟨product_in_graded_ideal_2, h1f p _ _ _ _ _ _ (fun l _ => poly_congruent_mod_uniformizer_implies_divisibility (.inl ()) l) subset_rfl ?_⟩)
    have e : int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (evaluate_y_over_D (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, ideal_at_zero_equals_base, mul_assoc]
    refine witt_filtration_valuation_bound.mem_set_closed_under_multiplication (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound _)
      (witt_filtration_valuation_bound.strict_gamma_subset (witt_filtration_valuation_bound.weight_eq_submodule_subset_weight_ge_submodule_witt_filtration_valuation_bound (pow_var_in_ideal _ j)) ?_) _
    rwa [indicator_function_graded_ideal_witt_constructions, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : diagram_energy_bounds ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y)
          (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (2 * base_scale_factor k s * N) := fun y e => by
      have h1 := witt_filtration_valuation_bound.weight_eq_submodule_subset_weight_ge_submodule_witt_filtration_valuation_bound (pow_var_in_ideal (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, indicator_function_graded_ideal_witt_constructions, if_pos (by simp [prefix_filter_set])] at h1
      refine product_with_power_in_weighted_set (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound _) ?_ ?_ _ _
      · rw [map_sub, valuation_bound_fn, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub h_j_le_e]
        linarith
    have clamped_quantized_step : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ finsupp_zmod_p_pow p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (prefix_filter_set κ i) (2 * base_scale_factor k s))) := fun g =>
      mem_map_subtype_iff.2 ⟨product_in_graded_ideal_2, h1f p _ _ _ _ _ _ (fun l _ => poly_congruent_mod_uniformizer_implies_divisibility (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [evaluate_y_over_D]))⟩
    refine Submodule.mem_sup_left (mem_map_subtype_of_list (clamped_quantized_step _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact clamped_quantized_step g

end

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (norm_set_monotone_membership weight_nonneg_witt_filtration_valuation_bound) in
theorem linear_combination_remainder_ideal_bound : linear_combination_remainder_bound := by
  intro h_valuation_cond_5 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A complex_invariance derivative_extension_analytic _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have pair_shift_succ : pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support,
        rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← witt_vector_filter_evaluation.witt_inl_evaluation (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← witt_vector_filter_evaluation.witt_decomposition_identity (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      truncated_binomial_matrix _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [witt_vector_filter_evaluation.witt_inr_inl_evaluation]
  have total_coeff_degree : ∀ J : grid_index_type (fun _ : ι => m + 1),
      rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance := by
    intro J
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (bounded_by_m_plus_one (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_univ (p := p) i) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J hC)
    have hH := witt_vector_filter_evaluation.filter_monomial_evaluation_dep (bounded_by_m_plus_one (ι := ι) (κ := κ) (φ := φ) (s := s))
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_subset (p := p) Finset.univ i) J 1
    rw [witt_vector_filter_evaluation.witt_inr_inl_evaluation, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition.weight_univ_eq_one] at hB
    rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition.weight_univ_eq_one] at hH
    exact norm_set_monotone_membership (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hH)
  have hoff : ∀ J : grid_index_type (fun _ : ι => m + 1), dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N → ∀ i' : Fin s, i' < i →
      rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i')) (2 * base_scale_factor k s * N) := by
    intro J left_kernel_of_one_minus_eps i' hi'
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (bounded_by_m_plus_one (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_for_predecessor (p := p) hi') (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J hC)
    have hH := witt_vector_filter_evaluation.filter_monomial_evaluation_dep (bounded_by_m_plus_one (ι := ι) (κ := κ) (φ := φ) (s := s))
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_subset (p := p) (prefix_filter_set κ i') i) J 1
    rw [witt_vector_filter_evaluation.witt_inr_inl_evaluation] at hB
    exact norm_set_monotone_membership (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact left_kernel_of_one_minus_eps)
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hH)
  refine ⟨(frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter (fun J => dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
    fun J left_kernel_of_one_minus_eps => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2
    exact ⟨hJ', total_coeff_degree J, hoff J hJ'⟩
  ·
    have hsplit : pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => ¬ dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [pair_shift_succ, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support (fun J => dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have product_in_graded_ideal_2 : ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => ¬ dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
      Submodule.sum_mem _ fun J _ => mem_open_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (total_coeff_degree J) hA) a ha).trans_lt hN
    have existence_special_eigenvector : ∀ g : ι → Fin (block_count_from_fintype ι (m + 1) s k + 1),
        ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => ¬ dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p _ (y' (.inr (.inr (i, g))))) (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i))
          (2 * base_scale_factor k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : evaluate_y_over_D (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            evaluate_y_over_D (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [evaluate_y_over_D]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J left_kernel_of_one_minus_eps => ?_
      have hJ' : 2 * base_scale_factor k s * N < dual_vector_sum_formula p 1 J := not_le.1 (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2
      have hI := witt_vector_filter_evaluation.filter_monomial_unit_evaluation (bounded_by_m_plus_one (ι := ι) (κ := κ) (φ := φ) (s := s))
        (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_with_hypothesis (p := p) i _ hy) hJ'
      have := ideal_closed_under_multiplication_graded_ideal_witt_constructions (weight_nonneg_witt_filtration_valuation_bound _) hI (rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) * A)
      convert this using 1
      ring
    refine ⟨product_in_graded_ideal_2, ?_⟩
    unfold atom_collection
    refine membership_preservation_under_combination _ _ (existence_special_eigenvector _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact existence_special_eigenvector g

end bounded_height_framework.hilbert_nullstellensatz_core.field_extension_data
