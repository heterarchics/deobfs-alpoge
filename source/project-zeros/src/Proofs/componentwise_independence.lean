module

public import Proofs.height_sieve_scaling
public import Proofs.sieve_weighted_sum_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.global_zeta_properties.sieve_weighted_sum_bounds_2
open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.global_zeta_properties

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

private theorem foldr_box_preservation {Γ ι : Type} {T : product_finite_type → Γ} (f : ι → W.M.F) (hf : ∀ j, stabilizer_of_coloring T (f j)) :
    ∀ l : List ι, stabilizer_of_coloring T ((l.map f).foldr (· ⊞₂ ·) 0)
  | [] => (fixed_set_of_cocycle_nonempty_closed T).1.zero
  | a :: l => (fixed_set_of_cocycle_nonempty_closed T).1.box _ (hf a) _ (foldr_box_preservation f hf l)

private theorem foldr_component_lower_bound {Γ ι : Type} {T : product_finite_type → Γ} (hT : Loc T) (η : linear_recurrence_and_polynomial_bounds p W.M)
    (det_function_exists : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (f : ι → W.M.F)
    (hf : ∀ j, stabilizer_of_coloring T (f j)) (j₀ : ι) :
    ∀ l : List ι, j₀ ∈ l → martingale_type_via_monotone_linear_growth.lipschitz_extension s (f j₀) η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s ((l.map f).foldr (· ⊞₂ ·) 0) η
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    by_cases ha : a = j₀
    · subst ha
      have hb := martingale_type_via_monotone_linear_growth.height_subadditivity_limit η s (f a) ((l.map f).foldr (· ⊞₂ ·) 0)
      have h0 := det_function_exists _ (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (foldr_box_preservation f hf l) hT)
      linarith
    · have hl : j₀ ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := foldr_component_lower_bound hT η det_function_exists s f hf j₀ l hl
      rw [normed_smul_metric_space.op_commutativity]
      have hb := martingale_type_via_monotone_linear_growth.height_subadditivity_limit η s ((l.map f).foldr (· ⊞₂ ·) 0) (f a)
      have h0 := det_function_exists _ (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (hf a) hT)
      linarith

private theorem finset_box_component_bound {Γ ι : Type} [Fintype ι] {T : product_finite_type → Γ} (hT : Loc T) (η : linear_recurrence_and_polynomial_bounds p W.M)
    (det_function_exists : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (f : ι → W.M.F)
    (hf : ∀ j, stabilizer_of_coloring T (f j)) (j₀ : ι) {e : W.M.F} (he : exists_coloring_stabilizer_probabilistic_independence_bounds_3 e) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s (f j₀) η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (span_of_finset_pairwise Finset.univ f ⊞₂ e) η := by
  have h1 : martingale_type_via_monotone_linear_growth.lipschitz_extension s (f j₀) η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s (span_of_finset_pairwise Finset.univ f) η :=
    foldr_component_lower_bound hT η det_function_exists s f hf j₀ _ (Finset.mem_toList.2 (Finset.mem_univ _))
  have h2 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit η s (span_of_finset_pairwise Finset.univ f) e
  have h3 := det_function_exists e he
  linarith

private theorem sum_norm_le_max_norm (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F) (u : W.M.F)
    (s : OnePoint (ZMod p)) : ∑ w ∈ N, inner_product_form (z w) u ≤ inner_product_form (fibonacci_map_zmod_p p N z s) u := by
  have h1 := cone_sum_bound_via_projection N z u
  have h2 := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) (cone_element_from_finset N z) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, cone_max_via_embedding] at h2
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure (fibonacci_map_zmod_p p N z s) u]
  linarith

private theorem componentwise_independence {ι : Type} [Fintype ι] [DecidableEq ι] {G : product_finite_type → ι → ZMod (p ^ n)} (h : uniform_random_variable G)
    (i : ι) : uniform_random_variable fun ω => G ω i :=
  h.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i) fun x => ⟨fun _ => x, rfl⟩)

private theorem difference_componentwise_independence {ι : Type} [Fintype ι] [DecidableEq ι] {G G' : product_finite_type → ι → ZMod (p ^ n)}
    (h : uniform_random_variable (shifted_pair G G')) (i : ι) : uniform_random_variable (shifted_pair (fun ω => G ω i) fun ω => G' ω i) :=
  h.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i).prodMap
    (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i)) fun x => ⟨(fun _ => x.1, fun _ => x.2), rfl⟩)

private theorem relation_transitivity_componentwise_independence_bounds {Γ Δ Θ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {T : product_finite_type → Θ} (h : measurable_wrt Z Z')
    (h' : measurable_wrt Z' T) : measurable_wrt Z T :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

private theorem sieve_congruence_bound_single {Γ : Type} {T : product_finite_type → Γ} {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂)) (hT : measurable_wrt (shifted_pair E₁ E₂) T) (v : OnePoint (ZMod p)) :
    stabilizer_of_coloring T (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) := by
  obtain ⟨hu, hf, -⟩ := single_update_comb_eq (p := p) hE v
  have h1 : stabilizer_of_coloring T (mollifier_function_construction S n a (one_point_linear_combo E₁ E₂ v)) :=
    (additive_combinatorics_sieve.difference_operator_inequalities.evaluation_satisfies_independence S ha (independent_family_measure.indep_fst hu)).mono
      (relation_transitivity_componentwise_independence_bounds (relation_transitivity_componentwise_independence_bounds (independent_family_measure.indep_left _ _) hf) hT)
  have h2 : stabilizer_of_coloring T (mollifier_function_construction S n c (one_point_swap_combo E₁ E₂ v)) :=
    (additive_combinatorics_sieve.difference_operator_inequalities.evaluation_satisfies_independence S hc (independent_family_measure.pair_independent_snd hu)).mono
      (relation_transitivity_componentwise_independence_bounds (relation_transitivity_componentwise_independence_bounds (independent_family_measure.indep_right _ _) hf) hT)
  exact (fixed_set_of_cocycle_nonempty_closed T).1.box _ h1 _ h2


private theorem constant_cone_scaling (a : ℕ → ℝ → ℝ≥0) (r : ℝ≥0) :
    cross_sum_p_adic p n a (truncate_at_j n fun _ => r) = r * additive_combinatorics_sieve.Cone.top_val p n a := by
  unfold cross_sum_p_adic additive_combinatorics_sieve.Cone.top_val
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  simp only [truncate_at_j, if_pos hm']
  unfold inner_product_module_map_teichmuller integral_single
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p <;> simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply, hμ, mul_comm]


open Classical in
theorem main_inequality_componentwise_independence_bounds (hW : prime_interval_and_condition_prop) {Pl h_pl_type : Type} [Fintype Pl] [Fintype h_pl_type]
    {a c : Pl → ℕ → ℝ → ℝ≥0} {d : h_pl_type → ℕ → ℝ → ℝ≥0}
    (ha : ∀ π, decreasing_truncated_sequence_prop n (a π)) (hc : ∀ π, decreasing_truncated_sequence_prop n (c π)) (hd : ∀ i, decreasing_truncated_sequence_prop n (d i))
    (hac : ∀ π m, ∀ μ ∈ open_interval_one_to_p p, c π m μ ≤ a π m μ ∧ a π (m + 1) μ ≤ c π m μ)
    (imaginary_part_inequality : ∀ π m μ, a π m μ ≤ 1) (moller_column_decomposition : ∀ i m μ, d i m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ π m μ, a π m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (h_range : ∀ i m μ, d i m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (E₁ E₂ : Pl → product_finite_type → ZMod (p ^ n)) (F : h_pl_type → product_finite_type → ZMod (p ^ n))
    (hE : uniform_random_variable fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
    (N : Finset (OnePoint (ZMod p))) (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧
      z v = span_of_finset_pairwise Finset.univ (Sum.elim (fun π => cone_construction_cone_evaluation_decomposition_2 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => mollifier_function_construction S n (σ • d i) (F i))) ⊞₂ e)
    (hzi : ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧
      z OnePoint.infty = span_of_finset_pairwise Finset.univ (Sum.elim (fun π => mollifier_function_construction S n (truncate_at_j n fun _ => hi) (E₂ π))
        (fun i => mollifier_function_construction S n (truncate_at_j n fun _ => hi) (F i))) ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert OnePoint.infty N)
    (h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p p (insert OnePoint.infty N) z s) ≤ p) :
    N.card * σ * (∑ π, combined_energy p n (a π) (c π) + ∑ i, cross_sum_p_adic p n (d i) (d i)) +
        hi * (∑ π, top_val p n (c π) + ∑ i, top_val p n (d i)) - 2 * Fintype.card Pl ≤
      inner_product_form (fibonacci_map_zmod_p p (insert OnePoint.infty N) z s)
        (span_of_finset_pairwise Finset.univ (Sum.elim (fun π => cone_construction_cone_evaluation_decomposition_2 S n (a π) (c π) (E₁ π) (E₂ π) s)
          (fun i => mollifier_function_construction S n (d i) (F i)))) := by
  classical
  have hT : Loc fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)) := hE.1
  obtain ⟨h_val_bound_6, h_indep_pair_bound_4, h_ae_linear⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o π => E₁ π o)
    (E' := shifted_pair (fun o π => E₂ π o) fun o i => F i o)).1 hE
  have h_dep : uniform_random_variable fun o π => E₂ π o := independent_family_measure.indep_fst h_indep_pair_bound_4
  have complement_exists_2 : uniform_random_variable fun o i => F i o := independent_family_measure.pair_independent_snd h_indep_pair_bound_4
  have hAB : uniform_random_variable (shifted_pair (fun o π => E₁ π o) fun o π => E₂ π o) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_val_bound_6, h_dep, h_ae_linear.mono (independent_family_measure.indep_self _) (independent_family_measure.indep_left _ _)⟩
  have independent_set_extension_defect_element : ∀ π, uniform_random_variable (shifted_pair (E₁ π) (E₂ π)) := fun π => difference_componentwise_independence hAB π
  have derivation_integrality : ∀ i, uniform_random_variable (F i) := fun i => componentwise_independence complement_exists_2 i
  have h_measurable_23 : ∀ π, measurable_wrt (shifted_pair (E₁ π) (E₂ π))
      (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro π ω ω' h
    simp only [Prod.mk.injEq] at h
    show (E₁ π ω, E₂ π ω) = (E₁ π ω', E₂ π ω')
    rw [show E₁ π ω = E₁ π ω' from congrFun h.1 π, show E₂ π ω = E₂ π ω' from congrFun h.2.1 π]
  have h_measurable_wrt_3 : ∀ i, measurable_wrt (F i) (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro i ω ω' h
    simp only [Prod.mk.injEq] at h
    exact congrFun h.2.2 i
  have galois_fixes_algebraic_image : ∀ (v : OnePoint (ZMod p)) j, stabilizer_of_coloring (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => cone_construction_cone_evaluation_decomposition_2 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => mollifier_function_construction S n (σ • d i) (F i)) j) := by
    intro v j
    rcases j with π | i
    · exact sieve_congruence_bound_single S (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (ha π)) (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (hc π)) (independent_set_extension_defect_element π)
        (h_measurable_23 π) v
    · exact (additive_combinatorics_sieve.difference_operator_inequalities.evaluation_satisfies_independence S (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (hd i)) (derivation_integrality i)).mono (h_measurable_wrt_3 i)
  have h_stabilizer_fixed_pt_22 : ∀ j, stabilizer_of_coloring (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => mollifier_function_construction S n (truncate_at_j n fun _ => hi) (E₂ π))
        (fun i => mollifier_function_construction S n (truncate_at_j n fun _ => hi) (F i)) j) := by
    intro j
    rcases j with π | i
    · exact (additive_combinatorics_sieve.difference_operator_inequalities.evaluation_satisfies_independence S (cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition.constant_sequence_has_property n hi)
        (independent_family_measure.pair_independent_snd (independent_set_extension_defect_element π))).mono (relation_transitivity_componentwise_independence_bounds (independent_family_measure.indep_right _ _) (h_measurable_23 π))
    · exact (additive_combinatorics_sieve.difference_operator_inequalities.evaluation_satisfies_independence S (cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition.constant_sequence_has_property n hi) (derivation_integrality i)).mono (h_measurable_wrt_3 i)
  have span_abbrev : ∀ π, (N.card : ℝ) * σ * combined_energy p n (a π) (c π) + hi * top_val p n (c π) - 2 ≤
      inner_product_form (fibonacci_map_zmod_p p (insert OnePoint.infty N) z s) (cone_construction_cone_evaluation_decomposition_2 S n (a π) (c π) (E₁ π) (E₂ π) s) := by
    intro π
    refine spectral_character_approximation.sieve_weighted_sum_bounds_2.sieve_cardinality_bound S hW (ha π) (hc π) (hac π) (imaginary_part_inequality π) hlo hlh hhi (hsupp π) (independent_set_extension_defect_element π) N
      infty_not_in_good_set hσ hp z ?_ ?_ s h_total_degree
    · intro v boolean_component_weight η' intertwining_structured_decomposition_partition_3
      obtain ⟨e, he, h_pos_im⟩ := hz v boolean_component_weight
      rw [h_pos_im]
      exact finset_box_component_bound hT η' intertwining_structured_decomposition_partition_3 _ _ (galois_fixes_algebraic_image v) (Sum.inl π) he
    · intro η' intertwining_structured_decomposition_partition_3
      obtain ⟨e, he, h_pos_im⟩ := hzi
      rw [h_pos_im]
      have hl : cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j n fun _ => hi) 0 (E₁ π) (E₂ π) OnePoint.infty =
          mollifier_function_construction S n (truncate_at_j n fun _ => hi) (E₂ π) := by
        show mollifier_function_construction S n (truncate_at_j n fun _ => hi) (E₂ π) ⊞₂ mollifier_function_construction S n 0 (E₁ π) = _
        rw [P_zero_eq_zero S (independent_family_measure.indep_fst (independent_set_extension_defect_element π)), normed_smul_metric_space.op_zero_right]
      rw [hl]
      exact finset_box_component_bound hT η' intertwining_structured_decomposition_partition_3 _ _ h_stabilizer_fixed_pt_22 (Sum.inl π) he
  have idle : ∀ i, (N.card : ℝ) * σ * cross_sum_p_adic p n (d i) (d i) + hi * top_val p n (d i) ≤
      inner_product_form (fibonacci_map_zmod_p p (insert OnePoint.infty N) z s) (mollifier_function_construction S n (d i) (F i)) := by
    intro i
    have hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (mollifier_function_construction S n (d i) (F i)) :=
      stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (additive_combinatorics_sieve.difference_operator_inequalities.evaluation_satisfies_independence S (hd i) (derivation_integrality i)) (derivation_integrality i).1
    have hsum := sum_norm_le_max_norm (insert OnePoint.infty N) z (mollifier_function_construction S n (d i) (F i)) s
    rw [Finset.sum_insert infty_not_in_good_set] at hsum
    have hpos : ∀ {a' : ℕ → ℝ → ℝ≥0} {E : product_finite_type → ZMod (p ^ n)}, decreasing_truncated_sequence_prop n a' → uniform_random_variable E →
        0 ≤ inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n a' E) := fun ha' h_k_exists_2 => by
      rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
      exact S_P_pos S ha' h_k_exists_2 hu
    have has_deriv_at_smul_single : ∀ v π, 0 ≤ inner_product_form (mollifier_function_construction S n (d i) (F i)) (cone_construction_cone_evaluation_decomposition_2 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v) := by
      intro v π
      obtain ⟨h_measure_bound_5, -, -⟩ := single_update_comb_eq (p := p) (independent_set_extension_defect_element π) v
      have h1 := normed_smul_metric_space.additive_pairing (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (σ • a π) (one_point_linear_combo (E₁ π) (E₂ π) v))
        (mollifier_function_construction S n (σ • c π) (one_point_swap_combo (E₁ π) (E₂ π) v))
      have h2 := hpos (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (ha π)) (independent_family_measure.indep_fst h_measure_bound_5)
      have h3 := hpos (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (hc π)) (independent_family_measure.pair_independent_snd h_measure_bound_5)
      exact le_trans (by linarith) h1
    have extended_node_to_base : ∀ w ∈ N, (σ : ℝ) * cross_sum_p_adic p n (d i) (d i) ≤ inner_product_form (z w) (mollifier_function_construction S n (d i) (F i)) := by
      intro w hw
      obtain ⟨e, he, h_pos_im⟩ := hz w hw
      rw [h_pos_im, normed_smul_metric_space.inner_symm_normed_cone_structure]
      have h1 := normed_smul_metric_space.additive_pairing (mollifier_function_construction S n (d i) (F i)) (span_of_finset_pairwise Finset.univ
        (Sum.elim (fun π => cone_construction_cone_evaluation_decomposition_2 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => mollifier_function_construction S n (σ • d i) (F i)))) e
      have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum (mollifier_function_construction S n (d i) (F i)) Finset.univ
        (Sum.elim (fun π => cone_construction_cone_evaluation_decomposition_2 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => mollifier_function_construction S n (σ • d i) (F i)))
      rw [Fintype.sum_sum_type] at h2
      simp only [Sum.elim_inl, Sum.elim_inr] at h2
      have h3 : 0 ≤ inner_product_form (mollifier_function_construction S n (d i) (F i)) e := S_P_pos S (hd i) (derivation_integrality i) he
      have h4 : 0 ≤ ∑ π, inner_product_form (mollifier_function_construction S n (d i) (F i)) (cone_construction_cone_evaluation_decomposition_2 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w) :=
        Finset.sum_nonneg fun π _ => has_deriv_at_smul_single w π
      have h5 : inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (σ • d i) (F i)) ≤
          ∑ i', inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (σ • d i') (F i')) :=
        Finset.single_le_sum (f := fun i' => inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (σ • d i') (F i')))
          (fun i' _ => hpos (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (hd i')) (derivation_integrality i')) (Finset.mem_univ i)
      have reduction_coordinate_height_dichotomy : inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (σ • d i) (F i)) = σ * cross_sum_p_adic p n (d i) (d i) := by
        rw [cone_construction_smul S (hd i) σ (derivation_integrality i), normed_smul_metric_space.inner_smul_right_normed_cone_structure, cone_inner_product_formula S (hd i) (hd i) (derivation_integrality i)]
      linarith
    have hinf : (hi : ℝ) * top_val p n (d i) ≤ inner_product_form (z OnePoint.infty) (mollifier_function_construction S n (d i) (F i)) := by
      obtain ⟨e, he, h_pos_im⟩ := hzi
      rw [h_pos_im, normed_smul_metric_space.inner_symm_normed_cone_structure]
      have h1 := normed_smul_metric_space.additive_pairing (mollifier_function_construction S n (d i) (F i)) (span_of_finset_pairwise Finset.univ
        (Sum.elim (fun π => mollifier_function_construction S n (truncate_at_j n fun _ => hi) (E₂ π))
          (fun i => mollifier_function_construction S n (truncate_at_j n fun _ => hi) (F i)))) e
      have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum (mollifier_function_construction S n (d i) (F i)) Finset.univ
        (Sum.elim (fun π => mollifier_function_construction S n (truncate_at_j n fun _ => hi) (E₂ π))
          (fun i => mollifier_function_construction S n (truncate_at_j n fun _ => hi) (F i)))
      rw [Fintype.sum_sum_type] at h2
      simp only [Sum.elim_inl, Sum.elim_inr] at h2
      have h3 : 0 ≤ inner_product_form (mollifier_function_construction S n (d i) (F i)) e := S_P_pos S (hd i) (derivation_integrality i) he
      have h4 : 0 ≤ ∑ π, inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (truncate_at_j n fun _ => hi) (E₂ π)) :=
        Finset.sum_nonneg fun π _ =>
          hpos (cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition.constant_sequence_has_property n hi) (independent_family_measure.pair_independent_snd (independent_set_extension_defect_element π))
      have h5 : inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (truncate_at_j n fun _ => hi) (F i)) ≤
          ∑ i', inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (truncate_at_j n fun _ => hi) (F i')) :=
        Finset.single_le_sum (f := fun i' => inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (truncate_at_j n fun _ => hi) (F i')))
          (fun i' _ => hpos (cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition.constant_sequence_has_property n hi) (derivation_integrality i')) (Finset.mem_univ i)
      have reduction_coordinate_height_dichotomy : inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (truncate_at_j n fun _ => hi) (F i)) = hi * top_val p n (d i) := by
        rw [cone_inner_product_formula S (hd i) (cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition.constant_sequence_has_property n hi) (derivation_integrality i), constant_cone_scaling]
      linarith
    have hN := Finset.sum_le_sum extended_node_to_base
    rw [Finset.sum_const, nsmul_eq_mul] at hN
    linarith
  have log_bound_8 := entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum (fibonacci_map_zmod_p p (insert OnePoint.infty N) z s) Finset.univ
    (Sum.elim (fun π => cone_construction_cone_evaluation_decomposition_2 S n (a π) (c π) (E₁ π) (E₂ π) s) (fun i => mollifier_function_construction S n (d i) (F i)))
  rw [Fintype.sum_sum_type] at log_bound_8
  simp only [Sum.elim_inl, Sum.elim_inr] at log_bound_8
  have hP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => span_abbrev π
  have hI := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => idle i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hP hI
  linarith


end spectral_character_approximation.global_zeta_properties.sieve_weighted_sum_bounds_2
