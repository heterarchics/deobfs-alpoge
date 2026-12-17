module
public import Proofs.height_sieve_scaling
public import Proofs.sieve_weighted_sum_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.box_sieve_component_bounds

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

open Classical in
private theorem sieve_lower_bound_single (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∀ η' : linear_recurrence_and_polynomial_bounds p W.M, (∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η') →
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (cone_construction_cone_evaluation_decomposition_2 S n (σ • a) (σ • c) E₁ E₂ v) η' ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v) η')
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∀ η' : linear_recurrence_and_polynomial_bounds p W.M, (∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η') →
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (v₀ : OnePoint (ZMod p)))
          (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j n fun _ => lo) 0 E₁ E₂ (v₀ : OnePoint (ZMod p))) η' ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (v₀ : OnePoint (ZMod p))) (z v₀) η')
    (s : OnePoint (ZMod p))
    (h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * combined_energy p n a c - integral_correction_term p n a c + lo * top_val p n a - 2 ≤
      inner_product_form (fibonacci_map_zmod_p p (insert (v₀ : OnePoint (ZMod p)) N) z s) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : cone_construction_cone_evaluation_decomposition_2 S 0 a c E₁ E₂ s = 0 := by
      unfold cone_construction_cone_evaluation_decomposition_2 approximation_step_frobenius_approximation_convergence
      rw [additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.cone_sum_zero_at_zero, additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties.cone_sum_zero_at_zero, op_zero_right]
    rw [hl]
    simp [combined_energy, integral_correction_term, cross_sum_p_adic, additive_combinatorics_sieve.Cone.top_val]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨alg_hom_rename, index_bound⟩ : ∃ alg_hom_rename : OnePoint (ZMod p) → Fin 3,
        ∀ v, alg_hom_rename v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 := ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∀ η' : linear_recurrence_and_polynomial_bounds p W.M,
        (∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η') →
        martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (cone_construction_cone_evaluation_decomposition_2 S n (spectral_character_approximation.global_zeta_properties.cone_pairing_integrals.three_cone_family n σ lo hi a (alg_hom_rename v))
          (spectral_character_approximation.global_zeta_properties.cone_pairing_integrals.single_cone_family σ c (alg_hom_rename v)) E₁ E₂ v) η' ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p v) (z v) η' := by
      intro v boolean_component_weight
      rcases Finset.mem_insert.1 boolean_component_weight with rfl | h_weight_cond
      · rw [index_bound, if_pos rfl]
        exact hz₀
      · have kernel_nonzero_2 : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ h_weight_cond)
        rw [index_bound, if_neg kernel_nonzero_2]
        exact hz v h_weight_cond
    have h := spectral_character_approximation.sieve_weighted_sum_bounds_2.sieve_weighted_sum_bound S hW ha hc hac imaginary_part_inequality hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) alg_hom_rename hp' z hz' s h_total_degree
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, spectral_character_approximation.global_zeta_properties.cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c (alg_hom_rename v) =
        ∑ _v ∈ N, spectral_character_approximation.global_zeta_properties.cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_weight_cond => by
        rw [index_bound, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ h_weight_cond))]
    have h0 : spectral_character_approximation.global_zeta_properties.cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c 0 = σ * combined_energy p n a c := rfl
    have h1 : spectral_character_approximation.global_zeta_properties.cone_pairing_integrals.three_term_weighted_sum p n σ lo hi a c (alg_hom_rename (v₀ : OnePoint (ZMod p))) =
        lo * top_val p n a := by
      rw [index_bound, if_pos rfl]
      rfl
    have h2 : ∑ m ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ((a m μ : ℝ) - c m μ) * μ ∂inverse_measure_on_Ico p = integral_correction_term p n a c := rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1, h2] at h
    linarith

open Classical in
theorem sieve_lower_bound_multi (hW : prime_interval_and_condition_prop) {Pl h_pl_type : Type} [Fintype Pl] [Fintype h_pl_type]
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
    (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e ∧
      z v₀ = span_of_finset_pairwise Finset.univ (fun π => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j n fun _ => lo) 0 (E₁ π) (E₂ π) v₀) ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * (∑ π, combined_energy p n (a π) (c π) + ∑ i, cross_sum_p_adic p n (d i) (d i)) - ∑ π, integral_correction_term p n (a π) (c π) +
        lo * ∑ π, top_val p n (a π) - 2 * Fintype.card Pl ≤
      inner_product_form (fibonacci_map_zmod_p p (insert (v₀ : OnePoint (ZMod p)) N) z s)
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
  have norm_nonneg_z : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have hbl : decreasing_truncated_sequence_prop n (truncate_at_j n fun _ => lo) := cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition.constant_sequence_has_property n lo
  have galois_fixes_algebraic_image : ∀ (v : OnePoint (ZMod p)) j, stabilizer_of_coloring (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => cone_construction_cone_evaluation_decomposition_2 S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => mollifier_function_construction S n (σ • d i) (F i)) j) := by
    intro v j
    rcases j with π | i
    · exact sieve_congruence_bound_single S (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (ha π)) (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (hc π)) (independent_set_extension_defect_element π)
        (h_measurable_23 π) v
    · exact (additive_combinatorics_sieve.difference_operator_inequalities.evaluation_satisfies_independence S (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (hd i)) (derivation_integrality i)).mono (h_measurable_wrt_3 i)
  have automorphism_fixes_i_psi : ∀ π, stabilizer_of_coloring (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
    fun π => sieve_congruence_bound_single S hbl norm_nonneg_z (independent_set_extension_defect_element π) (h_measurable_23 π) _
  have span_abbrev : ∀ π, (N.card : ℝ) * σ * combined_energy p n (a π) (c π) - integral_correction_term p n (a π) (c π) +
      lo * top_val p n (a π) - 2 ≤
      inner_product_form (fibonacci_map_zmod_p p (insert (v₀ : OnePoint (ZMod p)) N) z s) (cone_construction_cone_evaluation_decomposition_2 S n (a π) (c π) (E₁ π) (E₂ π) s) := by
    intro π
    refine sieve_lower_bound_single S hW (ha π) (hc π) (hac π) (imaginary_part_inequality π) hlo hlh hhi (hsupp π) (independent_set_extension_defect_element π) N
      hσ hp z ?_ v₀ hv₀ ?_ s h_total_degree
    · intro v boolean_component_weight η' intertwining_structured_decomposition_partition_3
      obtain ⟨e, he, h_pos_im⟩ := hz v boolean_component_weight
      rw [h_pos_im]
      exact finset_box_component_bound hT η' intertwining_structured_decomposition_partition_3 _ _ (galois_fixes_algebraic_image v) (Sum.inl π) he
    · intro η' intertwining_structured_decomposition_partition_3
      obtain ⟨e, he, h_pos_im⟩ := hz₀
      rw [h_pos_im]
      exact finset_box_component_bound hT η' intertwining_structured_decomposition_partition_3 _ _ automorphism_fixes_i_psi π he
  have idle : ∀ i, (N.card : ℝ) * σ * cross_sum_p_adic p n (d i) (d i) ≤
      inner_product_form (fibonacci_map_zmod_p p (insert (v₀ : OnePoint (ZMod p)) N) z s) (mollifier_function_construction S n (d i) (F i)) := by
    intro i
    have hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (mollifier_function_construction S n (d i) (F i)) :=
      stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (additive_combinatorics_sieve.difference_operator_inequalities.evaluation_satisfies_independence S (hd i) (derivation_integrality i)) (derivation_integrality i).1
    have hsum := sum_norm_le_max_norm (insert (v₀ : OnePoint (ZMod p)) N) z (mollifier_function_construction S n (d i) (F i)) s
    rw [Finset.sum_insert hv₀] at hsum
    have hpos : ∀ {a' : ℕ → ℝ → ℝ≥0} {E : product_finite_type → ZMod (p ^ n)}, decreasing_truncated_sequence_prop n a' → uniform_random_variable E →
        0 ≤ inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n a' E) := fun ha' h_k_exists_2 => by
      rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
      exact S_P_pos S ha' h_k_exists_2 hu
    have has_deriv_at_smul_single : ∀ {a' c' : ℕ → ℝ → ℝ≥0}, decreasing_truncated_sequence_prop n a' → decreasing_truncated_sequence_prop n c' → ∀ v π,
        0 ≤ inner_product_form (mollifier_function_construction S n (d i) (F i)) (cone_construction_cone_evaluation_decomposition_2 S n a' c' (E₁ π) (E₂ π) v) := by
      intro a' c' ha' hc' v π
      obtain ⟨h_measure_bound_5, -, -⟩ := single_update_comb_eq (p := p) (independent_set_extension_defect_element π) v
      have h1 := normed_smul_metric_space.additive_pairing (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n a' (one_point_linear_combo (E₁ π) (E₂ π) v))
        (mollifier_function_construction S n c' (one_point_swap_combo (E₁ π) (E₂ π) v))
      have h2 := hpos ha' (independent_family_measure.indep_fst h_measure_bound_5)
      have h3 := hpos hc' (independent_family_measure.pair_independent_snd h_measure_bound_5)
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
        Finset.sum_nonneg fun π _ =>
          has_deriv_at_smul_single (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (ha π)) (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (hc π)) w π
      have h5 : inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (σ • d i) (F i)) ≤
          ∑ i', inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (σ • d i') (F i')) :=
        Finset.single_le_sum (f := fun i' => inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (σ • d i') (F i')))
          (fun i' _ => hpos (additive_combinatorics_sieve.difference_operator_inequalities.smul_zmod_shear_convolutions σ (hd i')) (derivation_integrality i')) (Finset.mem_univ i)
      have reduction_coordinate_height_dichotomy : inner_product_form (mollifier_function_construction S n (d i) (F i)) (mollifier_function_construction S n (σ • d i) (F i)) = σ * cross_sum_p_adic p n (d i) (d i) := by
        rw [cone_construction_smul S (hd i) σ (derivation_integrality i), normed_smul_metric_space.inner_smul_right_normed_cone_structure, cone_inner_product_formula S (hd i) (hd i) (derivation_integrality i)]
      linarith
    have group_morphism_eq_of_hom_eq : 0 ≤ inner_product_form (z v₀) (mollifier_function_construction S n (d i) (F i)) := by
      obtain ⟨e, he, h_pos_im⟩ := hz₀
      rw [h_pos_im, normed_smul_metric_space.inner_symm_normed_cone_structure]
      have h1 := normed_smul_metric_space.additive_pairing (mollifier_function_construction S n (d i) (F i)) (span_of_finset_pairwise Finset.univ
        (fun π => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))) e
      have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum (mollifier_function_construction S n (d i) (F i)) Finset.univ
        (fun π => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p)))
      have h3 : 0 ≤ inner_product_form (mollifier_function_construction S n (d i) (F i)) e := S_P_pos S (hd i) (derivation_integrality i) he
      have h4 : 0 ≤ ∑ π, inner_product_form (mollifier_function_construction S n (d i) (F i))
          (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j n fun _ => lo) 0 (E₁ π) (E₂ π) (v₀ : OnePoint (ZMod p))) :=
        Finset.sum_nonneg fun π _ => has_deriv_at_smul_single hbl norm_nonneg_z _ π
      linarith
    have hN := Finset.sum_le_sum extended_node_to_base
    rw [Finset.sum_const, nsmul_eq_mul] at hN
    linarith
  have log_bound_8 := entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum (fibonacci_map_zmod_p p (insert (v₀ : OnePoint (ZMod p)) N) z s) Finset.univ
    (Sum.elim (fun π => cone_construction_cone_evaluation_decomposition_2 S n (a π) (c π) (E₁ π) (E₂ π) s) (fun i => mollifier_function_construction S n (d i) (F i)))
  rw [Fintype.sum_sum_type] at log_bound_8
  simp only [Sum.elim_inl, Sum.elim_inr] at log_bound_8
  have hP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => span_abbrev π
  have hI := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => idle i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hP hI
  linarith

end spectral_character_approximation.global_zeta_properties.box_sieve_component_bounds
