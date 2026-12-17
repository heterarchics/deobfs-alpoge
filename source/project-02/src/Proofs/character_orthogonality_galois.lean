module

public import Proofs.character_orthogonality_span
import Proofs.fiber_function_shift

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {g g' : transfer_structure_congruence p j} {d : ℕ} {β β' : ℕ →₀ ℝ} {u u' : W.M.F}

theorem characterization_of_character_orthogonality_independence : approximation_condition_probabilistic_independence_bounds d g β u ↔ independent_of_shifted p j u ∧
    normed_smul_metric_space.sieve_parameter_conditions (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) even_embedding d))) (indexed_module_construction W (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) u ∧
    ∀ σ, renaming_split_condition (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ V_sum W odd_embedding g β) = u ⊞₂ V_sum W odd_embedding g β := by
  simp only [approximation_condition_probabilistic_independence_bounds, iff_renaming_split_condition]
  exact and_congr_right fun _ => and_congr_left' ((measure_outer_measure_finset_relation _).step_decomposition_iff u)

theorem exists_index_avoiding_support {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, independent_of_shifted p j (z i)) :
    ∃ I, (∀ i ∈ s, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (z i)) ∧ ∀ l, index_shift_fn (p ^ (j + 1)) (odd_embedding l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩

omit [Fact p.Prime] in
theorem eventually_support_and_condition (g : transfer_structure_congruence p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, eventually_stabilizing_equiv.is_rational_over g d ∧ β.support ⊆ Finset.range d :=
  (eventually_stabilizing_equiv.stabilized_up_to_eventually g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))

theorem multiplicative_compatibility (hg : eventually_stabilizing_equiv.is_rational_over g d) (hβ : β.support ⊆ Finset.range d) (hg' : eventually_stabilizing_equiv.is_rational_over g' d) (hu : approximation_condition_probabilistic_independence_bounds d g β u) :
    approximation_condition_probabilistic_independence_bounds d (g' * g) β (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := characterization_of_character_orthogonality_independence.1 hu
  have reindex_chain := renaming_hom_respects_renaming even_embedding (prime_at_least_two p j) hg'
  refine characterization_of_character_orthogonality_independence.2 ⟨⟨I ∪ variable_set_upto_n _ even_embedding d, (on.mono Finset.subset_union_left).renaming
    (reindex_chain.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (not_in d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [normed_smul_metric_space.sieve_parameter_conditions, ← smul_invariant_pairing (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g'), ← smul_invariant_pairing (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g') u, (renaming_invariance_of_fixed_sets reindex_chain).1, (renaming_invariance_of_fixed_sets reindex_chain).2] at par
  · have both : valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g' • u ⊞₂ V_sum W odd_embedding (g' * g) β =
        (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g' * valuation_subring_ring_hom_quadratic_adjoin_valuation _ odd_embedding g') • (u ⊞₂ V_sum W odd_embedding g β) := by
      have supp : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) odd_embedding d) (V_sum W odd_embedding (g' * g) β) := equivariant_action_compatibility (W := W) g' ▸
        (support_bounded_image_in_ideal hg hβ).renaming (renaming_hom_respects_renaming odd_embedding (prime_at_least_two p j) hg')
      rw [smul_add_2, mul_smul, mul_smul, group_action_fixes_avoiding_element on off, equivariant_action_compatibility, supp _ _ reindex_chain (disjoint_character_orthogonality_independence_3 d d).symm]
    rw [both, ← mul_smul, hσ.inclusion_commutes (prime_at_least_two p j) hg', mul_smul, fix σ hσ]

variable [W.IsDense]
theorem membership_in_module (h : independent_of_shifted p j u) (g : transfer_structure_congruence p j) : u ∈ common_fixed_set W odd_embedding g :=
  let ⟨_, on, off⟩ := h
  disjoint_ideal_membership on off g
theorem galois_action_on_disjoint {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u) (hd : Disjoint J I) :
    normed_smul_metric_space.sieve_parameter_conditions (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) (indexed_module_construction W J) u :=
  ((measure_outer_measure_finset_relation J).step_decomposition_iff u).1 fun t => pred_implies_mem_range (h.sqrt_2 hd t)
theorem invariant_element_membership (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) even_embedding d) u)
    (fix : ∀ σ, renaming_split_condition (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ V_sum W odd_embedding g β) = u ⊞₂ V_sum W odd_embedding g β) :
    approximation_condition_probabilistic_independence_bounds d g β u :=
  characterization_of_character_orthogonality_independence.2 ⟨⟨_, h, not_in d⟩, ((measure_outer_measure_finset_relation _).step_decomposition_iff u).1 h.step_bound_transfer, fix⟩

theorem valuation_upper_bound_character_orthogonality_independence {x : modular_function_space W (j + 1)} {m : ℝ} (hx : existence_data_structure x m) (hg : eventually_stabilizing_equiv.is_rational_over g d) (hβ : β.support ⊆ Finset.range d)
    (hu : approximation_condition_probabilistic_independence_bounds d g β u) : inner_product_form (V even_embedding x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := characterization_of_character_orthogonality_independence.1 hu
  obtain ⟨σ, hσ⟩ := exists_renaming_split_condition (prime_at_least_two p j) (Finset.range d)
  have level := general_finsupp_image_decomposition (W := W) odd_embedding g β
  have eval_with_bound := disjoint_ideal_membership on off g
  have unit_generator_divisibility : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n _ even_embedding d) (V even_embedding x 1 (Finset.range d)) := V_unit_generator_range hx hg ▸ V_satisfies_divisibility_condition hx.Z_equiv.eqv hg
  have disjoint_stabilizer_independence : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n _ odd_embedding d) (V odd_embedding x g (Finset.range d)) := V_satisfies_divisibility_condition hx.Z_equiv.eqv hg
  have h_support_in_ideal := support_bounded_image_in_ideal (W := W) (ι := odd_embedding) hg hβ
  have h₁ : inner_product_form (V even_embedding x 1 (Finset.range d)) u = inner_product_form (σ • V even_embedding x 1 (Finset.range d)) (u ⊞₂ V_sum W odd_embedding g β) := by
    rw [← fix σ hσ, smul_invariant_pairing, level.inner_add_le_right eval_with_bound (disjoint_ideal_membership unit_generator_divisibility (not_in d) g),
      inner_prod_disjoint_supports (disjoint_character_orthogonality_independence_3 d d) (V_has_property hx.Z_equiv) unit_generator_divisibility h_support_in_ideal, add_zero]
  have h₂ := inner_add_le_right (u ⊞₂ V_sum W odd_embedding g β) (σ • V even_embedding x 1 (Finset.range d)) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (j + 1)) even_embedding d)))
  rw [scalar_mult_V_convolution_identity hx hσ, V_unit_generator_range (ι := odd_embedding) hx hg, normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right (measure_outer_measure_finset_relation _) (galois_action_on_disjoint disjoint_stabilizer_independence (disjoint_character_orthogonality_independence_3 d d))
    (par.box (measure_outer_measure_finset_relation _) (galois_action_on_disjoint h_support_in_ideal (disjoint_character_orthogonality_independence_3 d d)))] at h₂
  have h₃ : inner_product_form (V odd_embedding x g (Finset.range d)) (u ⊞₂ V_sum W odd_embedding g β) = (β.sum fun _ b => b) * m := by
    rw [level.inner_add_le_right eval_with_bound (V_in_family hx.Z_equiv.eqv), inner_prod_disjoint_supports (disjoint_supports_for_distinct_embeddings off d).symm (V_has_property hx.Z_equiv) disjoint_stabilizer_independence on, zero_add,
      V_finsupp_evaluation hx hβ]
  rw [h₁, ← h₃, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (V odd_embedding x g _)]
  linarith

theorem additive_compatibility (hu : approximation_condition_probabilistic_independence_bounds d g β u) (hu' : approximation_condition_probabilistic_independence_bounds d g β' u') : approximation_condition_probabilistic_independence_bounds d g (β + β') (u ⊞₂ u') := by
  obtain ⟨off, par, fix⟩ := characterization_of_character_orthogonality_independence.1 hu
  obtain ⟨character_orthogonality_2, par', fix'⟩ := characterization_of_character_orthogonality_independence.1 hu'
  refine characterization_of_character_orthogonality_independence.2 ⟨?_, par.box (measure_outer_measure_finset_relation _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', h_valid_index, hI'⟩ := character_orthogonality_2
    exact ⟨I ∪ I', (indexed_set_nonempty_closed _).1.box _ (on.mono Finset.subset_union_left) _ (h_valid_index.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [map_additive_character_orthogonality_independence, ← (general_finsupp_image_decomposition odd_embedding g β).shift_rearrange common_fixed_set_nonempty (general_finsupp_image_decomposition odd_embedding g β') (membership_in_module off g)
      (membership_in_module character_orthogonality_2 g), smul_add_2, fix σ hσ, fix' σ hσ]

theorem scalar_compatibility_character_orthogonality_independence (hu : approximation_condition_probabilistic_independence_bounds d g β u) (c : ℝ≥0) : approximation_condition_probabilistic_independence_bounds d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := characterization_of_character_orthogonality_independence.1 hu
  refine characterization_of_character_orthogonality_independence.2 ⟨⟨I, (indexed_set_nonempty_closed I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [map_nonneg_scalar_mul, ← smul_sup_x, smul_comm, fix σ hσ]

theorem finite_sum_preserves_relation_character_orthogonality_independence {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, independent_of_shifted p j (z i)) (hz : ∀ i ≤ N, approximation_condition_probabilistic_independence_bounds d g β (z i)) :
    approximation_condition_probabilistic_independence_bounds d g β (map_stab z N) := by
  have mem := fun (z : ℕ → W.M.F) {𝒦} (h : cone_structure_probabilistic_independence_bounds 𝒦 ∧ IsClosed 𝒦) => (barycenter_inequalities z N).2.2.2 𝒦 (h.1.cone_is_star_convex h.2)
  obtain ⟨I, on, hI⟩ := exists_index_avoiding_support (s := Finset.Iic N) fun i _ => off i
  refine characterization_of_character_orthogonality_independence.2 ⟨⟨I, mem z (indexed_set_nonempty_closed I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (barycenter_inequalities z N).2.2.2 _ (congruence_set_compact (measure_outer_measure_finset_relation _)) fun i hi => (characterization_of_character_orthogonality_independence.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(general_finsupp_image_decomposition odd_embedding g β).signed_support_commutes_iterated fun i => membership_in_module (off i) g]
  exact mem _ (fixed_point_set_nonempty_closed {σ}) (fun i hi _ e => e ▸ (characterization_of_character_orthogonality_independence.1 (hz i hi)).2.2 σ hσ) σ rfl

theorem transformed_finsupp_relation {τ : Type} (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    fiber_data_structure (common_fixed_set W ι g) (V_sum W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * inner_product_form z ((mk_pair_via_embedding ι g l).top W) :=
  (general_finsupp_image_decomposition ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm

theorem finsupp_sum_relation {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ} {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, approximation_condition_probabilistic_independence_bounds d g (β v) (z v)) (s) : approximation_condition_probabilistic_independence_bounds d g (∑ v ∈ C, β v) (map_fiber_function p C z s) := by
  obtain ⟨I, on, hI⟩ := exists_index_avoiding_support fun v frame_derivative_formula => (hz v frame_derivative_formula).1
  refine characterization_of_character_orthogonality_independence.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (sum_add_constant (measure_outer_measure_finset_relation _) fun v frame_derivative_formula => (characterization_of_character_orthogonality_independence.1 (hz v frame_derivative_formula)).2.1).1, fun σ hσ => ?_⟩
  · rw [one_point_group_action_compat]
    exact sum_congr_left fun v frame_derivative_formula => on v frame_derivative_formula a I' ha hd
  · rw [← one_point_shift_additivity common_fixed_set_nonempty (fun v frame_derivative_formula => disjoint_ideal_membership (on v frame_derivative_formula) hI g) (fun v => general_finsupp_image_decomposition odd_embedding g (β v))
      (transformed_finsupp_relation odd_embedding g C β), one_point_group_action_compat]
    exact sum_congr_left fun v frame_derivative_formula => (characterization_of_character_orthogonality_independence.1 (hz v frame_derivative_formula)).2.2 σ hσ

theorem zero_satisfies_relation_character_orthogonality_independence (h : independent_of_all p j u) : approximation_condition_probabilistic_independence_bounds d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine characterization_of_character_orthogonality_independence.2 ⟨⟨I, on, fun l => off _⟩, galois_action_on_disjoint on (disjoint_supports_for_distinct_embeddings (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [map_zero_is_zero_character_orthogonality_independence, infop_zero_right]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := both_mem_iff.1 hn <;> exact off _

theorem single_finsupp_bound (hg : eventually_stabilizing_equiv.is_rational_over g d) {i : ℕ} (hi : i < d) {x : modular_function_space W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • kernel_quotient_path_construction W E) : approximation_condition_probabilistic_independence_bounds d g (Finsupp.single i ϱ) (x (lifted_char_poly_eval even_embedding g i)) := by
  have h_finite_vars := eval_depends_on_finite_vars even_embedding (hg.2 i hi)
  have pair_AD_satisfies : uniform_random_variable (prod_mk_2 (lifted_char_poly_eval even_embedding g i) (lifted_char_poly_eval odd_embedding g i)) := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨single_lifted_eval_independent even_embedding g i, single_lifted_eval_independent odd_embedding g i,
    indep_of_disjoint_supports_probabilistic_independence_bounds h_finite_vars (eval_depends_on_finite_vars odd_embedding (hg.2 i hi)) (disjoint_character_orthogonality_independence_3 d d)⟩
  refine invariant_element_membership ((hx.holds_operator_norm_indicator_properties (single_lifted_eval_independent even_embedding g i)).atom_in_empty_support h_finite_vars) fun σ hσ => ?_
  rw [map_single_nonneg_scalar, smul_add_2, hx _ _ (single_lifted_eval_independent even_embedding g i), smul_comm, group_action_on _ (single_lifted_eval_independent odd_embedding g i).1,
    hσ.renaming_split_additive_on_finsupp (hg.2 i hi), hσ.renaming_split_fixes_second_family (hg.2 i hi)]
  exact hle _ _ pair_AD_satisfies

theorem finsupp_support_bound (hg : eventually_stabilizing_equiv.is_rational_over g d) (hβ : β.support ⊆ Finset.range d) : approximation_condition_probabilistic_independence_bounds d g β (V_sum W even_embedding g β) := by
  have add : ∀ a b, approximation_condition_probabilistic_independence_bounds d g a (V_sum W even_embedding g a) → approximation_condition_probabilistic_independence_bounds d g b (V_sum W even_embedding g b) →
      approximation_condition_probabilistic_independence_bounds d g (a + b) (V_sum W even_embedding g (a + b)) := fun a b ha hb => map_additive_character_orthogonality_independence (W := W) ▸ additive_compatibility ha hb
  have zero : approximation_condition_probabilistic_independence_bounds d g 0 (V_sum W even_embedding g 0) :=
    zero_satisfies_relation_character_orthogonality_independence ⟨∅, fun a _ _ _ => by rw [map_zero_is_zero_character_orthogonality_independence, smul_zero_eq_zero_indexed_family_kernel_2], fun _ => Finset.notMem_empty _⟩
  have pos : ∀ l < d, ∀ c : ℝ≥0, approximation_condition_probabilistic_independence_bounds d g (Finsupp.single l c) (V_sum W even_embedding g (Finsupp.single l c)) := fun l hl c => by
    rw [map_single_nonneg_scalar]
    exact single_finsupp_bound hg hl (x := fun E => c • kernel_quotient_path_construction W E) (fun a E hE => by rw [smul_comm, group_action_on a hE.1]) (le_const_map.smul c)
  have neg : approximation_condition_probabilistic_independence_bounds d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (V_sum W even_embedding g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(map_range_sum_specialization hg).2]
    refine invariant_element_membership (by simpa [partition_block.is_pull_family, partition_block.neg_mem_2, partition_block.identity_basis] using (partition_block.identity_basis _).top_and.2) fun σ hσ => ?_
    rw [(map_range_sum_specialization hg).2, ← outer_measure_additive_disjoint_probabilistic_independence_bounds (disjoint_character_orthogonality_independence_3 d d)]
    exact (renaming_invariance_of_fixed_sets hσ.1).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ l, 0 ≤ β l + c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l (β l + c) +
      (c : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => approximation_condition_probabilistic_independence_bounds d g a (V_sum W even_embedding g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (map_nonneg_scalar_mul (W := W) c ▸ scalar_compatibility_character_orthogonality_independence neg c)

end entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
