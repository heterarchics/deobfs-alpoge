module
public import Proofs.closure_monotone_and_measurable
public import Proofs.modular_form_convolution_2
public import Proofs.cone_defect_measurable
public import Proofs.det_truncation_invariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.measurable_set_closure_properties

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem foldr_measurable_on_special_set (hW : prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : MeasurableSet B)
    (u : ℕ → option_int_type) (l : List ℕ) (hl : l.Nodup) :
    is_nonpositive_on_special_set ((l.map fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil =>
    intro q _
    simp
  | cons k l ih =>
    have hnd := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    refine of_boxsum S hW one_point_weighted_sum_probabilistic_independence_bounds (measurable_set_transform _ hB k)
      ⟨_, u k, cone_scaled_decomposition.from_L_with_set L hB k, construction_measurable_set_closure_properties_3 _ _ _ _ k, rfl⟩ ?_ (ih hnd.2)
    refine foldr_binary_op_zero_or_predicate S _ (fun e => cone_scaled_decomposition.from_L_with_set L hB e) u _ l fun j hj => ?_
    have hjk : j ≠ k := fun h => hnd.1 (h ▸ hj)
    exact predicate_monotone_sets (disjoint_measurable_set_closure_properties _ B hjk).subset_compl_right (construction_measurable_set_closure_properties_3 _ _ _ _ j)

theorem conjunction_measurable_set_closure_properties (hW : prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : MeasurableSet B)
    (s : option_int_type) (u : ℕ → option_int_type) : is_nonpositive_on_special_set (mf_triple_convolution S L B Z s u) ∧ stabilizer_of_coloring Z (mf_triple_convolution S L B Z s u) := by
  have h_nonpos_special_set : is_nonpositive_on_special_set (span_of_finset_pairwise (odd_range_filter L.a L.lo) fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) :=
    foldr_measurable_on_special_set S hW one_point_weighted_sum_probabilistic_independence_bounds L hB u (odd_range_filter (L.a : ℝ) L.lo).toList (Finset.nodup_toList _)
  have h_intro_33 : ∀ J : Set ℝ, (∀ e ∈ odd_range_filter (L.a : ℝ) L.lo, exceptional_mu_set L.a B e ⊆ J) →
      (span_of_finset_pairwise (odd_range_filter L.a L.lo) fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) = 0 ∨
        modal_closure_inductive (solution_set_definition S n Z J) (span_of_finset_pairwise (odd_range_filter L.a L.lo) fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) :=
    fun J left_kernel_of_one_minus_eps => foldr_binary_op_zero_or_predicate S _ (fun e => cone_scaled_decomposition.from_L_with_set L hB e) u J (odd_range_filter (L.a : ℝ) L.lo).toList fun e he =>
      predicate_monotone_sets (left_kernel_of_one_minus_eps e (Finset.mem_toList.1 he)) (construction_measurable_set_closure_properties_3 _ _ _ _ e)
  have h_transform_set : ∀ e ∈ odd_range_filter (L.a : ℝ) L.lo, exceptional_mu_set L.a B e ⊆ (complement_union_sets L.a L.lo B)ᶜ := fun e he μ hμ => by
    simp only [complement_union_sets, compl_compl]
    exact Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨e, he, hμ⟩)
  have h_sigma_9 : large_mu_set (L.a : ℝ) ⊆ (complement_union_sets L.a L.lo B)ᶜ := fun μ hμ => by
    simp only [complement_union_sets, compl_compl]
    exact Set.mem_union_left _ hμ
  have hhi : cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s ∈ solution_set_definition S n Z (large_mu_set L.a) :=
    ⟨_, s, cone_scaled_decomposition.from_L L, construction_measurable_set_closure_properties_2 _ _ _, rfl⟩
  have hcst : cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s ∈ solution_set_definition S n Z (complement_union_sets L.a L.lo B) :=
    ⟨_, s, cone_scaled_decomposition.measurable_set_measure_bound L hB, auxiliary_measure_equality _ _ _ _ _, rfl⟩
  have h1 := of_boxsum S hW one_point_weighted_sum_probabilistic_independence_bounds (is_measurable_cone_foldr_summability_2 _) hhi
    (h_intro_33 _ fun e _ μ hμ => hμ.1.2) h_nonpos_special_set
  have hy : modal_closure_inductive (solution_set_definition S n Z (complement_union_sets L.a L.lo B)ᶜ) (cone_family_by_option_int S n (tensor_entry_construction r L.a L.b L.c) Z s ⊞₂
      span_of_finset_pairwise (odd_range_filter L.a L.lo) fun e => cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) Z (u e)) := by
    have h_monotone_7 := set_monotone_in_interval S h_sigma_9 hhi
    rcases h_intro_33 _ h_transform_set with h | h
    · rw [h, op_zero_right]
      exact modal_closure_inductive.pt h_monotone_7
    · exact modal_closure_inductive.box (modal_closure_inductive.pt h_monotone_7) h
  have h2 := of_boxsum S hW one_point_weighted_sum_probabilistic_independence_bounds (complement_union_sets_measurable _ _ hB) hcst (Or.inr hy) h1
  refine ⟨?_, ?_⟩
  · unfold mf_triple_convolution
    rw [op_commutativity _ (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s)]
    exact h2
  · exact cone_closed_under_binary_op (of_measurable_set_closure_properties S one_point_weighted_sum_probabilistic_independence_bounds hy) (cone_eval_is_nonneg S (cone_scaled_decomposition.measurable_set_measure_bound L hB) one_point_weighted_sum_probabilistic_independence_bounds s)

theorem eval_scalar_commute {a : mono_data r} (ha : all_satisfy_predicate n a) (g : equiv_relabeling_as_monodromy_matrix) {E : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (hE : uniform_random_variable E) (v : option_int_type) : g • cone_family_by_option_int S n a E v = cone_family_by_option_int S n a (loc_action g E) v := by
  cases v with
  | none => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S (fun i => ha _)).eqv g E hE
  | some w => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).eqv g _ (finsupp_weight_graded_submodule.elementary_map_preserves_property hE _)

theorem equiv_construction_is_equivalence (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : MeasurableSet B) (s : option_int_type) (u : ℕ → option_int_type) :
    Eqv fun Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n) => mf_triple_convolution S L B Z s u := by
  intro g E hE
  show g • mf_triple_convolution S L B E s u = mf_triple_convolution S L B (loc_action g E) s u
  have hk : ∀ e v, g • cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) E v = cone_family_by_option_int S n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) (loc_action g E) v :=
    fun e v => eval_scalar_commute S (cone_scaled_decomposition.from_L_with_set L hB e) g hE v
  simp only [mf_triple_convolution, smul_add_distributive, smul_finite_sum, hk, eval_scalar_commute S (cone_scaled_decomposition.from_L L) g hE,
    eval_scalar_commute S (cone_scaled_decomposition.measurable_set_measure_bound L hB) g hE]

end spectral_character_approximation.lattice_approximation_constructions.measurable_set_closure_properties

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}

theorem equiv_construction_satisfies_both_properties (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) (s : option_int_type) (u : ℕ → option_int_type) :
    (∀ Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable Z → is_nonpositive_on_special_set (mf_triple_convolution S L B Z s u) ∧ stabilizer_of_coloring Z (mf_triple_convolution S L B Z s u)) ∧
      Eqv fun Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n) => mf_triple_convolution S L B Z s u :=
  ⟨fun _ one_point_weighted_sum_probabilistic_independence_bounds => measurable_set_closure_properties.conjunction_measurable_set_closure_properties S hW one_point_weighted_sum_probabilistic_independence_bounds L hB.1 s u, measurable_set_closure_properties.equiv_construction_is_equivalence S L hB.1 s u⟩

end spectral_character_approximation.lattice_approximation_constructions
