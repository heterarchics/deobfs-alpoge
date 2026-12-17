module
public import Proofs.cone_variance_bounds
public import Proofs.convex_finsum_properties
public import Proofs.finprod_independent_family
public import Proofs.teichmuller_measure_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.step_function_approximation_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {E₁ E₂ : saturation_set → ZMod (p ^ n)}

theorem measurable_step_function_step_function_approximation {U : Set ℝ} (hU : MeasurableSet U) : Measurable (indicator_nnreal_module_map_teichmuller U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem cone_measure_le_p {U : Set ℝ} (hUI : U ⊆ support_interval p) (μ : ℝ) : indicator_nnreal_module_map_teichmuller U μ ≤ (p : ℝ≥0) := by
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith
  · simp [indicator_nnreal_module_map_teichmuller, hμ]

omit [Fact p.Prime] in
theorem closure_of_indicator {U : Set ℝ} (hUI : U ⊆ support_interval p) : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (indicator_nnreal_module_map_teichmuller U) = indicator_nnreal_module_map_teichmuller U := by
  funext μ
  by_cases h : μ ∈ support_interval p
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, h]
  · have hμ : μ ∉ U := fun hμ => h (hUI hμ)
    simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, h, indicator_nnreal_module_map_teichmuller, hμ]

theorem smul_le_of_le_one {c : ℝ≥0} (hc : c ≤ 1) (g : ℝ → ℝ≥0) (μ : ℝ) : (c • g) μ ≤ g μ := by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem base_case_base_case_and_polynomial_bound : decreasing_truncated_sequence_prop n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem approx_condition_smul {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd i μ
  · simp [hz i hi]

theorem cone_property_additive {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) : decreasing_truncated_sequence_prop n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply]
    exact add_le_add (hB i μ) (hB' i μ)
  · simp only [Pi.add_apply]
    exact add_le_add (hd i μ) (hd' i μ)
  · simp [hz i hi, hz' i hi]

theorem admissible_finset_sum {κ : Type} (t : Finset κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ t, decreasing_truncated_sequence_prop n (a i)) :
    decreasing_truncated_sequence_prop n (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (base_case_base_case_and_polynomial_bound (n := n))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact cone_property_additive (ha i (Finset.mem_insert_self i t)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

omit [Fact p.Prime] in
theorem bounded_measurable_gives_cone_condition {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {j : ℕ} (hj : j ≤ n) :
    decreasing_truncated_sequence_prop n (truncate_at_j j (indicator_nnreal_module_map_teichmuller U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold truncate_at_j
    split_ifs
    · exact measurable_step_function_step_function_approximation hU
    · exact measurable_const
  · unfold truncate_at_j
    split_ifs
    · exact cone_measure_le_p hUI μ
    · simp
  · unfold truncate_at_j
    split_ifs <;> first | omega | simp
  · unfold truncate_at_j
    simp only [show ¬ i < j by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem admissible_approximation {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} : decreasing_truncated_sequence_prop n (cone_split_complement U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold cone_split_complement
    split_ifs
    · exact measurable_step_function_step_function_approximation hU
    · exact (measurable_step_function_step_function_approximation hU).const_smul _
    · exact measurable_const
  · unfold cone_split_complement
    split_ifs
    · exact cone_measure_le_p hUI μ
    · exact (smul_le_of_le_one tsub_le_self _ μ).trans (cone_measure_le_p hUI μ)
    · simp
  · unfold cone_split_complement
    split_ifs <;> first | omega | exact le_rfl | exact smul_le_of_le_one tsub_le_self _ μ | simp
  · unfold cone_split_complement
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem admissible_refined_approximation {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} (hε : ε ≤ 1) : decreasing_truncated_sequence_prop n (cone_split_remainder U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold cone_split_remainder
    split_ifs
    · exact measurable_step_function_step_function_approximation hU
    · exact (measurable_step_function_step_function_approximation hU).const_smul _
    · exact measurable_const
  · unfold cone_split_remainder
    split_ifs
    · exact cone_measure_le_p hUI μ
    · exact (smul_le_of_le_one hε _ μ).trans (cone_measure_le_p hUI μ)
    · simp
  · unfold cone_split_remainder
    split_ifs <;> first | omega | exact le_rfl | exact smul_le_of_le_one hε _ μ | simp
  · unfold cone_split_remainder
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

theorem refined_approx_le_approx {U : Set ℝ} {m : ℕ} {ε : ℝ≥0} (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) :
    cone_split_remainder U m ε i μ ≤ cone_split_complement U m ε i μ := by
  unfold cone_split_remainder cone_split_complement
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

theorem finsum_mem_cone {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X} (h : convex_hull_like_set 𝒦)
    (s : Finset σ) (u : σ → X) (hu : ∀ i ∈ s, u i ∈ 𝒦) : span_of_finset_pairwise s u ∈ 𝒦 := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => exact fun _ => h.zero
    | cons a l ih =>
      intro hl
      exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem norm_finset_sum_lower_bound {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (z : X) (s : Finset σ)
    (u : σ → X) : ∑ i ∈ s, fin_sum_inclusion z (u i) ≤ fin_sum_inclusion z (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (l.map fun i => fin_sum_inclusion z (u i)).sum ≤ fin_sum_inclusion z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      linarith [additive_pairing z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]
  rw [← Finset.sum_map_toList]
  exact key _

theorem exists_convex_set_containing_brackets (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧
      ∀ a c : ℕ → ℝ → ℝ≥0, decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n c → cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s ∈ ℒ := by
  obtain ⟨ℒ, convex_set_exists, hG, -⟩ := norm_interpolation_bounds.exists_valid_set_orthogonality S (single_update_comb_eq (p := p) hE s).1
  have hpf : ∀ a : ℕ → ℝ → ℝ≥0, decreasing_truncated_sequence_prop n a → ∀ m, polynomial_function_family p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m - a (m + 1))) := by
    intro a ha m
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
    refine ⟨⟨((hm m).sub (hm (m + 1))).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩, fun μ hμ => ?_⟩
    · rintro _ ⟨μ, -, rfl⟩
      by_cases h : μ ∈ support_interval p
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem h]
        exact tsub_le_self.trans (hB m μ)
      · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, h]
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, hμ]
  refine ⟨ℒ, convex_set_exists, fun a c ha hc => ?_⟩
  simp only [cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection]
  exact convex_set_exists.box _ (finsum_mem_cone convex_set_exists _ _ fun m hm => (hG (hpf a ha m) (Finset.mem_range.1 hm)).1) _
    (finsum_mem_cone convex_set_exists _ _ fun m hm => (hG (hpf c hc m) (Finset.mem_range.1 hm)).2)

theorem cone_map_smul {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (t : ℝ≥0) (s : OnePoint (ZMod p)) : cone_construction_cone_evaluation_decomposition_2 S n (t • a) (t • c) E₁ E₂ s = t • cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ s := by
  have hl := (single_update_comb_eq (p := p) hE s).1
  simp only [cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection]
  rw [cone_construction_smul S ha t hl.prod_fst_x, cone_construction_smul S hc t hl.snd, box_equivariant]

theorem bracket_zero (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) : cone_construction_cone_evaluation_decomposition_2 S n 0 0 E₁ E₂ s = 0 := by
  have hl := (single_update_comb_eq (p := p) hE s).1
  simp only [cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection]
  rw [cone_at_zero_is_zero S hl.prod_fst_x, cone_at_zero_is_zero S hl.snd, op_zero_right]

theorem bracket_finset_sum_distributivity {κ : Type} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) (t : Finset κ)
    (w : κ → ℝ≥0) (a c : κ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ t, decreasing_truncated_sequence_prop n (a i)) (hc : ∀ i ∈ t, decreasing_truncated_sequence_prop n (c i)) :
    span_of_finset_pairwise t (fun i => w i • cone_construction_cone_evaluation_decomposition_2 S n (a i) (c i) E₁ E₂ s) =
      cone_construction_cone_evaluation_decomposition_2 S n (∑ i ∈ t, w i • a i) (∑ i ∈ t, w i • c i) E₁ E₂ s := by
  classical
  obtain ⟨ℒ, convex_set_exists, hmem⟩ := exists_convex_set_containing_brackets S hE s
  induction t using Finset.induction_on with
  | empty => simp [bracket_zero S hE s]
  | insert i t hi ih =>
    have ha' : ∀ j ∈ t, decreasing_truncated_sequence_prop n (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hc' : ∀ j ∈ t, decreasing_truncated_sequence_prop n (c j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hci := hc i (Finset.mem_insert_self i t)
    rw [conditional_lift_independence.independent_family_independent_family_triangular_decomposition.finprod_insert ⟨ℒ, convex_set_exists, fun j hj => convex_set_exists.smul _ _ (hmem _ _ (ha j hj) (hc j hj))⟩ hi,
      ih ha' hc', Finset.sum_insert hi, Finset.sum_insert hi,
      cone_image_additivity S (approx_condition_smul hai _) (admissible_finset_sum t fun j hj => approx_condition_smul (ha' j hj) _)
        (approx_condition_smul hci _) (admissible_finset_sum t fun j hj => approx_condition_smul (hc' j hj) _) hE s,
      cone_map_smul S hai hci hE]

theorem hom_preserves_binary_op {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M M' : finite_strict_complete_distance.{0} K}
    (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M') (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (ξ η : martingale_type_via_monotone_linear_growth Λ M) :
    martingale_type_via_monotone_linear_growth.hom φ hφ (ξ ⊞₂ η) = martingale_type_via_monotone_linear_growth.hom φ hφ ξ ⊞₂ martingale_type_via_monotone_linear_growth.hom φ hφ η :=
  step_function_structure_entropy_decomposition_determinant.midpoint_commutes_unconditionally _ _ _ (transfer_structure_embedding_tower_proportionality.hom_preserves_meet_complete_lattice_valuation_rank_3 φ hφ) ξ η

theorem hom_preserves_smul {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M M' : finite_strict_complete_distance.{0} K}
    (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M') (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (t : ℝ≥0)
    (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth.hom φ hφ (t • ξ) = t • martingale_type_via_monotone_linear_growth.hom φ hφ ξ :=
  step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ t ξ

theorem hom_preserves_convex_combination {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M M' : finite_strict_complete_distance.{0} K}
    (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M') (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) {σ : Type}
    (s : Finset σ) (u : σ → martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth.hom φ hφ (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => martingale_type_via_monotone_linear_growth.hom φ hφ (u i) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ,
      martingale_type_via_monotone_linear_growth.hom φ hφ ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => martingale_type_via_monotone_linear_growth.hom φ hφ (u i)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => exact step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ _ _
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [hom_preserves_binary_op, ih]
  exact key _

omit [Fact p.Prime] in
theorem closure_scalar_mul (c : ℝ≥0) (g : ℝ → ℝ≥0) : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c • g) = c • additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g := by
  funext μ
  by_cases h : μ ∈ support_interval p <;> simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, h]

theorem bilinear_form_scalar_mul_step_function_approximation (c d : ℝ≥0) (g g' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p (c • g) (d • g') = c * d * inner_product_module_map_teichmuller p g g' := by
  simp only [inner_product_module_map_teichmuller, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem bilinear_form_sum_scalar_family (α β : ℕ → ℝ≥0) (g g' : ℝ → ℝ≥0) :
    inner_product_of_Z_up p n (fun k => α k • g) (fun k => β k • g') =
      (∑ k ∈ Finset.range n, (α k : ℝ) * β k) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g') := by
  simp only [inner_product_of_Z_up, closure_scalar_mul, bilinear_form_scalar_mul_step_function_approximation, Finset.sum_mul]

theorem bilinear_form_mixed_family (a : ℕ → ℝ → ℝ≥0) (β : ℕ → ℝ≥0) (g : ℝ → ℝ≥0) :
    inner_product_of_Z_up p n a (fun k => β k • g) = ∑ k ∈ Finset.range n, (β k : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a k)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) := by
  simp only [inner_product_of_Z_up, closure_scalar_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := bilinear_form_scalar_mul_step_function_approximation (p := p) 1 (β k) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a k)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g)
  simpa using h

theorem bilinear_form_disjoint_sets_zero {U U' : Set ℝ} (h : Disjoint U U') : inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U') = 0 := by
  have h0 : ∀ μ, (indicator_nnreal_module_map_teichmuller U μ : ℝ) * indicator_nnreal_module_map_teichmuller U' μ = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · have hμ' : μ ∉ U' := Set.disjoint_left.1 h hμ
      simp [indicator_nnreal_module_map_teichmuller, hμ']
    · simp [indicator_nnreal_module_map_teichmuller, hμ]
  simp [inner_product_module_map_teichmuller, h0]

omit [Fact p.Prime] in
theorem truncation_as_scalar_indicator (j : ℕ) (g : ℝ → ℝ≥0) :
    truncate_at_j j g = fun k => (if k < j then (1 : ℝ≥0) else 0) • g := by
  funext k
  unfold truncate_at_j
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem smooth_cutoff_one_minus_eps (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    cone_split_complement U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0) • indicator_nnreal_module_map_teichmuller U := by
  funext k
  unfold cone_split_complement
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem smooth_cutoff_eps (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    cone_split_remainder U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then ε else 0) • indicator_nnreal_module_map_teichmuller U := by
  funext k
  unfold cone_split_remainder
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem double_sum_diagonal_off_diagonal {α : Type} (t : Finset α) (f : α → α → ℝ) (A B : ℝ) (hA : ∀ v ∈ t, f v v = A)
    (hB : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v w = B) :
    ∑ v ∈ t, ∑ w ∈ t, f v w = t.card * A + t.card * (t.card - 1) * B := by
  classical
  have h : ∀ v ∈ t, ∑ w ∈ t, f v w = A + (t.card - 1) * B := by
    intro v boolean_component_weight
    have h1 : 1 ≤ t.card := Finset.card_pos.2 ⟨v, boolean_component_weight⟩
    rw [← Finset.add_sum_erase t _ boolean_component_weight, hA v boolean_component_weight,
      Finset.sum_congr rfl fun w hw => hB v boolean_component_weight w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm,
      Finset.sum_const, Finset.card_erase_of_mem boolean_component_weight, nsmul_eq_mul]
    push_cast [h1]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

end additive_combinatorics_sieve.step_function_approximation_2
