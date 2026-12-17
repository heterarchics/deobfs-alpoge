module

public import Proofs.finsum_modular_pair

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ : Type}

theorem bijective_image_preserves_property [Fintype Γ] [Fintype Δ] {E : product_finite_type → Γ} (h : uniform_random_variable E) {f : Γ → Δ} (hf : Function.Bijective f) :
    uniform_random_variable (f ∘ E) := h.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.ofBijective f hf))
theorem relation_composition_right (Z : product_finite_type → Γ) (f : Γ → Δ) : measurable_wrt (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem relation_left_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem relation_right_projection (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ) : measurable_wrt Z' (computable_pair_computable_function_closure_5_2 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem injective_image_preserves_is_relation {B : partition_block} {Z : product_finite_type → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) : B.Is (f ∘ Z) := by
  rw [partition_block.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem is_relation_implies_modular_pair_constructions_2 {B : partition_block} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : B.Is Z) (h' : measurable_wrt Z' Z) : B.kernel_refines_block_move Z' := by
  rw [partition_block.kernel_refines_block_move, ← h]
  exact fun a b e => h' a b e
theorem is_relation_implies_modular_pair_constructions_3 {B : partition_block} {Z : product_finite_type → Γ} (h : B.Is Z) {y : W.M.F} (hy : stabilizer_of_fixed_point Z y) : B.is_pull_family y :=
  hy.on (is_relation_implies_modular_pair_constructions_2 h fun _ _ e => e)

structure span_relation_weighted_sum_generators [Fintype Γ] (I : Finset pair_index_type_entropy_decomposition_determinant) (e : product_finite_type → Γ) : Prop where
  pair_AD_satisfies : uniform_random_variable e
  is : (partition_block.identity_basis I).Is e

namespace span_relation_weighted_sum_generators
variable [Fintype Γ] [Fintype Δ] {I J : Finset pair_index_type_entropy_decomposition_determinant} {e : product_finite_type → Γ} {w : product_finite_type → Δ}
theorem floor_difference (h : span_relation_weighted_sum_generators I e) : DependsOn e (I : Set pair_index_type_entropy_decomposition_determinant) := depends_on_iff_ker_containment.2 h.is.ge
theorem indep_pair_indep (h : span_relation_weighted_sum_generators I e) (h' : span_relation_weighted_sum_generators J w) (hd : Disjoint I J) : Indep e w := indep_of_disjoint_supports_probabilistic_independence_bounds h.floor_difference h'.floor_difference hd
theorem computable_pair_computable_function_closure_5_2 (h : span_relation_weighted_sum_generators I e) (h' : span_relation_weighted_sum_generators J w) (hd : Disjoint I J) : span_relation_weighted_sum_generators (I ∪ J) (computable_pair_computable_function_closure_5_2 e w) :=
  ⟨indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h.pair_AD_satisfies, h'.pair_AD_satisfies, h.indep_pair_indep h' hd⟩, by
    rw [partition_block.Is, kernel_of_pairwise_map_eq_inf, h.is, h'.is]; exact (complement_of_union I J).symm⟩
theorem support_preserved_under_bijective_map (h : span_relation_weighted_sum_generators I e) {f : Γ → Δ} (hf : Function.Bijective f) : span_relation_weighted_sum_generators I (f ∘ e) :=
  ⟨bijective_image_preserves_property h.pair_AD_satisfies hf, injective_image_preserves_is_relation h.is hf.1⟩
theorem atom_in_empty_support (h : span_relation_weighted_sum_generators I e) {y : W.M.F} (hy : stabilizer_of_fixed_point e y) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y := hy.atom_in_empty_support h.floor_difference
theorem outer_measure_decomposition (h' : span_relation_weighted_sum_generators J w) (hd : Disjoint I J) : indexed_module_construction W I = kernel_quotient_path_construction W w ⊞₂ indexed_module_construction W (I ∪ J) := by
  have := (disjoint_union_orthogonality 1 hd).two_element_finset (W := W) |>.2.2
  rwa [← partition_block.identity_basis, ← partition_block.identity_basis, ← partition_block.identity_basis, eq_modular_pair_constructions, eq_modular_pair_constructions, h'.is.top] at this
end span_relation_weighted_sum_generators

variable [W.IsDense]
theorem indep_pairing_shift_identity {B : partition_block} {z : product_finite_type → Γ} {z' : product_finite_type → Δ} (h : Indep z z') (hz : B.kernel_refines_block_move z) (hz' : B.kernel_refines_block_move z') :
    kernel_quotient_path_construction W z ⊞₂ (kernel_quotient_path_construction W z' ⊞₂ B.int_neg_primrec W) = kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 z z') ⊞₂ B.int_neg_primrec W := by
  rw [(independent_gaussian_additivity h).1, normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (plus_top_eq_zero B) (top_plus_implies ((satisfies_probabilistic_independence_bounds_2 h.1).on hz)).symm
    (top_plus_implies ((satisfies_probabilistic_independence_bounds_2 h.2.1).on hz')).symm]

theorem shift_distributivity {B : partition_block} {x y : W.M.F} (hx : B.is_pull_family x) (hy : B.is_pull_family y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.int_neg_primrec W) = (x ⊞₂ θ • y) ⊞₂ θ • B.int_neg_primrec W := by
  rw [smul_sup_x, normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul (plus_top_eq_zero B) θ) ((top_plus_implies hx).symm.subrelation_scalar_mult θ)
    ((top_plus_implies ((ball_nonempty_closed B).1.smul θ _ hy)).symm.subrelation_scalar_mult θ)]

variable [Fintype Γ] [AddCommGroup Γ]
structure martingale_pair_structure (θ : ℝ≥0) (M P : (product_finite_type → Γ) → W.M.F) : Prop where
  valuation_of_prime_power_times_element : eqv_and_measurable_structure M
  prime_count_in_interval : eqv_and_measurable_structure P
  sum : ∀ e, uniform_random_variable e → P e ⊞₂ M e = θ • kernel_quotient_path_construction W e
  le : Le M fun e => θ • kernel_quotient_path_construction W e
  neg : ∀ e, uniform_random_variable e → M (fun ω => -e ω) = M e

def combined_shift_definition (W : admissible_structure_entropy_decomposition_determinant K) (I : Finset pair_index_type_entropy_decomposition_determinant) (e w : product_finite_type → Γ) : W.M.F :=
  kernel_quotient_path_construction W (fun ω => e ω + w ω) ⊞₂ indexed_module_construction W I

variable {θ : ℝ≥0} {M P : (product_finite_type → Γ) → W.M.F} {I J J' : Finset pair_index_type_entropy_decomposition_determinant} {e w w' : product_finite_type → Γ}

omit [W.IsDense] in
theorem existence_of_b_for_combined (he : span_relation_weighted_sum_generators I e) (hw : span_relation_weighted_sum_generators J w) (hd : Disjoint I J) :
    (∃ B : partition_block, B.Is e ∧ B.int_neg_primrec W = combined_shift_definition W (I ∪ J) e w) ∧ ∃ B : partition_block, B.Is w ∧ B.int_neg_primrec W = combined_shift_definition W (I ∪ J) e w := by
  have g₁ := (he.computable_pair_computable_function_closure_5_2 hw hd).support_preserved_under_bijective_map (f := fun x => (x.1, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.computable_pair_computable_function_closure_5_2 hw hd).support_preserved_under_bijective_map (f := fun x => (x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := partition_block.exists_of_x (E := e) (E' := fun ω => e ω + w ω) g₁.is g₁.pair_AD_satisfies
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := partition_block.exists_of_x (E := w) (E' := fun ω => e ω + w ω) g₂.is g₂.pair_AD_satisfies
  exact ⟨⟨B₁, b₁, by rw [s.two_element_finset.2.2, b₂.top, eq_modular_pair_constructions, combined_shift_definition]⟩, B₃, b₃, by
    rw [s'.two_element_finset.2.2, b₄.top, eq_modular_pair_constructions, combined_shift_definition]⟩

omit [W.IsDense] in
theorem combined_shift_orthogonality (he : span_relation_weighted_sum_generators I e) (hw : span_relation_weighted_sum_generators J w) (hd : Disjoint I J) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I ∪ J) (combined_shift_definition W (I ∪ J) e w) := by
  have g := he.computable_pair_computable_function_closure_5_2 hw hd
  have f : measurable_wrt (fun ω => e ω + w ω) (computable_pair_computable_function_closure_5_2 e w) := relation_composition_right (computable_pair_computable_function_closure_5_2 e w) fun x => x.1 + x.2
  refine (indexed_set_nonempty_closed _).1.box _ (g.atom_in_empty_support ((satisfies_probabilistic_independence_bounds_2 (g.pair_AD_satisfies.1.pair_is_dependent f)).mono f)) _ ?_
  rw [← eq_modular_pair_constructions]
  exact membership_iff_independent.1 (partition_block.top_and _).2

theorem martingale_pair_structure.swap (h : martingale_pair_structure θ M P) (he : span_relation_weighted_sum_generators I e) (hw : span_relation_weighted_sum_generators J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • combined_shift_definition W (I ∪ J) e w = M w ⊞₂ θ • combined_shift_definition W (I ∪ J) e w := by
  have g := he.computable_pair_computable_function_closure_5_2 hw hd
  have f : measurable_wrt (fun ω => e ω + w ω) (computable_pair_computable_function_closure_5_2 e w) := relation_composition_right (computable_pair_computable_function_closure_5_2 e w) fun x => x.1 + x.2
  have u := indep_pair_iff_probabilistic_independence_bounds_2.1 (bijective_image_preserves_property g.pair_AD_satisfies (f := fun x => (-x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    uniform_random_variable (computable_pair_computable_function_closure_5_2 (fun ω => -w ω) fun ω => e ω + w ω))
  have sc_inv_lam_pow_c := equiv_independent_smoothing_identity h.valuation_of_prime_power_times_element.eqv h.le u.1 u.2.2 id
  have on := is_relation_implies_modular_pair_constructions_3 g.is ((satisfies_probabilistic_independence_bounds_2 (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at sc_inv_lam_pow_c
  rw [combined_shift_definition, ← eq_modular_pair_constructions, shift_distributivity (is_relation_implies_modular_pair_constructions_3 g.is ((h.valuation_of_prime_power_times_element.eqv.holds_operator_norm_indicator_properties he.pair_AD_satisfies).mono (relation_left_projection e w))) on,
    shift_distributivity (is_relation_implies_modular_pair_constructions_3 g.is ((h.valuation_of_prime_power_times_element.eqv.holds_operator_norm_indicator_properties hw.pair_AD_satisfies).mono (relation_right_projection e w))) on, ← h.neg w hw.pair_AD_satisfies, ← sc_inv_lam_pow_c]

theorem martingale_pair_structure.H_dominates_image (h : martingale_pair_structure θ M P) (hw : uniform_random_variable w) {B : partition_block} (hB : B.Is w) :
    (M w ⊞₂ θ • B.int_neg_primrec W) ⊞₂ P w = 0 ∧ is_nonpositive_on_special_set (M w ⊞₂ θ • B.int_neg_primrec W) ∧ B.is_pull_family (M w ⊞₂ θ • B.int_neg_primrec W) := by
  have h_gamma_bound_3 := is_relation_implies_modular_pair_constructions_3 hB (h.valuation_of_prime_power_times_element.eqv.holds_operator_norm_indicator_properties hw)
  have h_is_pull_family_2 := is_relation_implies_modular_pair_constructions_3 hB (h.prime_count_in_interval.eqv.holds_operator_norm_indicator_properties hw)
  refine ⟨?_, (orthogonal_complement_add_preserves_norm B.H_dominates_image ⟨B.phi_satisfies_property.1, B.top_and.1.fixes_implies_periodic⟩ ⟨B.phi_satisfies_property.2, B.top_and.2.fixes_implies_periodic⟩ (h.valuation_of_prime_power_times_element.phi_satisfies_property w hw)
    (partition_block.implies_top_relation h_gamma_bound_3) θ).2, (ball_nonempty_closed B).1.box _ h_gamma_bound_3 _ ((ball_nonempty_closed B).1.smul θ _ B.top_and.2)⟩
  rw [add2_comm, ← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul (plus_top_eq_zero B) θ) ((top_plus_implies h_is_pull_family_2).symm.subrelation_scalar_mult θ)
    ((top_plus_implies h_gamma_bound_3).symm.subrelation_scalar_mult θ), h.sum w hw, ← hB.top]
  exact dist_zero_scalar_mul B.H_dominates_image θ

theorem martingale_pair_structure.greedy_orthogonal_outside (h : martingale_pair_structure θ M P) (he : span_relation_weighted_sum_generators I e) (hw : span_relation_weighted_sum_generators J w) (hw' : span_relation_weighted_sum_generators J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (left_kernel_of_one_minus_eps : Disjoint J J') :
    inner_product_form (M e ⊞₂ θ • combined_shift_definition W (I ∪ J') e w') (M e ⊞₂ θ • combined_shift_definition W (I ∪ J) e w) = 0 ∧
      inner_product_form (M e ⊞₂ θ • combined_shift_definition W (I ∪ J') e w') (P w) = 0 := by
  have d₃ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', left_kernel_of_one_minus_eps⟩
  have disjoint_union_j : Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, left_kernel_of_one_minus_eps.symm⟩
  constructor
  · let x : product_finite_type → Γ := fun ω => e ω + w ω + w' ω
    have g : span_relation_weighted_sum_generators (I ∪ J ∪ J') (computable_pair_computable_function_closure_5_2 w (computable_pair_computable_function_closure_5_2 w' x)) := ((he.computable_pair_computable_function_closure_5_2 hw hd).computable_pair_computable_function_closure_5_2 hw' d₃).support_preserved_under_bijective_map
      (f := fun y => (y.1.2, y.2, y.1.1 + y.1.2 + y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2 - y.2.1 - y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨adjusted_weight, coordinate_condition_implies_unit_variable, cons_none_inr_embedding⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 g.pair_AD_satisfies
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := partition_block.exists_of_x g.is g.pair_AD_satisfies
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := partition_block.exists_of_x b₂ coordinate_condition_implies_unit_variable
    have mono_product_construction := relation_left_projection w (computable_pair_computable_function_closure_5_2 w' x)
    have fw' : measurable_wrt w' (computable_pair_computable_function_closure_5_2 w (computable_pair_computable_function_closure_5_2 w' x)) := relation_composition_right (computable_pair_computable_function_closure_5_2 w (computable_pair_computable_function_closure_5_2 w' x)) fun y => y.2.1
    have fx : measurable_wrt x (computable_pair_computable_function_closure_5_2 w (computable_pair_computable_function_closure_5_2 w' x)) := relation_composition_right (computable_pair_computable_function_closure_5_2 w (computable_pair_computable_function_closure_5_2 w' x)) fun y => y.2.2
    have tag_of : ∀ {J J' : Finset pair_index_type_entropy_decomposition_determinant} {w w' : product_finite_type → Γ}, span_relation_weighted_sum_generators J w → span_relation_weighted_sum_generators J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        combined_shift_definition W (I ∪ J) e w = kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => e ω + w ω + w' ω) w') ⊞₂ indexed_module_construction W (I ∪ J ∪ J') := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.computable_pair_computable_function_closure_5_2 hw hd).computable_pair_computable_function_closure_5_2 hw' d₃
      have f : measurable_wrt (fun ω => e ω + w ω) (computable_pair_computable_function_closure_5_2 e w) := relation_composition_right (computable_pair_computable_function_closure_5_2 e w) fun x => x.1 + x.2
      rw [combined_shift_definition, hw'.outer_measure_decomposition d₃, ← eq_modular_pair_constructions, indep_pairing_shift_identity (((he.computable_pair_computable_function_closure_5_2 hw hd).indep_pair_indep hw' d₃).mono f fun _ _ e => e)
        (is_relation_implies_modular_pair_constructions_2 g.is fun a b e => f a b (relation_left_projection _ _ a b e)) (is_relation_implies_modular_pair_constructions_2 g.is (relation_right_projection _ _))]
      congr 1
      refine invariant_under_mutual_refinement (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁ : B₁.int_neg_primrec W = combined_shift_definition W (I ∪ J) e w := by
      rw [s.two_element_finset.2.2, b₂.top, eq_modular_pair_constructions, tag_of hw hw' hd d₃]
      congr 1
      exact invariant_under_mutual_refinement (relation_composition_right _ Prod.swap) (relation_composition_right _ Prod.swap)
    have n₃ : B₃.int_neg_primrec W = combined_shift_definition W (I ∪ J') e w' := by
      rw [s'.two_element_finset.2.2, b₄.top, s.symm.two_element_finset.2.2, b₁.top,
        indep_pairing_shift_identity (cons_none_inr_embedding.symm.mono (relation_right_projection w' x) fun _ _ e => e) (is_relation_implies_modular_pair_constructions_2 g.is fx) (is_relation_implies_modular_pair_constructions_2 g.is mono_product_construction),
        tag_of hw' hw hd' disjoint_union_j, eq_modular_pair_constructions, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, dist_symm_normed_cone_structure]
    exact inner_prod_orthogonal_ball (h.H_dominates_image adjusted_weight b₁).2.1 (h.H_dominates_image adjusted_weight b₁).2.2 (s.relation_from_second_component (s'.on (h.H_dominates_image hw'.pair_AD_satisfies b₃).2.2))
  · rw [dist_symm_normed_cone_structure]
    exact inner_prod_disjoint_supports disjoint_union_j.symm (h.prime_count_in_interval.phi_satisfies_property w hw.pair_AD_satisfies) (hw.atom_in_empty_support (h.prime_count_in_interval.eqv.holds_operator_norm_indicator_properties hw.pair_AD_satisfies))
      ((indexed_set_nonempty_closed _).1.box _ ((he.atom_in_empty_support (h.valuation_of_prime_power_times_element.eqv.holds_operator_norm_indicator_properties he.pair_AD_satisfies)).mono Finset.subset_union_left) _
        ((indexed_set_nonempty_closed _).1.smul θ _ (combined_shift_orthogonality he hw' hd')))

theorem martingale_pair_structure.map_stab (h : martingale_pair_structure θ M P) (he : span_relation_weighted_sum_generators I e) {J : ℕ → Finset pair_index_type_entropy_decomposition_determinant} {w : ℕ → product_finite_type → Γ}
    (hw : ∀ i, span_relation_weighted_sum_generators (J i) (w i)) (hd : ∀ i, Disjoint I (J i)) (left_kernel_of_one_minus_eps : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : stabilizer_of_fixed_point e ξ) (hip : θ * inner_product_form ξ (kernel_quotient_path_construction W e) ≤ inner_product_form ξ (M e)) (n : ℕ) :
    norm_from_origin (map_stab (fun i => (ξ ⊞₂ M e) ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) n) ^ 2 ≤ norm_from_origin ξ ^ 2 + norm_from_origin (P e) ^ 2 / (n + 1) ∧
      dist (map_stab (fun i => (ξ ⊞₂ M e) ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤ norm_from_origin (P e) ^ 2 / (n + 1) := by
  have par : ∀ i {y : W.M.F}, stabilizer_of_fixed_point e y → normed_smul_metric_space.sieve_parameter_conditions (combined_shift_definition W (I ∪ J i) e (w i)) (kernel_quotient_path_construction W e) y ∧
      combined_shift_definition W (I ∪ J i) e (w i) ⊞₂ kernel_quotient_path_construction W e = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (existence_of_b_for_combined (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(top_plus_implies (is_relation_implies_modular_pair_constructions_3 hB hy)).symm, plus_top_eq_zero B⟩
  have H_dominates_image : ∀ i, (M e ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (existence_of_b_for_combined (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.H_dominates_image (hw i).pair_AD_satisfies hB).1
  have assoc : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i) = ξ ⊞₂ (M e ⊞₂ θ • combined_shift_definition W (I ∪ J i) e (w i)) :=
    fun i => normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul (par i hξ).2 θ) ((par i hξ).1.subrelation_scalar_mult θ)
      ((par i (h.valuation_of_prime_power_times_element.eqv.holds_operator_norm_indicator_properties he.pair_AD_satisfies)).1.subrelation_scalar_mult θ)
  simp only [assoc]
  refine averaging_convergence_bound H_dominates_image (fun i => ?_) (fun i i' hi => h.greedy_orthogonal_outside he (hw i) (hw i') (hd i) (hd i') (left_kernel_of_one_minus_eps i i' hi.symm))
    (fun i => ?_) n
  · have h₁ : inner_product_form ξ (P (w i)) = 0 := by
      rw [dist_symm_normed_cone_structure]
      exact inner_prod_independent_families ((hw i).indep_pair_indep he (hd i).symm) (h.prime_count_in_interval.phi_satisfies_property _ (hw i).pair_AD_satisfies) (h.prime_count_in_interval.eqv.holds_operator_norm_indicator_properties (hw i).pair_AD_satisfies) hξ
    have h₂ := dist_zero_pairing_nonpos (H_dominates_image i) ξ
    have h₃ := inner_add_le_right ξ (M e) (θ • combined_shift_definition W (I ∪ J i) e (w i))
    have h₄ : _ + _ = _ := (par i hξ).1
    rw [bregman_smul_right] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.pair_AD_satisfies.1 (hw i).pair_AD_satisfies.1 fun c => (he.pair_AD_satisfies.2 c).trans ((hw i).pair_AD_satisfies.2 c).symm
    rw [← (dist_zero_characterization (H_dominates_image i)).1, ← hg, ← h.prime_count_in_interval.eqv g e he.pair_AD_satisfies, ← dist_self_eq_norm_sq, smul_invariant_pairing, dist_self_eq_norm_sq]

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
