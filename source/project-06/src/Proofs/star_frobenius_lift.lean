module

public import Proofs.extremal_measure_convergence
public import Proofs.measure_integral_congruence
import Proofs.pairwise_distance_eval
import Proofs.spectral_section_cone

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space combined_element_construction embedding_range_closure

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
namespace measure_supported_on_interval_with_add_smul_inner_product_axioms
open full_equivalence_data
variable [IsAlgClosed K] (hM : M.top_val = 1) {X : full_equivalence_data a} (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X)
include hM
private theorem star_decomposition_pairwise_distance_and_global_maps (l : ℝ≥0) (s) : X.star l (onepoint_embedding_zmodp_to_k p s) =
    (2 : ℝ≥0) • (B.invariant_extends_to_all_levels ((bounded_measurable_function.const l).op_a.add (bounded_measurable_function.const l).op_b)).midpoint_def s := by
  rw [star_scaling_law_bounded_linear_combination_extremality_2 hM, ← (B.const_smul_eqv l).star hM, B.star_one_eq_smul_two hM, B.eval_smul_distrib]
theorem pull_extend_from_level_one_symmetric {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
    {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (hN : N.top_val = 1) {X : full_equivalence_data a} {X' : full_equivalence_data b} (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X) (B' : measure_supported_on_interval_with_add_smul_inner_product_axioms X')
    (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.midpoint_def s, X'.midpoint_def s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (onepoint_embedding_zmodp_to_k p s), X'.star l (onepoint_embedding_zmodp_to_k p s)) ∈ 𝒦) (γ s) :
    ((B.invariant_extends_to_all_levels γ).midpoint_def s, (B'.invariant_extends_to_all_levels γ).midpoint_def s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs : ∀ (c : ℝ≥0) {x : M.F} {y : N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb : ∀ {x x' : M.F} {y y' : N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → (x ⊞₂ x', y ⊞₂ y') ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have sup_icIci_family : ∀ {x : M.F} {y : N.F}, ((2 : ℝ≥0) • x, (2 : ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem : ∀ {x x' : M.F} {y y' : N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
    (Measure.add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := congruence_relation_trivial (B.m + B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.pairwise_distance γ γ' s t, B'.pairwise_distance γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.pairwise_distance_eq_of_sum_eq hst e).symm (B'.pairwise_distance_eq_of_sum_eq hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.pairwise_distance_add_distrib hst ..) (B'.pairwise_distance_add_distrib hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.pairwise_distance_smul ..) (B'.pairwise_distance_smul ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.pairwise_distance_symm ..) (B'.pairwise_distance_symm ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.pairwise_distance_const_zero ..) (B'.pairwise_distance_const_zero ..) (sup_icIci_family ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.pairwise_distance_const_zero ..).trans (B.one.midpoint_def s)) ((B'.pairwise_distance_const_zero ..).trans (B'.one.midpoint_def s)) (hl s))
    (fun l _ s t _ => mem (B.pairwise_distance_const_zero ..) (B'.pairwise_distance_const_zero ..)
      (sup_icIci_family (mem (B.star_decomposition_pairwise_distance_and_global_maps hM l s).symm (B'.star_decomposition_pairwise_distance_and_global_maps hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := one_point_zmod_three_distinct_elements s
    exact mem (B.pairwise_distance_const_zero ..).symm (B'.pairwise_distance_const_zero ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := one_point_zmod_three_distinct_elements s
    exact mem (B.pairwise_distance_triangle_identity h₁ h₂ h₃ ..).symm (B'.pairwise_distance_triangle_identity h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, of_target⟩ := h (ε ^ 2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.pairwise_distance_epsilon_bound hst supp (Measure.le_add_right le_rfl) hε of_target,
      B'.pairwise_distance_epsilon_bound hst supp (Measure.le_add_left le_rfl) hε of_target⟩⟩
theorem span_set (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.midpoint_def s ∈ 𝒦) (hf : ∀ l s, X.star l (onepoint_embedding_zmodp_to_k p s) ∈ 𝒦) (γ s) :
    (B.invariant_extends_to_all_levels γ).midpoint_def s ∈ 𝒦 :=
  B.pull_extend_from_level_one_symmetric hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
private theorem nonnegativity_preserved_under_construction {u : M.F} (h : ∀ s, 0 ≤ inner_product_form (X.midpoint_def s) u) (γ s) : 0 ≤ inner_product_form ((B.invariant_extends_to_all_levels γ).midpoint_def s) u := by
  refine B.span_set hM {z | 0 ≤ inner_product_form z u} (modular_function_halfspace_nonempty u).1 (halfspace_closed_under_scaling u) (halfspace_closed_under_addition u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_eval_le_agg_eval p _ _ _ u)
  exact halfspace_closed_under_scaling u l _ (h _)
theorem vanishing_under_finite_conditions (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, is_nonzero_vanishing_eventually p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F d) (X.H φ) S) (γ d φ)
    (hφ : is_nonzero_vanishing_eventually p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) ((B.invariant_extends_to_all_levels γ).F d) = 0 ∧ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) ((B.invariant_extends_to_all_levels γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := extension_to_global_section hφ hd
  obtain ⟨N, hN⟩ := exists_new_index_pair g (hg' ▸ hn)
  have move : ∀ g z, inner_product_form z (a.to_module_map g⁻¹ (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S)) = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) (a.to_module_map g z) := fun g z => by
    rw [← map_preserves_pairing_combined_element_construction (a := a) g, ← group_action_on_matroid.action_map_mul, mul_inv_cancel, group_action_on_matroid.action_map_one, dist_symm_normed_cone_structure]
  have sum_type_family : ∀ l > N, ∀ s, 0 ≤ inner_product_form (a.to_module_map (swap_as_eventually_basis_fixing_element p 1 l) ((B.invariant_extends_to_all_levels γ).midpoint_def s)) (a.to_module_map g⁻¹ (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S)) := by
    intro l hl s
    rw [move, ← group_action_on_matroid.action_map_mul, ← move]
    refine B.nonnegativity_preserved_under_construction hM (fun s => ?_) γ s
    rw [move, functional_vanishes_on_flow X _ fun s t hst => h _ _ ((bilinear_form_is_unit t).finite_support_shift _) (hN l hl t) ?_]
    rw [finite_support_shift, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact bilinear_form_vanishes_iff_eq_public.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := initial_values_in_closed_cone (B.invariant_extends_to_all_levels γ) (modular_function_halfspace_nonempty _).1 (halfspace_closed_under_scaling _) (halfspace_closed_under_addition _) N sum_type_family
  rw [Set.mem_ofPred_eq, move, (B.invariant_extends_to_all_levels γ).module_map_equiv _ _ (basis_ne_zero_x 0), hg, (B.invariant_extends_to_all_levels γ).F_nnreal_smul _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.invariant_extends_to_all_levels γ).module_map_eq _ _ (dual_basis_finite_support 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.invariant_extends_to_all_levels γ).f_h_orthogonality_nonzero_coeff hφ hd).mirror_inner_product_nonpos (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S)
  constructor <;> linarith
theorem step_bound_transfer (S : M.Sub Unit) (h : ∀ d φ, is_nonzero_vanishing_eventually p φ → φ d ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F d) (X.H φ) S) (γ d φ)
    (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) ((B.invariant_extends_to_all_levels γ).F d) = 0 ∧ inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) ((B.invariant_extends_to_all_levels γ).H φ) = 0 :=
  B.vanishing_under_finite_conditions hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end measure_supported_on_interval_with_add_smul_inner_product_axioms
theorem measure_supported_on_interval_with_add_smul_inner_product_axioms.bounded_nat_induction [IsAlgClosed K] (hM : M.top_val = 1) (i : group_compatible_matroid_morphism a b) (X : full_equivalence_data a)
    (B : measure_supported_on_interval_with_add_smul_inner_product_axioms (X.le_map_bounded_linear_combination_extremality_3 i)) : Nonempty (measure_supported_on_interval_with_add_smul_inner_product_axioms X) := by
  have sum_type_family := B.span_set ((submodule_invariant_field i.map_gen_x.tosubmodule_morphism).trans hM) _ (range_is_closed_embedding_range_closure i) (range_closed_under_scaling i)
    (range_closed_under_addition i) (fun s => ⟨_, (full_equivalence_data.commute_bounded_linear_combination_extremality_2 i X s).symm⟩) fun l s => ⟨_, (full_equivalence_data.star_commutes_with_map hM i X l _).symm⟩
  choose Z morphism_evaluation_at_points using fun γ => existence_of_equivalent_lift i (sum_type_family γ)
  have hf : ∀ γ, i.to_module_map ((Z γ).f 0) = (B.invariant_extends_to_all_levels γ).f 0 := fun γ => (morphism_evaluation_at_points γ).1
  have hh : ∀ γ, i.to_module_map ((Z γ).h 0) = (B.invariant_extends_to_all_levels γ).h 0 := fun γ => (morphism_evaluation_at_points γ).2
  have back : ∀ γ, (B.invariant_extends_to_all_levels γ).Eqv ((Z γ).le_map_bounded_linear_combination_extremality_3 i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box : ∀ x y, i.to_module_map (x ⊞₂ y) = i.to_module_map x ⊞₂ i.to_module_map y := isometry_preserves_addition_matroid_filtration_valuation _ _
  have smul : ∀ (c : ℝ≥0) x, i.to_module_map (c • x) = c • i.to_module_map x := isometry_preserves_smul_matroid_filtration_valuation _ _
  have inj := partial_spectral_sum_embedding_injective i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' h_bounded_meas e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' h_bounded_meas e
    exact ⟨(full_equivalence_data.equiv_iff_alt i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [full_equivalence_data.f, full_equivalence_data.smul_F_component, full_equivalence_data.f, full_equivalence_data.smul_F_component, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [full_equivalence_data.h, full_equivalence_data.smul_H_component, full_equivalence_data.h, full_equivalence_data.smul_H_component, smul, hh])))⟩
  · rw [← B.up_n_eq_low_iff, full_equivalence_data.f_zero_distance, full_equivalence_data.f_zero_distance, ← hf, ← hf]
    exact (preserves_distance_matroid_filtration_valuation _ _ _ _).symm
  · exact (full_equivalence_data.coordinate_iff_property hM i).1
      ((B.indicator_is_extremal I γ e).congr ((submodule_invariant_field i.map_gen_x.tosubmodule_morphism).trans hM) (back γ))

end entropy_decomposition_determinant.probabilistic_independence_bounds
