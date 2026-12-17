module

public import Proofs.extremal_on_restriction
public import Proofs.measure_test_function_limit
import Proofs.bilinear_pairing_evaluation
import Proofs.spectral_cone_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space combined_element_construction embedding_range_closure

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}

private theorem distance_invariant_under_action_scaled_grid_lattice (g : eventually_basis_fixing_subgroup p) (x y : M.F) : fin_sum_inclusion (a.to_module_map g x) y = fin_sum_inclusion x (a.to_module_map g⁻¹ y) := by
  conv_rhs => rw [← map_preserves_pairing_combined_element_construction g, ← group_action_on_matroid.group_action_mul_group_action_on_filtration, mul_inv_cancel, group_action_on_matroid.group_action_identity_group_action_on_filtration]

private theorem exists_distinct_point (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  obtain ⟨v, w, boolean_component_weight, hw, hvw⟩ := one_point_zmod_three_distinct s
  exact (em (t = v)).elim (fun h => ⟨w, hw, by rwa [h]⟩) fun h => ⟨v, boolean_component_weight, h⟩

private theorem scalar_mul_cancel (x : M.F) : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x) = x := by
  rw [← mul_smul, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_smul]

namespace hilbert_space_like_structure
open full_equivalence_data
variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1) {X : full_equivalence_data a} (B : hilbert_space_like_structure X)
include hM
private theorem star_eval_eq_scaled (l : ℝ≥0) (s) : X.star l (proportional_entries_from p s) =
    (2 : ℝ≥0) • (B.is_orthogonal_to_span_generalized ((bounded_measurable_function.const l).op_a.add (bounded_measurable_function.const l).op_b)).half_sum_def s := by
  rw [full_equivalence_data.star_scaling_law_bounded_linear_combination_extremality_3 hM, ((B.const_smul_eqv l).star hM 1 _).symm, star_multiplicative_identity hM B, smul_measure_commute]

theorem pairing_membership_transfer {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
    {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (hN : N.lift_sum_formula = 1) {X : full_equivalence_data a} {X' : full_equivalence_data b} (B : hilbert_space_like_structure X)
    (B' : hilbert_space_like_structure X') (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.half_sum_def s, X'.half_sum_def s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (proportional_entries_from p s), X'.star l (proportional_entries_from p s)) ∈ 𝒦) (γ s) :
    ((B.is_orthogonal_to_span_generalized γ).half_sum_def s, (B'.is_orthogonal_to_span_generalized γ).half_sum_def s) ∈ 𝒦 := by
  have := B.fin; have := B'.fin
  have hm : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [Measure.add_apply, B.supp, B'.supp]
  obtain ⟨u, transcendence_basis_implies_intermediate_field_generation, -⟩ := exists_distinct_point s s
  rw [← B.bilinear_pair_zero_right γ s u, ← B'.bilinear_pair_zero_right γ s u]
  refine relation_propagation_on_test_functions (B.m + B'.m) hm (fun γ γ' => ∀ s t, s ≠ t →
    (B.bilinear_pair_def γ γ' s t, B'.bilinear_pair_def γ γ' s t) ∈ 𝒦) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ (.const 0) s u transcendence_basis_implies_intermediate_field_generation
  · intro γ γ' δ δ' e h s t hst
    rw [← B.barycenter_equality_from_sum_condition hst e, ← B'.barycenter_equality_from_sum_condition hst e]; exact h s t hst
  · intro γ γ' δ δ' h₁ h₂ s t hst
    rw [B.bilinear_pair_add_left_right hst, B'.bilinear_pair_add_left_right hst]; exact hb (_, _) (h₁ s t hst) (_, _) (h₂ s t hst)
  · intro c γ γ' h s t hst; rw [B.bilinear_pair_smul, B'.bilinear_pair_smul]; exact hs c (_, _) (h s t hst)
  · intro γ γ' h s t hst; rw [B.pairwise_distance_symm, B'.pairwise_distance_symm]; exact h t s hst.symm
  · intro γ γ' h s t hst
    obtain ⟨u, transcendence_basis_implies_intermediate_field_generation, htu⟩ := exists_distinct_point s t
    have := hs (1 / 2) _ (hb (_, _) (h s t hst) (_, _) (h s u transcendence_basis_implies_intermediate_field_generation))
    rw [B.bilinear_pair_zero_right, B'.bilinear_pair_zero_right]
    rwa [B.barycenter_triangle_sum_identity hst transcendence_basis_implies_intermediate_field_generation htu, B'.barycenter_triangle_sum_identity hst transcendence_basis_implies_intermediate_field_generation htu, scalar_mul_cancel, scalar_mul_cancel] at this
  · intro γ γ' h s t hst
    rw [← hc.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, δ', hδ, Z_satisfies_relation⟩ := h (ε ^ 2) (by positivity)
    refine ⟨_, hδ s t hst, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨B.barycenter_distance_bound_pairwise_distance_and_global_maps hst hm (Measure.le_add_right le_rfl) hε Z_satisfies_relation,
      B'.barycenter_distance_bound_pairwise_distance_and_global_maps hst hm (Measure.le_add_left le_rfl) hε Z_satisfies_relation⟩
  · intro s t _; rw [B.bilinear_pair_zero_right, B'.bilinear_pair_zero_right, B.one.half_sum_def, B'.one.half_sum_def]; exact hl s
  · intro l _ s t _
    have := hs (1 / 2) _ (hf l s)
    rw [B.bilinear_pair_zero_right, B'.bilinear_pair_zero_right]
    rwa [star_eval_eq_scaled hM B, star_eval_eq_scaled hN B', scalar_mul_cancel, scalar_mul_cancel] at this

theorem span_membership_set (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.half_sum_def s ∈ 𝒦)
    (hf : ∀ l s, X.star l (proportional_entries_from p s) ∈ 𝒦) (γ s) : (B.is_orthogonal_to_span_generalized γ).half_sum_def s ∈ 𝒦 :=
  pairing_membership_transfer hM hM B B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x hx => hs c x.1 hx)
    (fun _ hx _ hy => hb _ hx _ hy) hl hf γ s

private theorem nonneg_preserved_by_scaled_evals {u : M.F} (h : ∀ s, 0 ≤ fin_sum_inclusion (X.half_sum_def s) u) (γ s) :
    0 ≤ fin_sum_inclusion ((B.is_orthogonal_to_span_generalized γ).half_sum_def s) u := by
  refine span_membership_set hM B {z | 0 ≤ fin_sum_inclusion z u} (halfspace_nonneg_nonempty u).1 (nonneg_halfspace_closed_under_scaling u) (nonneg_halfspace_closed_under_addition u) h
    (fun l t => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_seminorm_le_seminorm_sum (u := u) ..)
  simp only [inner_smul_left_nnreal]; exact mul_nonneg l.2 (h _)

theorem vanishing_of_scaled_evals_finite (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, is_nonzero_vanishing_eventually p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 →
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F d) (X.H φ) S) (γ d φ)
    (hφ : is_nonzero_vanishing_eventually p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) ((B.is_orthogonal_to_span_generalized γ).F d) = 0 ∧ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) ((B.is_orthogonal_to_span_generalized γ).H φ) = 0 := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_g_with_prescribed_phi hφ hd
  obtain ⟨N, hN⟩ := eventually_disjoint_from_finite_set g (n := n) (hg₂ ▸ hn)
  have sum_type_family : ∀ l > N, ∀ s, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) (a.to_module_map (g * swap_as_eventually_basis_fixing_element p 1 l) (X.half_sum_def s)) = 0 :=
    fun l hl => midpoint_pairing_vanishes X _ fun s t hst =>
      h _ _ ((one_point_pairing_finite_support t).twist_by_subgroup_element _) (hN l hl t) (by
        change one_point_embedding t ((g * swap_as_eventually_basis_fixing_element p 1 l).1.symm ((g * swap_as_eventually_basis_fixing_element p 1 l).1 (one_point_to_finsupp s))) ≠ 0
        rw [LinearEquiv.symm_apply_apply]; exact mt bilinear_form_vanishes_iff_eq_public.1 (Ne.symm hst))
  obtain ⟨hF, hH⟩ := closed_cone_membership_limit (B.is_orthogonal_to_span_generalized γ) (halfspace_nonneg_nonempty (a.to_module_map g⁻¹ (step_function_structure_entropy_decomposition_determinant.lift_equiv S))).1 (nonneg_halfspace_closed_under_scaling _)
    (nonneg_halfspace_closed_under_addition _) N fun l hl s => by
      change 0 ≤ fin_sum_inclusion _ _
      rw [distance_invariant_under_action_scaled_grid_lattice, ← group_action_on_matroid.group_action_mul_group_action_on_filtration, ← mul_inv_rev]
      refine nonneg_preserved_by_scaled_evals hM B (fun s => ?_) γ s
      rw [← distance_invariant_under_action_scaled_grid_lattice, hermitian_trace_form_symmetric]; exact (sum_type_family l hl s).ge
  have lift_upper_half_plane : a.to_module_map g ((B.is_orthogonal_to_span_generalized γ).f 0) = (B.is_orthogonal_to_span_generalized γ).F d := by
    rw [← (B.is_orthogonal_to_span_generalized γ).f_map_smul _ d (inv_ne_zero hd), ← hg₁]; exact (B.is_orthogonal_to_span_generalized γ).module_map_equiv g _ (basis_ne_zero_x 0)
  have d_n_times_sum_squared_plus_one : a.to_module_map g ((B.is_orthogonal_to_span_generalized γ).h 0) = (B.is_orthogonal_to_span_generalized γ).H φ := by
    rw [← hg₂]; exact (B.is_orthogonal_to_span_generalized γ).module_map_eq g _ (basis_vector_is_finite_support 0)
  have := ((B.is_orthogonal_to_span_generalized γ).F_H_compatibility hφ hd).determinant_increases_distance (step_function_structure_entropy_decomposition_determinant.lift_equiv S)
  rw [← lift_upper_half_plane, ← d_n_times_sum_squared_plus_one] at this ⊢
  simp only [hermitian_trace_form_symmetric (step_function_structure_entropy_decomposition_determinant.lift_equiv S), distance_invariant_under_action_scaled_grid_lattice] at this ⊢
  constructor <;> linarith [hF.out, hH.out]

theorem transitive_via (S : M.Sub Unit)
    (h : ∀ d φ, is_nonzero_vanishing_eventually p φ → φ d ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F d) (X.H φ) S) (γ d φ)
    (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) :
    fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) ((B.is_orthogonal_to_span_generalized γ).F d) = 0 ∧ fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) ((B.is_orthogonal_to_span_generalized γ).H φ) = 0 :=
  vanishing_of_scaled_evals_finite hM B 0 S (fun d φ hφ _ hd => h d φ hφ hd) γ d φ hφ (by simp) hd

end hilbert_space_like_structure
theorem hilbert_space_like_structure.subset_lemma [IsAlgClosed K] (hM : M.lift_sum_formula = 1) (i : equivariant_morphism_structure a b) (X : full_equivalence_data a)
    (B : hilbert_space_like_structure (X.map_isometry_bounded_linear_combination_extremality_2 i)) : Nonempty (hilbert_space_like_structure X) := by
  have hN : N.lift_sum_formula = 1 := (finite_strict_complete_distance.preserves_length.lift_sum_formula (φ := i.hom) i.theta_log_map).trans hM
  have half_sum_def : ∀ γ s, (B.is_orthogonal_to_span_generalized γ).half_sum_def s ∈ Set.range i.to_module_map := fun γ s =>
    hilbert_space_like_structure.span_membership_set hN B _ (range_of_embedding_is_closed i) (scalar_mul_mem_range i) (add_mem_range i)
      (fun s => ⟨_, (full_equivalence_data.commute_bounded_linear_combination_extremality_3 i X s).symm⟩)
      (fun l s => ⟨_, (full_equivalence_data.star_commutes_with_isomorphism hM i X l _).symm⟩) γ s
  choose P hP using fun γ => exists_equiv_preimage i (half_sum_def γ)
  have inj : ∀ {Y Z : full_equivalence_data a}, (Y.map_isometry_bounded_linear_combination_extremality_2 i).Eqv (Z.map_isometry_bounded_linear_combination_extremality_2 i) → Y.Eqv Z := fun h =>
    ⟨partial_spectral_sum_embedding_injective i h.1, partial_spectral_sum_embedding_injective i h.2⟩
  have f_i_nonzero : ∀ γ, i.to_module_map ((P γ).f 0) = (B.is_orthogonal_to_span_generalized γ).f 0 := fun γ => (hP γ).1
  have h0 : ∀ γ, i.to_module_map ((P γ).h 0) = (B.is_orthogonal_to_span_generalized γ).h 0 := fun γ => (hP γ).2
  have hP' : ∀ γ, (B.is_orthogonal_to_span_generalized γ).Eqv ((P γ).map_isometry_bounded_linear_combination_extremality_2 i) := fun γ => ⟨(f_i_nonzero γ).symm, (h0 γ).symm⟩
  have f_zero_distance : ∀ γ γ', (P γ).f_zero_distance (P γ') = (B.is_orthogonal_to_span_generalized γ).f_zero_distance (B.is_orthogonal_to_span_generalized γ') := fun γ γ' => by
    rw [full_equivalence_data.f_zero_distance, ← preserves_inner_product _ (i.theta_log_map Unit) ((P γ).f 0)]; exact congrArg₂ fin_sum_inclusion (f_i_nonzero γ) (f_i_nonzero γ')
  refine ⟨⟨B.m, B.fin, B.supp, P, fun γ γ' h_bounded_meas e => ?_, fun c γ γ' e => inj ?_,
    fun γ γ' => (f_zero_distance γ γ').trans (B.invariant_2 γ γ'),
    inj ⟨(f_i_nonzero _).trans B.one.1, (h0 _).trans B.one.2⟩,
    fun I γ e => (full_equivalence_data.coordinate_projection_iff_property hM i).1 ((B.indicator_is_extremal I γ e).congr hN (hP' γ))⟩⟩
  · have s := B.add γ γ' h_bounded_meas e
    have box : ∀ x y : M.F, i.to_module_map (x ⊞₂ y) = i.to_module_map x ⊞₂ i.to_module_map y := map_preserves_addition_matroid_filtration_valuation _ (i.theta_log_map Unit)
    refine ⟨(full_equivalence_data.equiv_iff_alt i).1 (s.1.congr (hP' γ) (hP' γ')), partial_spectral_sum_embedding_injective i ?_,
      partial_spectral_sum_embedding_injective i ?_⟩
    · rw [box, f_i_nonzero, f_i_nonzero, f_i_nonzero]; exact s.2.1
    · rw [box, h0, h0, h0]; exact s.2.2
  · rw [full_equivalence_data.map_isometry_smul]
    exact ⟨(f_i_nonzero γ').trans ((B.smul c γ γ' e).1.trans (congrArg (c • ·) (f_i_nonzero γ).symm)),
      (h0 γ').trans ((B.smul c γ γ' e).2.trans (congrArg (c • ·) (h0 γ).symm))⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
