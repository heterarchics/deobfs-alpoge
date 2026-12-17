module

public import Proofs.lipschitz_sieve_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem exists_extension_with_error_bounds {σ Γ : Type} [Fintype σ] [DecidableEq σ] {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {N m : ℕ} [NeZero N]
    [NeZero m] (hm : m ≤ N) {X : saturation_set → ZMod N} (hX : proper_analytic_action_data X) (hXZ : Indep X Z) {V : σ → saturation_set → ℤ}
    (hV : ∀ β, measurable_wrt (V β) Z) {E : σ → saturation_set → ZMod m} (hE : proper_analytic_action_data (fun ω β => E β ω)) :
    ∃ E' : Option σ → saturation_set → ZMod m, proper_analytic_action_data (fun ω α => E' α ω) ∧
      (∀ β, probability_x (fun ω => E' (some β) ω ≠ real_span_lie m (V β) ω) ≤ probability_x (fun ω => E β ω ≠ real_span_lie m (V β) ω)) ∧
      probability_x (fun ω => E' none ω ≠ real_span_lie m (inv_apply_2 X) ω) ≤ m / N := by
  classical
  set frame_structure_pade_approximation_main : saturation_set → (σ → ZMod m) := fun ω β => E β ω with jacobian_nondegenerate
  obtain ⟨I, h_depends_on_7, hXI⟩ := independent_family_measure.two_loc_share_finite_set one_point_weighted_sum_probabilistic_independence_bounds hX.1
  have hci : conditionally_independent Z frame_structure_pade_approximation_main Z := by
    refine ⟨one_point_weighted_sum_probabilistic_independence_bounds, hE.1, one_point_weighted_sum_probabilistic_independence_bounds, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : probability_x (fun ω => Z ω = c ∧ frame_structure_pade_approximation_main ω = z ∧ Z ω = c) = probability_x (fun ω => frame_structure_pade_approximation_main ω = z ∧ Z ω = c) :=
        independent_family_measure.probability_congr fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : probability_x (fun ω => Z ω = c ∧ Z ω = c) = probability_x (fun ω => Z ω = c) :=
        independent_family_measure.probability_congr fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : probability_x (fun ω => Z ω = c ∧ frame_structure_pade_approximation_main ω = z ∧ Z ω = e) = 0 :=
        independent_family_measure.probability_of_false_event fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : probability_x (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        independent_family_measure.probability_of_false_event fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, h_u_mem_2, h_witt_in_filter⟩ := hci.equiv_basis_exists (fun _ _ h => h) h_depends_on_7
  set E₁ : saturation_set → (σ → ZMod m) := loc_action g frame_structure_pade_approximation_main with h_approx_condition
  have hT : Indep (coordinate_projection_probabilistic_independence_bounds I₁) (pair_height_add X Z) :=
    indep_of_disjoint_index_sets (independent_family_measure.depends_on_projection I₁)
      (by simpa using independent_family_measure.span_depends_on hXI h_depends_on_7) hd.symm
  have h_norm_le_t : Indep X (pair_height_add (coordinate_projection_probabilistic_independence_bounds I₁) Z) := (Indep.shift_associativity hT hXZ).2
  have indep_condition : Indep X E₁ :=
    h_norm_le_t.mono (independent_family_measure.Z_independent_of_itself X) fun ω ω' h => h_witt_in_filter ω ω' (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩)
  have proper_analytic_data_2 : proper_analytic_action_data E₁ := hE.loc_action g
  have hgV : ∀ β, loc_action g (V β) = V β := fun β => funext fun ω =>
    hV β _ _ (congrFun h_u_mem_2 ω)
  obtain ⟨root_system_parameters, Q, h_adjoin_le_q, h_exists_31, hsplit⟩ := splitting_lemma_surjective_hom hm hX indep_condition
  have proper_analytic_data_7 : proper_analytic_action_data root_system_parameters := independent_family_measure.joint_valid_implies_component_valid h_adjoin_le_q
  have h_indep_33 : Indep root_system_parameters E₁ := h_exists_31.mono (independent_family_measure.array_satisfies_property_with_shift root_system_parameters Q) (independent_family_measure.Z_independent_of_itself E₁)
  have h_lift_preserves_pair : proper_analytic_action_data (pair_height_add root_system_parameters E₁) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨proper_analytic_data_7, proper_analytic_data_2, h_indep_33⟩
  refine ⟨fun α ω => Option.elim α (root_system_parameters ω) (fun β => E₁ ω β), ?_, fun β => ?_, ?_⟩
  · have h := independent_family_measure.equiv_preserves_valid_config h_lift_preserves_pair (Equiv.piOptionEquivProd (β := fun _ => ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  ·
    have hloc : Loc (fun ω => E β ω ≠ real_span_lie m (V β) ω) :=
      (Loc.pair_height_add (hE.1.comp fun t => t β) (one_point_weighted_sum_probabilistic_independence_bounds.pair_relation_base (hV β))).comp fun p : ZMod m × ℤ => p.1 ≠ (p.2 : ZMod m)
    have : (fun ω => (Option.elim (some β) (root_system_parameters ω) fun β => E₁ ω β) ≠ real_span_lie m (V β) ω) =
        loc_action g (fun ω => E β ω ≠ real_span_lie m (V β) ω) := by
      funext ω
      simp only [Option.elim_some, h_approx_condition, loc_action, Function.comp_apply, real_span_lie, jacobian_nondegenerate]
      rw [show V β (g.1.symm ω) = V β ω from congrFun (hgV β) ω]
    rw [this, prob_action_invariant g hloc]
  ·
    refine le_trans (MeasureTheory.measureReal_mono fun ω (hω : root_system_parameters ω ≠ real_span_lie m (inv_apply_2 X) ω) => ?_) hsplit
    intro h
    apply hω
    simp only [real_span_lie, inv_apply_2] at h ⊢
    rw [h]
    push_cast
    simp

end additive_combinatorics_sieve
