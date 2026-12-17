module

public import Proofs.p_adic_sieve_approximation

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem exists_extension_with_error_bounds {σ Γ : Type} [Fintype σ] [DecidableEq σ] {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {N m : ℕ} [NeZero N]
    [NeZero m] (hm : m ≤ N) {X : product_finite_type → ZMod N} (hX : uniform_random_variable X) (hXZ : Indep X Z) {V : σ → product_finite_type → ℤ}
    (hV : ∀ β, measurable_wrt (V β) Z) {E : σ → product_finite_type → ZMod m} (hE : uniform_random_variable (fun ω β => E β ω)) :
    ∃ E' : Option σ → product_finite_type → ZMod m, uniform_random_variable (fun ω α => E' α ω) ∧
      (∀ β, probability_x (fun ω => E' (some β) ω ≠ slice_by_fixed_q m (V β) ω) ≤ probability_x (fun ω => E β ω ≠ slice_by_fixed_q m (V β) ω)) ∧
      probability_x (fun ω => E' none ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω) ≤ m / N := by
  classical
  set etale_coordinate_sections : product_finite_type → (σ → ZMod m) := fun ω β => E β ω with jacobian_nondegenerate
  obtain ⟨I, h_depends_on_7, hXI⟩ := independent_family_measure.two_loc_share_finite_set one_point_weighted_sum_probabilistic_independence_bounds hX.1
  have hci : conditionally_independent Z etale_coordinate_sections Z := by
    refine ⟨one_point_weighted_sum_probabilistic_independence_bounds, hE.1, one_point_weighted_sum_probabilistic_independence_bounds, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : probability_x (fun ω => Z ω = c ∧ etale_coordinate_sections ω = z ∧ Z ω = c) = probability_x (fun ω => etale_coordinate_sections ω = z ∧ Z ω = c) :=
        independent_family_measure.probability_congr fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : probability_x (fun ω => Z ω = c ∧ Z ω = c) = probability_x (fun ω => Z ω = c) :=
        independent_family_measure.probability_congr fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : probability_x (fun ω => Z ω = c ∧ etale_coordinate_sections ω = z ∧ Z ω = e) = 0 :=
        independent_family_measure.probability_of_false_event fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : probability_x (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        independent_family_measure.probability_of_false_event fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, h_u_mem_2, h_witt_in_filter⟩ := hci.equiv_basis_exists (fun _ _ h => h) h_depends_on_7
  set E₁ : product_finite_type → (σ → ZMod m) := loc_action g etale_coordinate_sections with h_approx_condition
  have hT : Indep (coordinate_projection_probabilistic_independence_bounds I₁) (shifted_pair X Z) :=
    indep_of_disjoint_index_sets (independent_family_measure.depends_on_projection I₁)
      (by simpa using independent_family_measure.span_depends_on hXI h_depends_on_7) hd.symm
  have h_norm_le_t : Indep X (shifted_pair (coordinate_projection_probabilistic_independence_bounds I₁) Z) := (Indep.associativity_x hT hXZ).2
  have indep_condition : Indep X E₁ :=
    h_norm_le_t.mono (independent_family_measure.indep_self X) fun ω ω' h => h_witt_in_filter ω ω' (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩)
  have proper_analytic_data_12 : uniform_random_variable E₁ := hE.loc_action g
  have hgV : ∀ β, loc_action g (V β) = V β := fun β => funext fun ω =>
    hV β _ _ (congrFun h_u_mem_2 ω)
  obtain ⟨search_witness, Q, h_adjoin_le_q, h_exists_24, hsplit⟩ := decompose_finsupp_low_high hm hX indep_condition
  have proper_analytic_data_24 : uniform_random_variable search_witness := independent_family_measure.indep_fst h_adjoin_le_q
  have h_indep_60 : Indep search_witness E₁ := h_exists_24.mono (independent_family_measure.indep_left search_witness Q) (independent_family_measure.indep_self E₁)
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair search_witness E₁) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨proper_analytic_data_24, proper_analytic_data_12, h_indep_60⟩
  refine ⟨fun α ω => Option.elim α (search_witness ω) (fun β => E₁ ω β), ?_, fun β => ?_, ?_⟩
  · have h := independent_family_measure.indep_equiv_map h_lift_preserves_pair (Equiv.piOptionEquivProd (β := fun _ => ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  ·
    have hloc : Loc (fun ω => E β ω ≠ slice_by_fixed_q m (V β) ω) :=
      (Loc.shifted_pair (hE.1.comp fun t => t β) (one_point_weighted_sum_probabilistic_independence_bounds.pair_relation_base (hV β))).comp fun p : ZMod m × ℤ => p.1 ≠ (p.2 : ZMod m)
    have : (fun ω => (Option.elim (some β) (search_witness ω) fun β => E₁ ω β) ≠ slice_by_fixed_q m (V β) ω) =
        loc_action g (fun ω => E β ω ≠ slice_by_fixed_q m (V β) ω) := by
      funext ω
      simp only [Option.elim_some, h_approx_condition, loc_action, Function.comp_apply, slice_by_fixed_q, jacobian_nondegenerate]
      rw [show V β (g.1.symm ω) = V β ω from congrFun (hgV β) ω]
    rw [this, prob_action_invariant g hloc]
  ·
    refine le_trans (MeasureTheory.measureReal_mono fun ω (hω : search_witness ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω) => ?_) hsplit
    intro h
    apply hω
    simp only [slice_by_fixed_q, lift_vec_to_O] at h ⊢
    rw [h]
    push_cast
    simp

end additive_combinatorics_sieve
