import Proofs.group_action_analytic_solution
set_option autoImplicit false

namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open Filter Topology Metric

private lemma relation_invariance_under_gamma {g : main_structure_unitary_approximation_setup} {m d e : Type} [Fintype m] [Fintype d] [Fintype e] {U : proper_analytic_action_data g m}
    {Q : bezout_coprime_data d (m ⊕ e)} {w : d → ℂ} {q : approximation_structure_probabilistic_independence_bounds g e} {γ : multiplicative_submultiplicative g} (hγ : γ ∈ U.Γ)
    (hq : sub_equiv_inductive U Q w q) : sub_equiv_inductive U Q w (fiber_action_on_point γ q) := by
  obtain ⟨hh, sym_implies, heq⟩ := hq
  refine ⟨hh, (U.u_range_countable γ hγ q.1 sym_implies).1, ?_⟩
  simpa only [fiber_action_on_point, (U.u_range_countable γ hγ q.1 sym_implies).2] using heq

theorem main_result_instance : analytic_section_implication := by
  intro nonvanishing_foundation branch_covering g m d _ _ U Q Z i one_point_weighted_sum_probabilistic_independence_bounds hypothesis_15 h_diag_decomposition hsurj
  obtain ⟨w_is_grade_zero, hw0⟩ := (nonvanishing_foundation d Q.h Q.ne).nonempty
  obtain ⟨r, hr, 𝓑, h_cover_9, hball, h_cover_7, hcov⟩ := branch_covering g m d Empty U Q w_is_grade_zero hw0
  have norm_inv_two_real_le_one : ball w_is_grade_zero (r / 2) ⊆ ball w_is_grade_zero r := ball_subset_ball (half_le_self hr.le)
  have hcb : closedBall w_is_grade_zero (r / 2) ⊆ ball w_is_grade_zero r := closedBall_subset_ball (half_lt_self hr)
  set T : Set ((d → ℂ) × (m → ℂ)) := {p | p.2 ∈ Z ∧ p.2 ∘ i = p.1}
  have hT : IsClosed T := by
    refine (one_point_weighted_sum_probabilistic_independence_bounds.preimage continuous_snd).inter (isClosed_eq ?_ continuous_fst)
    exact continuous_pi fun k => (continuous_apply (i k)).comp continuous_snd
  have hcont : ∀ b : 𝓑, ContinuousOn (fun w => (w, U.x (b.1.1 w).1)) (closedBall w_is_grade_zero (r / 2)) := by
    intro b
    have hb := h_cover_7 b.1 b.2
    have h1 : ContinuousOn (fun w => U.x (b.1.1 w).1) (ball w_is_grade_zero r) :=
      U.analytic.continuousOn.comp hb.1.continuousOn.fst fun w hw => (hb.2.2 w hw).1
    exact continuousOn_id.prodMk (h1.mono hcb)
  set A : 𝓑 → Set (d → ℂ) := fun b =>
    closedBall w_is_grade_zero (r / 2) ∩ (fun w => (w, U.x (b.1.1 w).1)) ⁻¹' T
  have hA : ∀ b, IsClosed (A b) := fun b =>
    (hcont b).preimage_isClosed_of_isClosed isClosed_closedBall hT
  have ball_covered : ∀ w ∈ ball w_is_grade_zero (r / 2), ∃ b : 𝓑, w ∈ A b := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hsurj w (hball w (norm_inv_two_real_le_one hw))
    obtain ⟨v, boolean_component_weight, h_val_bound_5⟩ := hypothesis_15 hz
    let q : approximation_structure_probabilistic_independence_bounds g Empty := (v, fun e => e.elim)
    have hq : sub_equiv_inductive U Q w q := by
      refine ⟨hball w (norm_inv_two_real_le_one hw), boolean_component_weight, fun j => ?_⟩
      rcases j with j | e
      · have := h_diag_decomposition z hz j
        rw [hzw, ← h_val_bound_5] at this
        exact this
      · exact e.elim
    obtain ⟨γ, hγ, b, hb, hmem⟩ := hcov w (norm_inv_two_real_le_one hw) q hq
    have heq := ((h_cover_7 b hb).2.2 w (norm_inv_two_real_le_one hw)).2 _ hmem (relation_invariance_under_gamma hγ hq)
    have hx : U.x (b.1 w).1 = z := by
      rw [← heq]
      exact ((U.u_range_countable γ hγ v boolean_component_weight).2).trans h_val_bound_5
    refine ⟨⟨b, hb⟩, ball_subset_closedBall hw, ?_⟩
    show U.x (b.1 w).1 ∈ Z ∧ U.x (b.1 w).1 ∘ i = w
    rw [hx]
    exact ⟨hz, hzw⟩
  obtain ⟨index_three, -⟩ := ball_covered w_is_grade_zero (mem_ball_self (half_pos hr))
  have := h_cover_9.to_subtype
  set f : 𝓑 → Set (d → ℂ) := fun b => A b ∪ (ball w_is_grade_zero (r / 2))ᶜ
  have hf : ∀ b, IsClosed (f b) := fun b => (hA b).union isOpen_ball.isClosed_compl
  have hfU : ⋃ b, f b = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ ball w_is_grade_zero (r / 2)
    · obtain ⟨b, hb⟩ := ball_covered w hw
      exact Set.mem_iUnion.2 ⟨b, Or.inl hb⟩
    · exact Set.mem_iUnion.2 ⟨index_three, Or.inr hw⟩
  obtain ⟨p, h_not_in_ball, hpU⟩ := (dense_iUnion_interior_of_closed hf hfU).inter_open_nonempty
    (ball w_is_grade_zero (r / 2)) isOpen_ball ⟨w_is_grade_zero, mem_ball_self (half_pos hr)⟩
  obtain ⟨b, hpb⟩ := Set.mem_iUnion.1 hpU
  have hV : interior (f b) ∩ ball w_is_grade_zero (r / 2) ∈ 𝓝 p :=
    (isOpen_interior.inter isOpen_ball).mem_nhds ⟨hpb, h_not_in_ball⟩
  refine ⟨p, b.1.1, (h_cover_7 b.1 b.2).1 p (norm_inv_two_real_le_one h_not_in_ball), Filter.mem_of_superset hV fun w hw => ?_⟩
  have h_w_ne_zero : w ∈ A b := by
    rcases interior_subset hw.1 with h | h
    · exact h
    · exact absurd hw.2 h
  obtain ⟨h_morphism_eval_2, h_eq_case⟩ : U.x (b.1.1 w).1 ∈ Z ∧ U.x (b.1.1 w).1 ∘ i = w := h_w_ne_zero.2
  have hwr : w ∈ ball w_is_grade_zero r := hcb h_w_ne_zero.1
  refine ⟨⟨hball w hwr, ((h_cover_7 b.1 b.2).2.2 w hwr).1, fun j => ?_⟩, h_morphism_eval_2, h_eq_case⟩
  rcases j with j | e
  · have := h_diag_decomposition _ h_morphism_eval_2 j
    rw [h_eq_case] at this
    exact this
  · exact e.elim

end almost_complex_lattice_automorphic.group_action_analytic_solution
