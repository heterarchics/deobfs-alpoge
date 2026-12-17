import Mathlib
import Proofs.analytic_growth_lattice

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

theorem analytic_extension_of_constant_function : analytic_extension_of_constant := by
  intro g d e _ _ h S Γ hS g' X φ c hφ hinv hcov
  classical
  obtain ⟨kronecker_delta_index, hw0⟩ : ∃ kronecker_delta_index : d → ℂ, MvPolynomial.eval kronecker_delta_index h ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    exact hS.ne (MvPolynomial.funext fun x => by simp [cubic_diophantine_bound_for_helper_fn x])
  obtain ⟨r, hr, 𝓑, hfin, cone_witt_cond, hcover⟩ := hS.loc kronecker_delta_index hw0
  have hopen : IsOpen {w : d → ℂ | MvPolynomial.eval w h ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  obtain ⟨ε, hε, h_mem_ball⟩ := Metric.isOpen_iff.1 hopen kronecker_delta_index hw0
  set B : Set (d → ℂ) := ball kronecker_delta_index (min r ε)
  have log_height_bound_10 : B ⊆ ball kronecker_delta_index r := ball_subset_ball (min_le_left _ _)
  have h_m_bound : ∀ w ∈ B, MvPolynomial.eval w h ≠ 0 := fun w hw =>
    h_mem_ball (ball_subset_ball (min_le_right _ _) hw)
  have h_ball_open : IsOpen B := isOpen_ball
  have h_b_stable : B.Nonempty := ⟨kronecker_delta_index, mem_ball_self (lt_min hr hε)⟩
  have hcont : ∀ σ ∈ 𝓑, ∀ w ∈ B, ContinuousAt (fun y => φ (X.pr (σ y).1)) w := by
    intro σ hσ w hw
    have hp : (w, σ w) ∈ S := (cone_witt_cond σ hσ).2 w (log_height_bound_10 hw)
    obtain ⟨term_axfhdq, h_and_pred⟩ := X.and_of_pred _ hp
    have h_derivation_in : ContinuousAt σ w := ((cone_witt_cond σ hσ).1 w (log_height_bound_10 hw)).continuousAt
    have h2 : ContinuousAt (fun y => (σ y).1) w := continuous_fst.continuousAt.comp h_derivation_in
    have h1 : ContinuousAt (fun y => X.pr (σ y).1) w :=
      ContinuousAt.comp (f := fun y => (σ y).1) term_axfhdq.continuousAt h2
    have hmaps : ∀ᶠ y in 𝓝 w, X.pr (σ y).1 ∈ transcendence_flatness_framework g' := by
      filter_upwards [h_ball_open.mem_nhds hw] with y hy
      exact (X.and_of_pred _ ((cone_witt_cond σ hσ).2 y (log_height_bound_10 hy))).2
    exact (hφ _ h_and_pred).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hmaps⟩)
  let A : ((d → ℂ) → approximation_structure_probabilistic_independence_bounds g e) → Set (d → ℂ) := fun σ => {w | w ∈ B ∧ φ (X.pr (σ w).1) = c}
  have h_cover_exists_2 : ∀ w ∈ B, ∃ σ ∈ 𝓑, w ∈ A σ := by
    intro w hw
    obtain ⟨q, hq, hqc⟩ := hcov w (h_m_bound w hw)
    obtain ⟨γ, hγ, σ, hσ, h_cover_witness⟩ := hcover (w, q) hq (log_height_bound_10 hw)
    refine ⟨σ, hσ, hw, ?_⟩
    have hp : (w, σ w) ∈ S := (cone_witt_cond σ hσ).2 w (log_height_bound_10 hw)
    have h_pr_extend_action : X.pr (extend_action γ (σ w).1) = extend_action (X.π ⟨γ, hγ⟩) (X.pr (σ w).1) :=
      X.r_equivariance_under_sl2z ⟨γ, hγ⟩ (w, σ w) hp
    have integral_valued_implies_bounded_denominator : q.1 = extend_action γ (σ w).1 := by
      change q = fiber_action_on_point γ (σ w) at h_cover_witness
      rw [h_cover_witness]
      rfl
    rw [integral_valued_implies_bounded_denominator, h_pr_extend_action, hinv _ _ (X.and_of_pred _ hp).2] at hqc
    exact hqc
  have : Finite 𝓑 := hfin.to_subtype
  let F : Option 𝓑 → Set (d → ℂ) := fun o => o.elim Bᶜ fun σ => closure (A σ.1)
  have hFc : ∀ o, IsClosed (F o) := by
    rintro (_ | σ)
    · exact h_ball_open.isClosed_compl
    · exact isClosed_closure
  have h_main_20 : ⋃ o, F o = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ B
    · obtain ⟨σ, hσ, h_w_ne_zero⟩ := h_cover_exists_2 w hw
      exact Set.mem_iUnion.2 ⟨some ⟨σ, hσ⟩, subset_closure h_w_ne_zero⟩
    · exact Set.mem_iUnion.2 ⟨none, hw⟩
  obtain ⟨x, hxB, hxI⟩ := (dense_iUnion_interior_of_closed hFc h_main_20).inter_open_nonempty B h_ball_open h_b_stable
  obtain ⟨o, hxo⟩ := Set.mem_iUnion.1 hxI
  rcases o with _ | ⟨σ, hσ⟩
  · exact absurd hxB (interior_subset hxo)
  · refine ⟨x, σ, (cone_witt_cond σ hσ).1 x (log_height_bound_10 hxB), ?_⟩
    have hV : interior (closure (A σ)) ∩ B ∈ 𝓝 x :=
      (isOpen_interior.inter h_ball_open).mem_nhds ⟨hxo, hxB⟩
    filter_upwards [hV] with w hw
    refine ⟨(cone_witt_cond σ hσ).2 w (log_height_bound_10 hw.2), ?_⟩
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := mem_closure_image (hcont σ hσ w hw.2) (interior_subset hw.1)
    have h_zero_locus_prop : (fun y => φ (X.pr (σ y).1)) '' A σ ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    simpa [closure_singleton] using closure_mono h_zero_locus_prop nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
