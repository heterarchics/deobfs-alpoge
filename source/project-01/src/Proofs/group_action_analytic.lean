import Mathlib
import Proofs.analytic_matrix_cocycle

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

section
variable {g : ℕ} {d e : Type}

private def group_action_on_point (γ : multiplicative_submultiplicative g) (x : product_formula_admissible g d e) : product_formula_admissible g d e := (x.1, fiber_action_on_point γ x.2)

private lemma action_identity_symmetric_matrix_foundation (left_kernel_of_one_minus_eps : group_action_analytic_cocycle) (x : product_formula_admissible g d e) : group_action_on_point 1 x = x := by
  simp only [group_action_on_point, fiber_action_on_point, (left_kernel_of_one_minus_eps g x.2.1).1]

private lemma action_composition_symmetric_matrix_foundation (left_kernel_of_one_minus_eps : group_action_analytic_cocycle) (γ' γ : multiplicative_submultiplicative g) (x : product_formula_admissible g d e)
    (hx : (den γ.1 (sym x.2.1)).det ≠ 0) : group_action_on_point (γ' * γ) x = group_action_on_point γ' (group_action_on_point γ x) := by
  simp only [group_action_on_point, fiber_action_on_point, ((left_kernel_of_one_minus_eps g x.2.1).2 γ hx).2.2.2 γ' |>.2]

variable [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (product_formula_admissible g d e)} {Γ : Subgroup (multiplicative_submultiplicative g)}

private lemma action_continuous_on_symmetric_matrix_foundation (left_kernel_of_one_minus_eps : group_action_analytic_cocycle) (hS : good_set_conditions h S Γ) {γ : multiplicative_submultiplicative g} (hγ : γ ∈ Γ) :
    ContinuousOn (group_action_on_point γ) S := by
  intro x hx
  have ha : ContinuousAt (extend_action γ) x.2.1 :=
    ((left_kernel_of_one_minus_eps g x.2.1).2 γ ((hS.mem x hx).2 γ hγ)).1.continuousAt
  have hc : ContinuousAt (fun y : product_formula_admissible g d e => (y.1, (extend_action γ y.2.1, y.2.2))) x :=
    continuousAt_fst.prodMk ((ha.comp (f := fun y : product_formula_admissible g d e => y.2.1) (by fun_prop)).prodMk
      (by fun_prop))
  exact hc.continuousWithinAt

private lemma action_preserves_connected_component (left_kernel_of_one_minus_eps : group_action_analytic_cocycle) (hS : good_set_conditions h S Γ) {p : product_formula_admissible g d e} {γ : multiplicative_submultiplicative g}
    (hγ : γ ∈ Γ) {x : product_formula_admissible g d e} (hx : x ∈ connectedComponentIn S p)
    (hγx : group_action_on_point γ x ∈ connectedComponentIn S p) {y : product_formula_admissible g d e}
    (hy : y ∈ connectedComponentIn S p) : group_action_on_point γ y ∈ connectedComponentIn S p := by
  have hsub : group_action_on_point γ '' connectedComponentIn S p ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hS.E_element_sum_zero γ hγ z (connectedComponentIn_subset S p hz)
  have hpre : IsPreconnected (group_action_on_point γ '' connectedComponentIn S p) :=
    isPreconnected_connectedComponentIn.image _
      ((action_continuous_on_symmetric_matrix_foundation left_kernel_of_one_minus_eps hS hγ).mono (connectedComponentIn_subset S p))
  have := hpre.subset_connectedComponentIn (Set.mem_image_of_mem _ hx) hsub
  rw [← connectedComponentIn_eq hγx] at this
  exact this (Set.mem_image_of_mem _ hy)

private def stab_u (left_kernel_of_one_minus_eps : group_action_analytic_cocycle) (hS : good_set_conditions h S Γ) (p : product_formula_admissible g d e) (hp : p ∈ S) : Subgroup (multiplicative_submultiplicative g) where
  carrier := {γ | γ ∈ Γ ∧ ∀ y ∈ connectedComponentIn S p, group_action_on_point γ y ∈ connectedComponentIn S p}
  one_mem' := ⟨Γ.one_mem, fun y hy => by rwa [action_identity_symmetric_matrix_foundation left_kernel_of_one_minus_eps]⟩
  mul_mem' := by
    intro a b h_adjoin_mem h_monomial_exists
    obtain ⟨ha, degree_upper_bound⟩ := h_adjoin_mem
    obtain ⟨hb, range_bdd_above⟩ := h_monomial_exists
    refine ⟨Γ.mul_mem ha hb, fun y hy => ?_⟩
    rw [action_composition_symmetric_matrix_foundation left_kernel_of_one_minus_eps a b y ((hS.mem y (connectedComponentIn_subset S p hy)).2 b hb)]
    exact degree_upper_bound _ (range_bdd_above y hy)
  inv_mem' := by
    intro a h_adjoin_mem
    obtain ⟨ha, degree_upper_bound⟩ := h_adjoin_mem
    have h_map_algebra := mem_connectedComponentIn hp
    have h_rk_apply : group_action_on_point a⁻¹ (group_action_on_point a p) = p := by
      rw [← action_composition_symmetric_matrix_foundation left_kernel_of_one_minus_eps a⁻¹ a p ((hS.mem p hp).2 a ha), inv_mul_cancel, action_identity_symmetric_matrix_foundation left_kernel_of_one_minus_eps]
    refine ⟨Γ.inv_mem ha, fun y hy => ?_⟩
    exact action_preserves_connected_component left_kernel_of_one_minus_eps hS (Γ.inv_mem ha) (degree_upper_bound p h_map_algebra) (by rw [h_rk_apply]; exact h_map_algebra) hy

private lemma analytic_on_action_preserves_analyticity (left_kernel_of_one_minus_eps : group_action_analytic_cocycle) (hS : good_set_conditions h S Γ) {γ : multiplicative_submultiplicative g} (hγ : γ ∈ Γ)
    {σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e} {D : Set (d → ℂ)} (hσ : AnalyticOnNhd ℂ σ D)
    (h_sigma_in_s : ∀ w ∈ D, (w, σ w) ∈ S) : AnalyticOnNhd ℂ (fun w => fiber_action_on_point γ (σ w)) D := by
  intro w hw
  have hA : AnalyticAt ℂ (extend_action γ) (σ w).1 := ((left_kernel_of_one_minus_eps g (σ w).1).2 γ ((hS.mem _ (h_sigma_in_s w hw)).2 γ hγ)).1
  show AnalyticAt ℂ (fun w => (extend_action γ (σ w).1, (σ w).2)) w
  have h1 : AnalyticAt ℂ (fun w => (σ w).1) w :=
    AnalyticAt.comp (g := fun q : approximation_structure_probabilistic_independence_bounds g e => q.1) analyticAt_fst (hσ w hw)
  have h2 : AnalyticAt ℂ (fun w => (σ w).2) w :=
    AnalyticAt.comp (g := fun q : approximation_structure_probabilistic_independence_bounds g e => q.2) analyticAt_snd (hσ w hw)
  exact (AnalyticAt.comp (g := extend_action γ) (f := fun w => (σ w).1) (x := w) hA h1).prod h2

private lemma connected_component_preserved_on_ball (left_kernel_of_one_minus_eps : group_action_analytic_cocycle) (hS : good_set_conditions h S Γ) {p : product_formula_admissible g d e} {γ : multiplicative_submultiplicative g}
    (hγ : γ ∈ Γ) {σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e} {kronecker_delta_index : d → ℂ} {r : ℝ}
    (hσ : AnalyticOnNhd ℂ σ (ball kronecker_delta_index r)) (h_sigma_in_s : ∀ w ∈ ball kronecker_delta_index r, (w, σ w) ∈ S)
    {period_matrix_col0 : d → ℂ} (hw1 : period_matrix_col0 ∈ ball kronecker_delta_index r) (h1 : (period_matrix_col0, fiber_action_on_point γ (σ period_matrix_col0)) ∈ connectedComponentIn S p) :
    ∀ w ∈ ball kronecker_delta_index r, (w, fiber_action_on_point γ (σ w)) ∈ connectedComponentIn S p := by
  have hcont : ContinuousOn (fun w => group_action_on_point γ (w, σ w)) (ball kronecker_delta_index r) :=
    (action_continuous_on_symmetric_matrix_foundation left_kernel_of_one_minus_eps hS hγ).comp (continuousOn_id.prodMk hσ.continuousOn) h_sigma_in_s
  have hsub : (fun w => group_action_on_point γ (w, σ w)) '' ball kronecker_delta_index r ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact hS.E_element_sum_zero γ hγ _ (h_sigma_in_s w hw)
  have := ((convex_ball kronecker_delta_index r).isPreconnected.image _ hcont).subset_connectedComponentIn
    (Set.mem_image_of_mem _ hw1) hsub
  have h_coeff_eq_13 : group_action_on_point γ (period_matrix_col0, σ period_matrix_col0) ∈ connectedComponentIn S p := h1
  rw [← connectedComponentIn_eq h_coeff_eq_13] at this
  exact fun w hw => this (Set.mem_image_of_mem _ hw)

end

theorem connected_component_from_hypothesis_symmetric_matrix_foundation : connected_component_from_hypothesis_group_action_analytic_solution := by
  intro left_kernel_of_one_minus_eps g d e _ _ h S Γ hS p hp
  classical
  refine ⟨stab_u left_kernel_of_one_minus_eps hS p hp, fun γ hγ => hγ.1, ?_⟩
  have hCS := connectedComponentIn_subset S p
  refine ⟨hS.ne, fun x hx => ⟨(hS.mem x (hCS hx)).1, fun γ hγ => (hS.mem x (hCS hx)).2 γ hγ.1⟩,
    fun γ hγ x hx => hγ.2 x hx, ?_, fun x hx => ?_⟩
  · intro kronecker_delta_index hw0
    obtain ⟨r, hr, 𝓑, hfin, cone_witt_cond, hcov⟩ := hS.loc kronecker_delta_index hw0
    let good : ((d → ℂ) → approximation_structure_probabilistic_independence_bounds g e) → Prop := fun σ =>
      ∃ γ ∈ Γ, ∃ w ∈ ball kronecker_delta_index r, (w, fiber_action_on_point γ (σ w)) ∈ connectedComponentIn S p
    let pick : ((d → ℂ) → approximation_structure_probabilistic_independence_bounds g e) → multiplicative_submultiplicative g := fun σ => if hg : good σ then hg.choose else 1
    have approx_z_exists : ∀ σ, good σ → pick σ ∈ Γ ∧
        ∃ w ∈ ball kronecker_delta_index r, (w, fiber_action_on_point (pick σ) (σ w)) ∈ connectedComponentIn S p := by
      intro σ hg
      have hpe : pick σ = hg.choose := dite_eq_left_of_eq_true (eq_true hg)
      rw [hpe]
      exact hg.choose_spec
    refine ⟨r, hr, (fun σ w => fiber_action_on_point (pick σ) (σ w)) '' {σ | σ ∈ 𝓑 ∧ good σ},
      (hfin.subset fun σ hσ => hσ.1).image _, ?_, ?_⟩
    · rintro _ ⟨σ, ⟨h_sigma_4, hg⟩, rfl⟩
      obtain ⟨hγ, period_matrix_col0, hw1, h1⟩ := approx_z_exists σ hg
      exact ⟨analytic_on_action_preserves_analyticity left_kernel_of_one_minus_eps hS hγ (cone_witt_cond σ h_sigma_4).1 (cone_witt_cond σ h_sigma_4).2,
        connected_component_preserved_on_ball left_kernel_of_one_minus_eps hS hγ (cone_witt_cond σ h_sigma_4).1 (cone_witt_cond σ h_sigma_4).2 hw1 h1⟩
    · intro q hq integral_valued_implies_bounded_denominator
      obtain ⟨γ, hγ, σ, h_sigma_4, h_cov_witness⟩ := hcov q (hCS hq) integral_valued_implies_bounded_denominator
      have hg : good σ := ⟨γ, hγ, q.1, integral_valued_implies_bounded_denominator, by rw [← h_cov_witness]; exact hq⟩
      obtain ⟨h_gamma_bound_6, period_matrix_col0, hw1, h1⟩ := approx_z_exists σ hg
      have h_extra_hypothesis := connected_component_preserved_on_ball left_kernel_of_one_minus_eps hS h_gamma_bound_6 (cone_witt_cond σ h_sigma_4).1 (cone_witt_cond σ h_sigma_4).2 hw1 h1
      have hden : (den (pick σ).1 (sym (σ q.1).1)).det ≠ 0 :=
        (hS.mem _ ((cone_witt_cond σ h_sigma_4).2 q.1 integral_valued_implies_bounded_denominator)).2 _ h_gamma_bound_6
      have homogeneous_component_preserved_under_move : group_action_on_point (γ * (pick σ)⁻¹) (q.1, fiber_action_on_point (pick σ) (σ q.1)) = q := by
        have := action_composition_symmetric_matrix_foundation left_kernel_of_one_minus_eps (γ * (pick σ)⁻¹) (pick σ) (q.1, σ q.1) hden
        rw [inv_mul_cancel_right] at this
        show group_action_on_point _ (group_action_on_point (pick σ) (q.1, σ q.1)) = q
        rw [← this]
        exact Prod.ext rfl h_cov_witness.symm
      have hδ : γ * (pick σ)⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem h_gamma_bound_6)
      refine ⟨γ * (pick σ)⁻¹, ⟨hδ, fun y hy => action_preserves_connected_component left_kernel_of_one_minus_eps hS hδ (h_extra_hypothesis q.1 integral_valued_implies_bounded_denominator)
        (by rw [homogeneous_component_preserved_under_move]; exact hq) hy⟩, _, ⟨σ, ⟨h_sigma_4, hg⟩, rfl⟩, (congrArg Prod.snd homogeneous_component_preserved_under_move).symm⟩
  · obtain ⟨W, hW, hinj⟩ := hS.inj x (hCS hx)
    exact ⟨W, hW, hinj.mono (Set.inter_subset_inter_left _ hCS)⟩

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
