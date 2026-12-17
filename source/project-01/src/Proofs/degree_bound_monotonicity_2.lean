module
public import Proofs.integrality_degree_monotone
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}
private theorem monotone_in_degree_ball_containment_algebraic_dependence {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions s P) (hst : s ≤ t) : bounded_height_number_field_conditions t P :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

theorem problem_structure.mono {P : structure_weighted_generators g M} {s t : ℕ} (h : problem_structure P s) (hst : s ≤ t) :
    problem_structure P t := by
  refine ⟨h.level.trans hst, ?_, fun y => (h.weight y).trans hst, fun y => ?_, ?_⟩
  · obtain ⟨τ, hτ, y, hy, h1, h2, h3⟩ := h.sized
    exact ⟨τ, hτ, y, hy, h1.trans hst, h2.trans hst, fun l =>
      (h3 l).imp fun H hH => ⟨hH.1, monotone_in_degree_ball_containment_algebraic_dependence hH.2.1 hst, hH.2.2⟩⟩
  · obtain ⟨q, hq, hb, hm⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hst, fun k => monotone_in_degree_ball_containment_algebraic_dependence (hb.2 k) hst⟩, hm⟩
  · obtain ⟨n, hn, hns, h1, h2⟩ := h.triple_from_pair
    exact ⟨n, hn, hns.trans hst, h1, h2⟩

theorem main_result_instance_simultaneous_vanishing_lift : derivations_wronskians_and_singular_points := by
  intro hF G G' hL hT g M s cone_satisfaction_2 hs hw
  obtain ⟨P, hP⟩ := exists_generator_at_iterate hL.1 hT hF cone_satisfaction_2 hs hw
  exact ⟨P, hP.mono (hL.le le_rfl (by norm_num))⟩

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
