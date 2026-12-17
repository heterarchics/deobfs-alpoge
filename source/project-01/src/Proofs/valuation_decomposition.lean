import Proofs.transcendence_conditions
import Proofs.witt_vector_derivations

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.oval_valuation_derivations
open MvPolynomial Set
open reduction_valuation_roth (witt_ideal)

theorem to_matrix : transcendence_main_conjectures.projection_finite_fiber_property := by
  intro k K _ _ _ _ _ σ _ _ z D G_composition ι _ ξ top _ tg O o m
  classical
  obtain ⟨q, hq⟩ := evaluation_2 o m
  have hI : ∀ F ∈ witt_ideal k ξ, aeval ξ F = 0 := fun F h => h
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := tg q fun F h => hq F (by rw [hI F h, map_zero]; exact zero_lt_one)
  choose F hF lift_upper_half_plane using global_map (witt_ideal k ξ) q (range J) fun w h s => left_kernel_of_one_minus_eps w h (_root_.funext fun a => s _ ⟨a, rfl⟩)
  obtain ⟨d, hd⟩ : ∃ d : MvPolynomial ι k, d = (Matrix.of fun i l : {i // i ∉ range J} => pderiv l.1 (F i)).det := ⟨_, rfl⟩
  have d1 : aeval q d = 1 := by
    rw [hd, AlgHom.map_det, ← Matrix.det_one (n := {i // i ∉ range J})]
    refine congrArg Matrix.det (Matrix.ext fun i l => (lift_upper_half_plane i l).trans ?_)
    rw [Matrix.one_apply]
  have v1 : O.valuation (aeval ξ d) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (pm o m d))
    (not_lt.1 fun h => one_ne_zero (d1.symm.trans (hq d h)))
  have unit_valuation_one_implies_isometry : ∀ i ∉ range J, ∃ G ∈ witt_ideal k ξ, aeval ξ (pderiv i G) = aeval ξ d ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l G) = 0 := fun i n => by
    obtain ⟨G, mG, e⟩ := coeff_natAbs_le_sum_bound (witt_ideal k ξ) hI (fun l : {i // i ∉ range J} => l.1) F hF ⟨i, n⟩
    exact ⟨G, mG, (e ⟨i, n⟩).trans ((if_pos rfl).trans (congrArg _ hd.symm)), fun l n' ne =>
      (e ⟨l, n'⟩).trans (if_neg fun r => ne (congrArg Subtype.val r).symm)⟩
  refine ⟨J, aeval ξ d, ⟨?_, unit_valuation_one_implies_isometry⟩, v1, derivation_approximation_framework.valuation_approximation_main.degree_bound_structure.derivation_preserves_transcendence_basis G_composition.2 (witt_vector_derivations_nonzero G_composition.3 top fun δ h i => ?_)⟩
  · rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨d, rfl⟩
  have hr : ∀ l ∈ range J, δ (ξ l) = 0 := by
    rintro _ ⟨a, rfl⟩
    exact h a
  by_cases r : i ∈ range J
  · exact hr i r
  obtain ⟨G, mG, e, e'⟩ := unit_valuation_one_implies_isometry i r
  refine hensel_derivative_val_one_factorization δ (hI G mG) i (e.trans_ne fun z => ?_) fun l ne => (em (l ∈ range J)).symm.imp (fun n => e' l n ne) (hr l)
  rw [z, map_zero] at v1
  exact zero_ne_one v1

end transcendence_main_conjectures.oval_valuation_derivations
