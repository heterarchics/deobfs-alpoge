import Proofs.nondegenerate_polynomial
import Proofs.homogeneous_ideal_membership

noncomputable section

open MvPolynomial Filter Topology

namespace derivation_frame_existence.spectral_sl2_analytic

theorem theorem_composition : coefficient_height_control → nondegenerate_implies_isolated_zero → local_invariant_is_global := by
  intro sz sum_is_type_fn n d r d1 loc F G hF hG
  have hζ : (G - F).IsHomogeneous d := hG.1.sub hF.1
  have hs : ∀ t : ℂ, (t • (G - F)).IsHomogeneous d := fun t => (homogeneousSubmodule _ ℂ d).smul_mem t hζ
  have iso : ∀ t : ℂ, periodicity_data d (F + t • (G - F)) ↔ ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i F + t • pderiv i (G - F)) = 0) → x = 0 := fun t => by
    simp only [← Derivation.map_smul, ← map_add]
    exact (and_iff_right (hF.1.add (hs t))).trans (sum_is_type_fn n d _ d1 (hF.1.add (hs t))).1
  have f := rational_or_closure_prop.fin (fun i => hF.1.pderiv (i := i)) (fun i => hζ.pderiv (i := i)) ((sum_is_type_fn n d F d1 hF.1).2 ((sum_is_type_fn n d F d1 hF.1).1.1 hF.2))
  simp only [← iso] at f
  have := (f.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected.constant
    (f := fun t => r (F + t • (G - F))) (x := 0) (y := 1) (fun t ht => by
      obtain ⟨δ, δ0, h⟩ := loc _ (not_not.1 ht)
      have c : Continuous fun s : ℂ => ‖s - t‖ * size (G - F) := by fun_prop
      refine ((continuousAt_const (y := r (F + t • (G - F)))).congr
        ((c.continuousAt.eventually_lt_const (by simpa using δ0)).mono fun s l => ?_)).continuousWithinAt
      have := h _ (hs (s - t)) ((((sz n d).1 _ 0 _ 0).2.2).trans_lt l)
      rw [add_assoc, ← add_smul, add_sub_cancel] at this
      exact this.symm) (not_not.2 (by simpa using hF)) (not_not.2 (by simpa using hG))
  simpa using this

end derivation_frame_existence.spectral_sl2_analytic
