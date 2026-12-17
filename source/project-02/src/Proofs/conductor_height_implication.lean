import Proofs.valuation_ring_integral_closure
import Proofs.finite_place_log_bound

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

theorem field_implication_to_valuation_ring_integral_closure_8 : field_implication_to_valuation_ring_integral_closure_7 := by
  classical
  intro f_is_additive image conjunction_2 g r ε B hg h0 h1 form F E K _ _ _ _ _ _ _ j S hr genus_2 t good m hm
  obtain ⟨def_X, reduce⟩ := conjunction_2 F K g j hg genus_2 t
  have hpos : 0 < small g := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small g) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  have key := image E m _ _ (form F E hr _ (S ∪ hT.toFinset) def_X (fun w hw => by
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) (good w hw.1)) m hm)
  have hsum : sum_log_abs_norm_places ((S ∪ hT.toFinset : Finset _) : Set (FinitePlace F)) ≤
      sum_log_abs_norm_places (S : Set (FinitePlace F)) + r * small g := by
    have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
      S.finite_toSet hT
    have hi := (f_is_additive.1 F (S ∩ {w : FinitePlace F | w (small g) ≠ 1}) ∅).1
    have hb := adelic_transcendence_setup.finite_place_bound.sum_log_bound_finite_places (small g) hpos hT
    have hl : (finrank ℚ F : ℝ) * Real.log (small g) ≤ r * small g :=
      mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
        (Nat.cast_nonneg _)
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    unfold sum_log_abs_norm_places at hi hb ⊢
    linarith
  intro n η a b h₁ h₂ h₃ h₄ h₅
  refine (key n η a b h₁ h₂ h₃ h₄ h₅).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (0 : ℝ) ≤ r * small g := by positivity
  nlinarith

end bounded_height_framework.height_bound_conjectures_2.Field
