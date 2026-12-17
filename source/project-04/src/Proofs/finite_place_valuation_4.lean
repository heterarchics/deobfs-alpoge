module
public import Proofs.specialization_congruence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open NumberField IsDedekindDomain

theorem main_result_47 : finite_place_valuation_property := by
  intro F _ _ w
  refine ⟨NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal, fun x hx => ?_⟩
  have fatou_component : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero fatou_component).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ fatou_component, NNReal.coe_zpow, NNReal.coe_natCast]

end bounded_height_framework.V.height_bound_assembly
