module
public import Proofs.specialization_congruence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open NumberField IsDedekindDomain

theorem main_result_126 : finite_place_valuation_property := by
  intro F _ _ w
  refine ⟨NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal, fun x hx => ?_⟩
  have frame_derivative_formula : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero frame_derivative_formula).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ frame_derivative_formula, NNReal.coe_zpow, NNReal.coe_natCast]

end bounded_height_framework.V.height_bound_assembly
