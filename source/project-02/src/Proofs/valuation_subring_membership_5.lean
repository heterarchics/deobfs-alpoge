import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

theorem valuation_subring_membership_iff_finite_place_le_one_field_extension_valuation_3 : valuation_subring_membership_iff_finite_place_le_one_field_extension_valuation_2 := by
  intro F _ _ l a
  rw [Valuation.mem_valuationSubring_iff, NumberField.FinitePlace.mk_apply,
    NumberField.FinitePlace.norm_embedding]
  simp [NumberField.HeightOneSpectrum.adicAbv, IsDedekindDomain.HeightOneSpectrum.adicAbv,
    IsDedekindDomain.HeightOneSpectrum.adicAbvDef,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

end bounded_height_framework.smooth_proper_integral_curve
