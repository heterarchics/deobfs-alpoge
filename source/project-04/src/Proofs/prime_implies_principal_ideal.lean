module
public import Proofs.kahler_differential_scheme_2

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry

attribute [-instance] V_structure.charZero_instance_V_K

theorem implies_principal_ideal_from_prime_generation : implies_principal_ideal_from := by
  intro hz b
  obtain ⟨h, hpre, delta_bound_hypothesis, germ_eq_f⟩ := hz b
  refine ⟨h, ?_, germ_eq_f⟩
  rw [vanishing_ideal_sheaf_data, Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine (congrArg PrimeSpectrum.vanishingIdeal hpre).trans ?_
  rw [← PrimeSpectrum.zeroLocus_span]
  exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical (Ideal.span {h})).trans delta_bound_hypothesis.radical

end bounded_height_framework.V.extended_scheme_height_properties
