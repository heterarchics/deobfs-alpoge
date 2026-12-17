module
public import Proofs.arithmetic_equidistribution_2
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.distance_completeness.valuation_subring_stalk_existence

variable {X : Scheme.{0}} [IsIntegral X]

private theorem germ_to_function_field_is_regular {U : X.Opens} [Nonempty U] (b : Γ(X, U))
    {x : X} (hx : x ∈ U) : is_function_field_element x (X.germToFunctionField U b) :=
  ⟨X.presheaf.germ U x hx b, Scheme.algebraMap_germ_eq_germToFunctionField X hx b⟩

private def prime_spectrum_from_valuation_subring {U : X.Opens} [Nonempty U] (O : ValuationSubring X.functionField)
    (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O) : PrimeSpectrum Γ(X, U) :=
  ⟨(maximalIdeal O).comap ((X.germToFunctionField U).hom.codRestrict O.toSubring hO),
    Ideal.comap_isPrime _ _⟩

private theorem membership_in_valuation_ideal_iff_val_lt_one {U : X.Opens} [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (b : Γ(X, U)) :
    b ∈ (prime_spectrum_from_valuation_subring O hO).asIdeal ↔ O.valuation (X.germToFunctionField U b) < 1 :=
  O.valuation_lt_one_iff ⟨_, hO b⟩

private theorem stalk_map_is_regular_for_affine_open {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (hy : hU.fromSpec (prime_spectrum_from_valuation_subring O hO) ∈ U) :
    valuation_dominance_condition_main_multivariable_approximation O
      (algebraMap (X.presheaf.stalk (hU.fromSpec (prime_spectrum_from_valuation_subring O hO))) X.functionField) := by
  set p := prime_spectrum_from_valuation_subring O hO
  set x : U := ⟨hU.fromSpec p, hy⟩
  change valuation_dominance_condition_main_multivariable_approximation O (algebraMap (X.presheaf.stalk (x : X)) X.functionField)
  let : Algebra Γ(X, U) (X.presheaf.stalk (x : X)) := (X.presheaf.germ U x x.2).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p.asIdeal :=
    hU.isLocalization_stalk' p hy
  have height_invariance_under_field_embedding : ∀ b : Γ(X, U), algebraMap (X.presheaf.stalk (x : X)) X.functionField
      (algebraMap Γ(X, U) _ b) = X.germToFunctionField U b :=
    fun b => Scheme.algebraMap_germ_eq_germToFunctionField X hy b
  have complex_sign_to_zmod2 : ∀ (r : Γ(X, U)) (s : p.asIdeal.primeCompl),
      O.valuation (algebraMap (X.presheaf.stalk (x : X)) X.functionField
        (IsLocalization.mk' _ r s)) = O.valuation (X.germToFunctionField U r) := by
    intro r s
    have hs : O.valuation (X.germToFunctionField U s) = 1 := by
      rcases O.valuation_lt_one_or_eq_one ⟨_, hO s⟩ with h | h
      · exact absurd ((membership_in_valuation_ideal_iff_val_lt_one O hO s).mpr h) s.2
      · exact h
    have hspec := congrArg (fun a => O.valuation
      (algebraMap (X.presheaf.stalk (x : X)) X.functionField a))
      (IsLocalization.mk'_spec (X.presheaf.stalk (x : X)) r s)
    simp only [map_mul, height_invariance_under_field_embedding] at hspec
    rw [hs, mul_one] at hspec
    exact hspec
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [← O.valuation_le_one_iff, complex_sign_to_zmod2]
    exact O.valuation_le_one ⟨_, hO r⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [complex_sign_to_zmod2]
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (S := X.presheaf.stalk (x : X))
      (I := p.asIdeal)] at ha
    exact (membership_in_valuation_ideal_iff_val_lt_one O hO r).mp ha

end bounded_height_framework.distance_completeness.valuation_subring_stalk_existence

namespace bounded_height_framework.distance_completeness

theorem valuation_subring_stalk_existence_trivial : valuation_subring_stalk_existence := by
  intro k _ V U O ⟨x₀, hx₀⟩ hO
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have h_comap_bound : ∀ b : Γ(V.X, U.1), V.X.germToFunctionField U.1 b ∈ O := fun b =>
    hO _ fun x hx => valuation_subring_stalk_existence.germ_to_function_field_is_regular b hx
  have hU : IsAffineOpen U.1 := U.2
  have hy : hU.fromSpec (valuation_subring_stalk_existence.prime_spectrum_from_valuation_subring O h_comap_bound) ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  exact ⟨_, hy, valuation_subring_stalk_existence.stalk_map_is_regular_for_affine_open hU O h_comap_bound hy⟩

end bounded_height_framework.distance_completeness
