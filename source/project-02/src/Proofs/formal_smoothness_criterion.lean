import Proofs.kaehler_differential_rank_2
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.kaehler_smoothness_stalks
open KaehlerDifferential smooth_proper_integral_curve

lemma finite_type_of_overpresented_algebra (R B : Type) [CommRing R] [CommRing B] [Algebra R B] {n : ℕ}
    (P : Algebra.Presentation R B (Fin (n + 1)) (Fin n)) : Algebra.FiniteType R B :=
  Algebra.FiniteType.of_surjective (MvPolynomial.aeval P.val)
    (fun x => ⟨P.σ x, P.aeval_val_σ x⟩)

variable (A R circuit_decomposition_def B S K E : Type) [CommRing A] [IsDomain A] [CommRing R] [CommRing circuit_decomposition_def] [CommRing B] [CommRing S]
  [IsLocalRing S] [IsDomain S] [Field K] [Field E]
  [Algebra A E] [Algebra E K] [Algebra A K] [IsScalarTower A E K] [IsFractionRing A E]
  [Algebra A circuit_decomposition_def] [Algebra circuit_decomposition_def K] [IsScalarTower A circuit_decomposition_def K] [Algebra.FormallyUnramified A circuit_decomposition_def]
  [Algebra R circuit_decomposition_def] [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
  [Algebra circuit_decomposition_def S] [IsScalarTower R circuit_decomposition_def S] [Algebra S K] [IsScalarTower circuit_decomposition_def S K] [IsFractionRing S K]

include A E in
theorem index_type_constructor (M : Submonoid R) [IsLocalization M circuit_decomposition_def] (q : Ideal B) [q.IsPrime] [IsLocalization.AtPrime S q]
    (hE : Module.finrank K Ω[K⁄E] = 1) (rank : derivation_interpolation_data.frobenius_energy_measure) (sub : derivation_interpolation_data.local_smoothness_from_nonzero_derivation)
    (d : Derivation R B B) (hd : derivation_is_jacobian d) :
    Algebra.FormallySmooth circuit_decomposition_def S ↔ ∃ b, d b ∉ q := by
  have : Algebra.FormallyEtale R circuit_decomposition_def := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallyEtale B S := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  obtain ⟨n, P, hP⟩ := hd
  have : Algebra.FiniteType R B := finite_type_of_overpresented_algebra R B P
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S q.primeCompl
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R B S
  constructor
  · intro hs
    by_contra hno
    push Not at hno
    let inverse_complexity_factor := LinearEquiv.ofBijective _ (kaehler_map_bijective_formally_unramified R circuit_decomposition_def S)
    have : Module.Finite S Ω[S⁄circuit_decomposition_def] := Module.Finite.equiv inverse_complexity_factor
    have hK : Module.finrank K Ω[K⁄circuit_decomposition_def] = 1 := by
      rw [← (LinearEquiv.ofBijective _ (kaehler_map_bijective_formally_unramified A circuit_decomposition_def K)).finrank_eq]
      exact finrank_omega_transitivity A E K hE
    obtain ⟨ω, hω⟩ := omega_cyclic_formally_smooth circuit_decomposition_def S K hK
    obtain ⟨ω', h_omega_ge_half⟩ := inverse_complexity_factor.surjective ω
    have hcyc : ∀ x : Ω[S⁄R], ∃ c : S, x = c • ω' := by
      intro x
      obtain ⟨c, hc⟩ := hω (inverse_complexity_factor x)
      exact ⟨c, inverse_complexity_factor.injective (by rw [map_smul, h_omega_ge_half, hc])⟩
    let _ : Algebra B (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap B S)).toAlgebra
    let _ : Algebra R (IsLocalRing.ResidueField S) := ((algebraMap S _).comp (algebraMap R S)).toAlgebra
    have : IsScalarTower B S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower R B (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq (fun x => by
      change (algebraMap S _) (algebraMap R S x) = (algebraMap S _) (algebraMap B S (algebraMap R B x))
      rw [IsScalarTower.algebraMap_apply R B S x])
    obtain ⟨d₁, d₂, u, f, kernel_nonzero⟩ := rank R B d ⟨n, P, hP⟩ (IsLocalRing.ResidueField S) (fun b => by
      change IsLocalRing.residue S (algebraMap B S (d b)) = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff S q]
      exact hno b)
    obtain ⟨D₁, obtain_extra⟩ := cast_succ_2 R B S _ d₁
    obtain ⟨D₂, d_bound⟩ := cast_succ_2 R B S _ d₂
    apply kernel_nonzero
    have := derivation_product_cyclic_omega R S _ ω' hcyc D₁ D₂ (algebraMap B S u) (algebraMap B S f)
    rwa [obtain_extra, obtain_extra, d_bound, d_bound] at this
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := sub R B d ⟨n, P, hP⟩ q inferInstance ⟨b, hb⟩
    have := aeval_homogeneous_scaling_span_integrality_transcendence.isStandardSmooth
    have hu : IsUnit (algebraMap B S r) := IsLocalization.map_units S (⟨r, hr⟩ : q.primeCompl)
    let _ : Algebra (Localization.Away r) S := (IsLocalization.Away.lift r hu).toAlgebra
    have : IsScalarTower B (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      change algebraMap B S x = IsLocalization.lift _ (algebraMap B _ x)
      rw [IsLocalization.lift_eq])
    have : IsScalarTower R (Localization.Away r) S := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply R B (Localization.Away r) x,
        ← IsScalarTower.algebraMap_apply B (Localization.Away r) S, ← IsScalarTower.algebraMap_apply R B S])
    have : Algebra.FormallyEtale B (Localization.Away r) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
    have : Algebra.FormallyEtale (Localization.Away r) S := Algebra.FormallyEtale.of_restrictScalars (R := B)
    have : Algebra.FormallySmooth R S := Algebra.FormallySmooth.comp R (Localization.Away r) S
    exact Algebra.FormallySmooth.localization_base M

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.kaehler_smoothness_stalks
