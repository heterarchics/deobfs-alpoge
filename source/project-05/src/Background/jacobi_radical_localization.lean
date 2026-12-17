import Mathlib
import Background.differential_ideal_closure
import Background.derivation_localization

universe u v w

namespace ideal_sheaf_smooth_resolution

variable {k : Type u} {S : Type v} {S' : Type w}

theorem jacobi_radical_map_inequality_one [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    (J : Ideal S) :
    Ideal.map (algebraMap S S') (derivation_closure_ideal k J) ≤
      derivation_closure_ideal k (Ideal.map (algebraMap S S') J) := by
  rw [Ideal.map_le_iff_le_comap, differential_ideal_le_iff]
  constructor
  · intro x hx
    refine Ideal.mem_comap.mpr ?_
    exact differential_ideal_contains_original k _ (Ideal.mem_map_of_mem (algebraMap S S') hx)
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h := derivation_maps_into_differential_ideal k (Ideal.map (algebraMap S S') J)
      (D.derivation_self_extend (S' := S') M) (Ideal.mem_map_of_mem (algebraMap S S') hx)
    rwa [Derivation.derivation_self_extend_spec] at h

private theorem derivation_preserves_jacobian_radical_image [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S)
    (D : Derivation k S' S') {a : S} (ha : a ∈ J) :
    D (algebraMap S S' a) ∈ Ideal.map (algebraMap S S') (derivation_closure_ideal k J) := by
  obtain ⟨m, D₀, hm⟩ := Derivation.derivation_clears_denominator_composed (R := k) M D
  refine (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp ?_
  rw [hm a]
  exact Ideal.mem_map_of_mem _ (derivation_maps_into_differential_ideal k J D₀ ha)

theorem jacobi_radical_map_inequality_two [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    derivation_closure_ideal k (Ideal.map (algebraMap S S') J) ≤
      Ideal.map (algebraMap S S') (derivation_closure_ideal k J) := by
  rw [differential_ideal_le_iff]
  refine ⟨Ideal.map_mono (differential_ideal_contains_original k J), ?_⟩
  intro D x hx
  rw [IsLocalization.mem_map_algebraMap_iff M S'] at hx
  obtain ⟨⟨a, m⟩, hax⟩ := hx
  have h1 : D (x * algebraMap S S' (m : S)) = D (algebraMap S S' (a : S)) := by rw [hax]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have hA : D (algebraMap S S' (a : S)) ∈ Ideal.map (algebraMap S S') (derivation_closure_ideal k J) :=
    derivation_preserves_jacobian_radical_image M J D a.2
  have h_pair_in_s_2 : algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) ∈
      Ideal.map (algebraMap S S') (derivation_closure_ideal k J) := Ideal.mul_mem_left _ _ hA
  have pair_in_set : algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) ∈
      Ideal.map (algebraMap S S') (derivation_closure_ideal k J) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (differential_ideal_contains_original k J a.2))
  have h3 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) ∈
      Ideal.map (algebraMap S S') (derivation_closure_ideal k J) := by
    have h2 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) =
        algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) -
          algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) := by
      linear_combination (algebraMap S S' (m : S)) * h1 - (D (algebraMap S S' (m : S))) * hax
    rw [h2]
    exact sub_mem h_pair_in_s_2 pair_in_set
  exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp
    ((Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp h3)

theorem jacobian_ideal_map_equality [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (derivation_closure_ideal k J) = derivation_closure_ideal k (Ideal.map (algebraMap S S') J) :=
  le_antisymm (jacobi_radical_map_inequality_one M J) (jacobi_radical_map_inequality_two M J)

theorem jacobian_power_ideal_map_equality [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (jacobic_iterate k r J) =
      jacobic_iterate k r (Ideal.map (algebraMap S S') J) := by
  induction r with
  | zero => rw [jacobic_iterate_zero, jacobic_iterate_zero]
  | succ r ih =>
      rw [jacobic_iterate_succ, jacobic_iterate_succ, ← ih, jacobian_ideal_map_equality M]

theorem jacobi_radical_commutes_with_away_localization [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (derivation_closure_ideal k J) = derivation_closure_ideal k (Ideal.map (algebraMap S S') J) :=
  jacobian_ideal_map_equality (Submonoid.powers g) J

theorem higher_jacobian_radical_commutes_with_away_localization [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (jacobic_iterate k r J) =
      jacobic_iterate k r (Ideal.map (algebraMap S S') J) :=
  jacobian_power_ideal_map_equality (Submonoid.powers g) r J

end ideal_sheaf_smooth_resolution
