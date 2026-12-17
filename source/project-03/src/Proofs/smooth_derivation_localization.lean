module
public import Proofs.smooth_algebra_conductor_lift
public import Proofs.derivation_lift

@[expose] public section

namespace derivation_lift_etale_smooth

theorem smooth_of_derivation_localization_criterion {k P C ι : Type*} [CommRing k] [CommRing P] [CommRing C]
    [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    [Algebra.FinitePresentation P C]
    (D : ι → Derivation k P P) (E : ι → Derivation k C C)
    (hE : ∀ i p, E i (algebraMap P C p) = algebraMap P C (D i p))
    (T : Submonoid C) (C' : Type*) [CommRing C'] [Algebra C C'] [Algebra P C']
    [IsScalarTower P C C'] [IsLocalization T C'] [Algebra.FormallySmooth P C']
    (hT : ∀ J : Ideal C, (∀ i, ∀ c ∈ J, E i c ∈ J) → (∃ t ∈ T, t ∈ J) → J = ⊤) :
    Algebra.Smooth P C := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType P C)
  let : Algebra (MvPolynomial (Fin n) P) C := φ.toRingHom.toAlgebra
  have : IsScalarTower P (MvPolynomial (Fin n) P) C :=
    IsScalarTower.of_algebraMap_eq fun p ↦ (φ.commutes p).symm
  have : Algebra.Smooth P (MvPolynomial (Fin n) P) := {}
  have hφ' : Function.Surjective (algebraMap (MvPolynomial (Fin n) P) C) := hφ
  choose E' e_le_c h_lift_compat using fun i ↦ derivation_lift_compatibility_derivation_lift_etale_smooth φ hφ (D i) (E i) (hE i)
  set I := RingHom.ker (algebraMap (MvPolynomial (Fin n) P) C)
  set J₀ := cotangent_derivation_ideal P I
  have hJ₀ : ∀ i, ∀ s ∈ J₀, E' i s ∈ J₀ := fun i s hs ↦
    conductor_stable_under_derivation (E' i) (fun p ↦ ⟨D i p, (e_le_c i p).symm⟩)
      (fun f hf ↦ by
        change φ (E' i f) = 0
        rw [h_lift_compat, show φ f = 0 from hf, map_zero])
      hs
  have left_kernel_of_one_minus_eps : J₀.map φ = ⊤ := by
    refine hT _ (fun i c hc ↦ ?_) ?_
    · obtain ⟨s, hs, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp hc
      rw [← h_lift_compat]
      exact Ideal.mem_map_of_mem φ (hJ₀ i s hs)
    · obtain ⟨c, hc, h_case⟩ := smooth_algebra_localization_element_in_submonoid (P := P) hφ' T C'
      exact ⟨_, h_case, Ideal.mem_map_of_mem φ hc⟩
  obtain ⟨s, hs, hs1⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp
    (left_kernel_of_one_minus_eps ▸ Submodule.mem_top : (1 : C) ∈ J₀.map φ)
  have h1 : (1 : MvPolynomial (Fin n) P) ∈ J₀ := by
    have hI : 1 - s ∈ I := by
      change φ (1 - s) = 0
      rw [map_sub, hs1, map_one, sub_self]
    simpa using J₀.add_mem hs (ideal_le_conductor I hI)
  have := formally_smooth_transfer_derivation_lift_etale_smooth hφ' h1
  exact {}

end derivation_lift_etale_smooth
