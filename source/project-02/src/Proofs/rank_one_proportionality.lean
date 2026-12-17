import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace ideal_image_rank_one_proportionality

open KaehlerDifferential

theorem derivation_nonzero_germ {B k : Type} [CommRing B] [Field k] [Algebra B k] (s : Set B)
    (hs : Ideal.span s = ⊤) : ∃ r ∈ s, algebraMap B k r ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span s ≤ RingHom.ker (algebraMap B k) :=
    Ideal.span_le.mpr fun r hr => RingHom.mem_ker.mpr (h r hr)
  rw [hs] at hle
  have h1 : (1 : B) ∈ RingHom.ker (algebraMap B k) := hle Submodule.mem_top
  simp at h1

theorem wedge_product_as_determinant {T k M : Type} [CommRing T] [Nontrivial T] [Field k] [Algebra T k]
    [AddCommGroup M] [Module T M] [Module.Free T M] (hr : Module.rank T M = 1)
    (ψ ψ' : M →ₗ[T] k) (x y : M) : ψ x * ψ' y = ψ y * ψ' x := by
  let b := Module.Free.chooseBasis T M
  have hc := Module.Free.rank_eq_card_chooseBasisIndex T M
  rw [hr] at hc
  obtain ⟨_, ⟨i⟩⟩ := Cardinal.eq_one_iff_unique.mp hc.symm
  have key : ∀ z : M, z = b.repr z i • b i := by
    intro z
    apply b.repr.injective
    ext j
    rw [Subsingleton.elim j i]
    simp
  have e : ∀ (φ : M →ₗ[T] k) (z : M), φ z = algebraMap T k (b.repr z i) * φ (b i) := by
    intro φ z
    conv_lhs => rw [key z]
    rw [map_smul, Algebra.smul_def]
  rw [e ψ x, e ψ' y, e ψ y, e ψ' x]
  ring

end ideal_image_rank_one_proportionality

theorem ideal_image_rank_one_proportionality : prop_a2_main_conjecture_and_valuation_frame := by
  intro _ A B k _ _ _ _ _ _ _ hloc d d' u f
  obtain ⟨s, hs, hP⟩ := hloc
  obtain ⟨r, hrs, hr⟩ := ideal_image_rank_one_proportionality.derivation_nonzero_germ (k := k) s hs
  have aeval_homogeneous_scaling_span_integrality_transcendence := hP r hrs
  rw [← IsScalarTower.algebraMap_eq A B (Localization.Away r)] at aeval_homogeneous_scaling_span_integrality_transcendence
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 A (Localization.Away r) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp aeval_homogeneous_scaling_span_integrality_transcendence
  let σ : Localization.Away r →+* k := IsLocalization.Away.lift r hr.isUnit
  let _ : Algebra (Localization.Away r) k := σ.toAlgebra
  have : IsScalarTower B (Localization.Away r) k :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq r hr.isUnit x).symm
  have : Nontrivial (Localization.Away r) := σ.domain_nontrivial
  have : Algebra.IsStandardSmooth A (Localization.Away r) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  have hrank : Module.rank (Localization.Away r) Ω[Localization.Away r⁄A] = 1 := by
    rw [Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1, Nat.cast_one]
  have : Algebra.FormallyEtale B (Localization.Away r) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.Away r) (Submonoid.powers r)
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale A B (Localization.Away r)
  have hd : ∀ (δ : Derivation A B k) (x : B), δ x =
      hbc.lift δ.liftKaehlerDifferential
        (KaehlerDifferential.D A (Localization.Away r) (algebraMap B _ x)) := by
    intro δ x
    rw [← KaehlerDifferential.map_D A A B (Localization.Away r) x, hbc.lift_eq,
      Derivation.liftKaehlerDifferential_comp_D]
  rw [hd d u, hd d' f, hd d f, hd d' u]
  exact ideal_image_rank_one_proportionality.wedge_product_as_determinant hrank _ _ _ _

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
