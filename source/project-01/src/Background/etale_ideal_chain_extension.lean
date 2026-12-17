import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.ideal_sheaf_pullback_iso
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def tale_localization_existence : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ideal_sheaf_convergence_condition k p A μ →
    (∀ x : ↥P, ideal_sheaf_order A x ≤ (μ : ℕ∞)) →
    ∀ (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData),
      tale_covering_condition p (H₁ :: N) → tale_covering_condition p (H₂ :: N) →
      ideal_sheaf_local_covering_condition k p A μ H₁ → ideal_sheaf_local_covering_condition k p A μ H₂ →
      ∃ (V : Scheme.{u}) (ψ₁ ψ₂ : V ⟶ P) (_ : AlgebraicGeometry.Etale ψ₁)
        (_ : AlgebraicGeometry.Etale ψ₂)
        (_ : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ p))
        (hft : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ p)),
        ψ₁ ≫ p = ψ₂ ≫ p ∧
        ideal_sheaf_vanishing_set A μ ⊆ Set.range ψ₁.base ∧
        ideal_sheaf_vanishing_set A μ ⊆ Set.range ψ₂.base ∧
        A.comap ψ₁ = A.comap ψ₂ ∧
        H₁.comap ψ₁ = H₂.comap ψ₂ ∧
        N.map (fun D => D.comap ψ₁) = N.map (fun D => D.comap ψ₂) ∧
        (@iterate_ideal_sheaf_op k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₁ =
          (@iterate_ideal_sheaf_op k _ _ V (ψ₁ ≫ p) hft (A.comap ψ₁) μ).subschemeι ≫ ψ₂

def chain_ideal_extension : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (V : Scheme.{u})
      (q : V ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
      [AlgebraicGeometry.LocallyOfFiniteType q]
      (A' : V.IdealSheafData) (μ : ℕ), 1 ≤ μ →
    ∀ (E' : List V.IdealSheafData) (u : tower_with_ideal_data q A' μ E'),
      (∀ i : ℕ, i ≤ u.length → AlgebraicGeometry.IsLocallyNoetherian (u.blowup_sequence_term i)) →
      (∀ i : ℕ, i < u.length → ∀ J : (u.blowup_sequence_term i).IdealSheafData,
        (((u.center i).support : Set ↥(u.blowup_sequence_term i)) ⊆ ((J.support : Set ↥(u.blowup_sequence_term i)))) →
        J ≤ u.center i) →
      ∃ c : ∀ i : ℕ, (u.blowup_sequence_term i).IdealSheafData,
        c 0 = (iterate_ideal_sheaf_op k q A' μ).comap u.isoZero.hom ∧
        (∀ i : ℕ, i < u.length →
          ideal_sheaf_data_comap (u.blowup_sequence_step i) (u.center i) * c (i + 1) =
            (c i).comap (u.blowup_sequence_step i)) ∧
        (∀ i : ℕ, i < u.length → c i ≤ u.center i)

namespace inductive_hypothesis_resolution

structure inductive_hypothesis_bundle_inductive_hypothesis_resolution : Prop where
  chain_ideal_ext : chain_ideal_extension.{u}
  ideal_membership_from_center_support : ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (s : T.ultrafilter_limit_homomorphism) (i : ℕ),
    i < s.length → ∀ x : ↥(s.blowup_sequence_term i),
      x ∈ (((s.center i).support : Set ↥(s.blowup_sequence_term i))) →
      (s.stratum_inclusion i).base x ∈ ideal_sheaf_vanishing_set T.ideal T.mult
  multiplicity_comap_smooth_smooth_ideal_main_results : ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
        [AlgebraicGeometry.LocallyOfFiniteType q],
      ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult →
      ideal_sheaf_power_condition T.base q (T.ideal.comap h) T.mult
  etale_dim_le_of_finite_dim : ∀ (V P : Scheme.{u}) (f : V ⟶ P) [AlgebraicGeometry.Etale f]
      [AlgebraicGeometry.IsLocallyNoetherian P],
      topologicalKrullDim ↥P < ⊤ → scheme_dim V ≤ scheme_dim P
  locally_noetherian_in_tower : ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (s : T.ultrafilter_limit_homomorphism) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.blowup_sequence_term i)
  main_result_122 : ideal_sheaf_comap_congruence_prop.{u}
  smooth_resolution_prop : ∀ (k : Type u) [Field k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      ∀ J : X.IdealSheafData,
        (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z
  localization_existence : tale_localization_existence.{u}
  tower_morphism_implies : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : blowup_sequence X')
      (s : blowup_sequence X), stratification_lift φ s' s →
      (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.blowup_sequence_term i))).Nonempty) →
      (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.blowup_sequence_term i))),
        (s.stratum_inclusion i).base x ∈ Set.range φ.base) →
      morphism_respects_complexes φ s' s
  ih_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.stratum_inclusion = q → (T.pullback_structure Y q h).good_hypotheses

end inductive_hypothesis_resolution

end ideal_sheaf_smooth_resolution

end
