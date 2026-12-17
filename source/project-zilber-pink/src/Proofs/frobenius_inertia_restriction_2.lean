import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.galois_fixed_field_degree
import Proofs.frobenius_uniqueness
import Proofs.frobenius_prime_counting

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma restrict_scalars_in_zpowers (σ : Gal(L/K)) (g : Gal(L/fixed_field_of_zpowers σ)) :
    g.restrictScalars K ∈ Subgroup.zpowers σ := by
  have h : g.restrictScalars K ∈ (fixed_field_of_zpowers σ).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact g.commutes ⟨y, hy⟩
  have h2 : (fixed_field_of_zpowers σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  rwa [h2] at h

private lemma restrict_scalars_action_on_ideal (σ : Gal(L/K)) (g : Gal(L/fixed_field_of_zpowers σ)) (Q : Ideal (𝓞 L)) :
    g • Q = (g.restrictScalars K) • Q := rfl

private lemma stabilizer_is_top_under_frobenius (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/fixed_field_of_zpowers σ) Q = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [MulAction.mem_stabilizer_iff, restrict_scalars_action_on_ideal]
  have h := restrict_scalars_in_zpowers σ g
  rw [← frob_stabilizer_is_zpowers hI hσ] at h
  exact MulAction.mem_stabilizer_iff.mp h

private lemma inertia_trivial_in_fixed_field (σ : Gal(L/K)) (Q : Ideal (𝓞 L))
    (hI : Q.inertia Gal(L/K) = ⊥) :
    Q.inertia Gal(L/fixed_field_of_zpowers σ) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have h : g.restrictScalars K ∈ Q.inertia Gal(L/K) := by
    rw [Ideal.mem_inertia] at hg ⊢
    exact hg
  rw [hI, Subgroup.mem_bot] at h
  ext y
  exact congrArg (fun τ : Gal(L/K) => τ y) h

private lemma inertia_degree_equals_order_of_frobenius (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 (fixed_field_of_zpowers σ)) = orderOf σ := by
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/fixed_field_of_zpowers σ))
    (Q.under (𝓞 (fixed_field_of_zpowers σ))) Q
  rw [stabilizer_is_top_under_frobenius σ Q hI hσ, inertia_trivial_in_fixed_field σ Q hI, Subgroup.card_top, Subgroup.card_bot,
    one_mul, card_gal_fixed_field_eq_order] at h
  exact h.symm

private lemma inertia_degree_one_over_base (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    (Q.under (𝓞 (fixed_field_of_zpowers σ))).inertiaDeg (𝓞 K) = 1 := by
  have ht := Ideal.inertiaDeg_tower (R := 𝓞 K) (Q.under (𝓞 (fixed_field_of_zpowers σ))) Q
  rw [inertia_degree_equals_order_of_frobenius σ Q hI hσ, ← frob_order_eq_inertia_degree_v2 hI hσ] at ht
  have hpos : 0 < orderOf σ := orderOf_pos σ
  exact (Nat.eq_of_mul_eq_mul_right hpos (ht.symm.trans (one_mul _).symm))

private lemma abs_norm_preserved_under_restriction (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Ideal.absNorm (Q.under (𝓞 (fixed_field_of_zpowers σ))) = Ideal.absNorm (Q.under (𝓞 K)) := by
  have h := Ideal.absNorm_pow_inertiaDeg ((Q.under (𝓞 (fixed_field_of_zpowers σ))).under (𝓞 K))
    (Q.under (𝓞 (fixed_field_of_zpowers σ)))
  rw [inertia_degree_one_over_base σ Q hI hσ, pow_one, Ideal.under_under] at h
  exact h.symm

theorem abs_norm_height_one_spectrum_preserved {σ : Gal(L/K)} {x : ℝ} {Q : HeightOneSpectrum (𝓞 L)}
    (hQ : Q ∈ inertia_trivial_arith_frob_bounded_set σ x) :
    Ideal.absNorm (restrict_height_one_spectrum (fixed_field_of_zpowers σ) Q).asIdeal = Ideal.absNorm (Q.asIdeal.under (𝓞 K)) := by
  have := Q.isMaximal
  exact abs_norm_preserved_under_restriction σ Q.asIdeal hQ.1 hQ.2.1

theorem maps_to_bounded_frobenius_set (σ : Gal(L/K)) (x : ℝ) :
    Set.MapsTo (restrict_height_one_spectrum (fixed_field_of_zpowers σ)) (inertia_trivial_arith_frob_bounded_set σ x)
      {w | w ∈ arith_frob_set (gal_of_fixed_field σ) ∧ (Ideal.absNorm w.asIdeal : ℝ) ≤ x} := by
  intro Q hQ
  have := Q.isMaximal
  have habs := abs_norm_height_one_spectrum_preserved hQ
  refine ⟨⟨Q.asIdeal, Q.isMaximal, rfl, inertia_trivial_in_fixed_field σ Q.asIdeal hQ.1, ?_⟩, ?_⟩
  · intro y
    have hc : Nat.card (𝓞 (fixed_field_of_zpowers σ) ⧸ Q.asIdeal.under (𝓞 (fixed_field_of_zpowers σ))) =
        Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := by
      rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        ← Ideal.absNorm_apply]
      exact habs
    have hy : (MulSemiringAction.toAlgHom (𝓞 (fixed_field_of_zpowers σ)) (𝓞 L) (gal_of_fixed_field σ)) y =
        (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ) y := by
      apply RingOfIntegers.ext
      exact gal_of_fixed_field_acts_as_sigma σ (y : L)
    rw [hy, hc]
    exact hQ.2.1 y
  · rw [habs]
    exact hQ.2.2

theorem inj_on_frobenius_map (σ : Gal(L/K)) (x : ℝ) :
    Set.InjOn (restrict_height_one_spectrum (fixed_field_of_zpowers σ)) (inertia_trivial_arith_frob_bounded_set σ x) := by
  intro Q₁ hQ₁ Q₂ _ h
  have := Q₁.isMaximal
  have hw : Q₁.asIdeal.under (𝓞 (fixed_field_of_zpowers σ)) = Q₂.asIdeal.under (𝓞 (fixed_field_of_zpowers σ)) :=
    congrArg HeightOneSpectrum.asIdeal h
  have : Q₂.asIdeal.LiesOver (Q₁.asIdeal.under (𝓞 (fixed_field_of_zpowers σ))) := ⟨hw⟩
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Q₁.asIdeal.under (𝓞 (fixed_field_of_zpowers σ))) Q₁.asIdeal Q₂.asIdeal Gal(L/fixed_field_of_zpowers σ)
  have hs : g ∈ MulAction.stabilizer Gal(L/fixed_field_of_zpowers σ) Q₁.asIdeal := by
    rw [stabilizer_is_top_under_frobenius σ Q₁.asIdeal hQ₁.1 hQ₁.2.1]
    exact Subgroup.mem_top g
  rw [MulAction.mem_stabilizer_iff.mp hs] at hg
  exact HeightOneSpectrum.ext hg

end

end artin_l_function_frobenius
end invariant_function_structure
