module
public import Proofs.galois_height_averaging
public import Proofs.inertia_ramification_index

@[expose] public section

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.subalgebra_extension_existence

theorem galois_element_membership {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : well_typed_assignment L)
    (g : L ≃ₐ[ℚ] L) (hg : valuation_approximately_fixed w g) : g ∈ inertia_subgroup_witt_coefficient_bounds w := by
  intro x
  have h2 := hg _ (w.valuation_le_one (K := L) x)
  have e : g (algebraMap (𝓞 L) L x) - algebraMap (𝓞 L) L x = algebraMap (𝓞 L) L (g • x - x) := by
    rw [map_sub]; rfl
  rw [e] at h2
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w _).mp h2

theorem main_result_80 : automorphism_power_fixes_valuation_elements_algebraic_height_bounds_5_2 := by
  intro L F _ _ _ _ _ σ w P q γ over_field hgen complex_sign_to_zmod2 y
  letI : Algebra F L := σ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  haveI : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  haveI : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) F L
  have hlo : P.asIdeal = w.asIdeal.under (𝓞 F) := by
    ext z
    change _ ↔ algebraMap (𝓞 F) (𝓞 L) z ∈ w.asIdeal
    have e : σ (algebraMap (𝓞 F) F z) = algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) z) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 F) F L]; rfl
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P z,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w, complex_sign_to_zmod2, e]
  haveI : w.asIdeal.LiesOver P.asIdeal := ⟨hlo⟩
  have add_order_eq_n := valuation_via_ramification_index w P (q : F)
  rw [map_natCast, valuation_of_rational_integer w q over_field, ramification_index_eq_decomposition_group_card_int] at add_order_eq_n
  have hcard : Nat.card (w.asIdeal.inertia (L ≃ₐ[F] L)) = P.asIdeal.ramificationIdx' w.asIdeal := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal w.asIdeal (L ≃ₐ[F] L),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) P.asIdeal w.asIdeal]
  have he : (P.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
  let ρ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) :=
    { toFun := fun g => g.restrictScalars ℚ, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hρ : Function.Injective ρ := AlgEquiv.restrictScalars_injective ℚ
  let J := (w.asIdeal.inertia (L ≃ₐ[F] L)).map ρ
  have h_commutator_shift : J ≤ Subgroup.zpowers γ := by
    rintro _ ⟨g, hg, rfl⟩
    exact hgen.2 _ (galois_action_preserves_lies_over w _ fun x => hg x)
  have h_depends_on_3 : Subgroup.zpowers γ = inertia_subgroup_witt_coefficient_bounds w :=
    le_antisymm ((Subgroup.zpowers_le).mpr (galois_element_membership w γ hgen.1))
      fun g hg => hgen.2 g (galois_action_preserves_lies_over w g hg)
  have h_intro_21 : Nat.card (Subgroup.zpowers γ) = Nat.card (inertia_subgroup_witt_coefficient_bounds w) := by rw [h_depends_on_3]
  haveI : (J.subgroupOf (Subgroup.zpowers γ)).Normal := Subgroup.normal_of_comm _
  have hidx := Subgroup.card_mul_index (J.subgroupOf (Subgroup.zpowers γ))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h_commutator_shift).toEquiv, Subgroup.card_map_of_injective hρ, hcard,
    h_intro_21] at hidx
  have hk : (to_fin_conversion P (q : F)).toNat = (J.subgroupOf (Subgroup.zpowers γ)).index := by
    have h1 : to_fin_conversion P (q : F) = ((J.subgroupOf (Subgroup.zpowers γ)).index : ℤ) := by
      refine mul_left_cancel₀ he ?_
      rw [to_fin_conversion, ← add_order_eq_n, ← hidx]
      push_cast; ring
    rw [h1, Int.toNat_natCast]
  have hmem := Subgroup.pow_index_mem (J.subgroupOf (Subgroup.zpowers γ))
    (⟨γ, Subgroup.mem_zpowers γ⟩ : Subgroup.zpowers γ)
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow] at hmem
  obtain ⟨g, -, hg⟩ := Subgroup.mem_map.mp hmem
  rw [hk, ← hg]
  exact g.commutes y

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
