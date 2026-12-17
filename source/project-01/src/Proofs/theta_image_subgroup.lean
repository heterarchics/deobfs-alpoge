module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open Module

namespace theta_image_subgroup

variable {E H : Type} [Field E] [Algebra dual_algebraic_closure_Q E] [AddCommGroup H] (Θ : galois_module_structure_dual_space_heights E H)

private theorem theta_t_zero_eq_one : Θ.t 0 = 1 := by
  ext x
  obtain ⟨y, rfl⟩ := (Θ.t 0).surjective x
  have h := Θ.moderate_growth_add 0 0 y
  rw [add_zero] at h
  rw [AlgEquiv.one_apply]
  exact h.symm

private theorem theta_t_additive_to_multiplicative (a b : H) : Θ.t (a + b) = Θ.t a * Θ.t b := AlgEquiv.ext (Θ.moderate_growth_add a b)

private theorem theta_t_negation_to_inverse (a : H) : Θ.t (-a) = (Θ.t a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← theta_t_additive_to_multiplicative, neg_add_cancel, theta_t_zero_eq_one])

private theorem theta_t_injective_theta_image_subgroup : Function.Injective Θ.t := by
  intro a b h
  have h1 : ∀ x, Θ.t (a - b) x = x := fun x => by
    rw [sub_eq_add_neg, theta_t_additive_to_multiplicative, theta_t_negation_to_inverse, h, mul_inv_cancel, AlgEquiv.one_apply]
  exact sub_eq_zero.mp (Θ.faithful _ h1)

private def theta_image_subgroup_2 (G : AddSubgroup H) : Subgroup (E ≃ₐ[dual_algebraic_closure_Q] E) where
  carrier := Set.range fun a : G => Θ.t a
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [theta_t_additive_to_multiplicative]⟩
  one_mem' := ⟨0, by simp [theta_t_zero_eq_one]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp [theta_t_negation_to_inverse]⟩

private theorem theta_image_subgroup_membership {G : AddSubgroup H} {σ : E ≃ₐ[dual_algebraic_closure_Q] E} :
    σ ∈ theta_image_subgroup_2 Θ G ↔ ∃ a ∈ G, Θ.t a = σ := by
  show (∃ a : G, Θ.t a = σ) ↔ _
  exact ⟨fun ⟨a, h⟩ => ⟨a, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

private def theta_image_subgroup_equiv (G : AddSubgroup H) : G ≃ theta_image_subgroup_2 Θ G :=
  Equiv.ofBijective (fun a => ⟨Θ.t a, (theta_image_subgroup_membership Θ).mpr ⟨a, a.2, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (theta_t_injective_theta_image_subgroup Θ (congrArg Subtype.val h)), fun ⟨σ, hσ⟩ => by
      obtain ⟨a, ha, rfl⟩ := (theta_image_subgroup_membership Θ).mp hσ
      exact ⟨⟨a, ha⟩, rfl⟩⟩

private theorem fixed_points_theta_characterization {G : AddSubgroup H} {x : E} :
    x ∈ FixedPoints.subfield (theta_image_subgroup_2 Θ G) E ↔ ∀ a ∈ G, Θ.t a x = x := by
  change x ∈ MulAction.fixedPoints (theta_image_subgroup_2 Θ G) E ↔ _
  simp only [MulAction.mem_fixedPoints, Subtype.forall, Subgroup.mk_smul, AlgEquiv.smul_def]
  constructor
  · intro h a ha
    exact h _ ((theta_image_subgroup_membership Θ).mpr ⟨a, ha, rfl⟩)
  · intro h σ hσ
    obtain ⟨a, ha, rfl⟩ := (theta_image_subgroup_membership Θ).mp hσ
    exact h a ha

private theorem fixed_points_degree_equals_card [Finite H] (G : AddSubgroup H) :
    finrank (FixedPoints.subfield (theta_image_subgroup_2 Θ G) E) E = Nat.card G := by
  have : Finite (theta_image_subgroup_2 Θ G) := Finite.of_equiv G (theta_image_subgroup_equiv Θ G)
  have := Fintype.ofFinite (theta_image_subgroup_2 Θ G)
  rw [FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (theta_image_subgroup_equiv Θ G).symm]

private theorem fixed_subalgebra_finrank_eq_card [Finite H] {G : AddSubgroup H} {F : Type} [Field F] [Algebra F E]
    (j : F →+* E) (h_j_le_e : algebraMap F E = j) (hj : ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x) :
    finrank F E = Nat.card G := by
  have hmem : ∀ x, j x ∈ FixedPoints.subfield (theta_image_subgroup_2 Θ G) E := fun x =>
    (fixed_points_theta_characterization Θ).mpr ((hj (j x)).mp ⟨x, rfl⟩)
  let i : F ≃+* FixedPoints.subfield (theta_image_subgroup_2 Θ G) E :=
    RingEquiv.ofBijective (j.codRestrict _ hmem) ⟨fun x y h => j.injective (congrArg Subtype.val h),
      fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := (hj y).mpr ((fixed_points_theta_characterization Θ).mp hy)
        exact ⟨x, rfl⟩⟩
  rw [Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, h_j_le_e]; rfl),
    fixed_points_degree_equals_card]

end theta_image_subgroup

open theta_image_subgroup in
public theorem dual_prop_alias_b_dual_space_heights_2 : dual_prop_alias_b_dual_space_heights_3 := by
  unfold dual_prop_alias_b_dual_space_heights_3 theta_image_subgroup dual_forall
  intro E H _ _ _ _ Θ
  refine ⟨fun G => ⟨IntermediateField.fixedField (theta_image_subgroup_2 Θ G), fun x => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨y, rfl⟩ a ha
      have hy := y.2
      rw [IntermediateField.mem_fixedField_iff] at hy
      exact hy _ ((theta_image_subgroup_membership Θ).mpr ⟨a, ha, rfl⟩)
    · intro h
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨a, ha, rfl⟩ := (theta_image_subgroup_membership Θ).mp hσ
      exact h a ha
  · intro F' F _ _ _ _ _ _ G G' j j' hGG' hj hj' hcomp
    letI : Algebra F E := j.toRingHom.toAlgebra
    letI : Algebra F' E := j'.toRingHom.toAlgebra
    haveI : IsScalarTower F' F E := IsScalarTower.of_algebraMap_eq fun x => (hcomp x).symm
    have hF : finrank F E = Nat.card G := fixed_subalgebra_finrank_eq_card Θ j.toRingHom rfl hj
    have hF' : finrank F' E = Nat.card G' := fixed_subalgebra_finrank_eq_card Θ j'.toRingHom rfl hj'
    have h_aux_3 := Module.finrank_mul_finrank F' F E
    have hidx : Nat.card G * G.relIndex G' = Nat.card G' := by
      simpa [AddSubgroup.relIndex_bot_left] using
        AddSubgroup.relIndex_mul_relIndex ⊥ G G' bot_le hGG'
    have hpos : 0 < Nat.card G := Nat.card_pos
    have h_diag_im_lower_bound : 0 < Nat.card G' := Nat.card_pos
    have hrank : finrank F' F = G.relIndex G' := by
      rw [hF, hF', ← hidx, mul_comm (Nat.card G)] at h_aux_3
      exact Nat.eq_of_mul_eq_mul_right hpos h_aux_3
    have h_rel_index_pos : 0 < G.relIndex G' :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hidx; omega
    refine ⟨Module.finite_of_finrank_pos (hrank ▸ h_rel_index_pos), hrank, fun a ha => ?_⟩
    have hinj : Function.Injective j := j.toRingHom.injective
    have hpres : ∀ (c : H) (x : F), ∃ z, j z = Θ.t c (j x) := fun c x => (hj _).mpr fun b hb => by
      rw [← Θ.moderate_growth_add, add_comm, Θ.moderate_growth_add, (hj (j x)).mp ⟨x, rfl⟩ b hb]
    choose s hs using hpres a
    let φ : F →ₐ[F'] F :=
      { toFun := s
        map_one' := hinj (show j (s 1) = j 1 by simp [hs])
        map_mul' := fun x y => hinj (show j (s (x * y)) = j (s x * s y) by simp [hs])
        map_zero' := hinj (show j (s 0) = j 0 by simp [hs])
        map_add' := fun x y => hinj (show j (s (x + y)) = j (s x + s y) by simp [hs])
        commutes' := fun c => hinj (show j (s (algebraMap F' F c)) = j (algebraMap F' F c) by
          rw [hs, hcomp, (hj' (j' c)).mp ⟨c, rfl⟩ a ha]) }
    have hbij : Function.Bijective φ := ⟨φ.toRingHom.injective, fun y => by
      obtain ⟨z, hz⟩ := hpres (-a) y
      refine ⟨z, hinj ?_⟩
      show j (s z) = j y
      rw [hs, hz, ← Θ.moderate_growth_add, add_neg_cancel, theta_t_zero_eq_one, AlgEquiv.one_apply]⟩
    exact ⟨AlgEquiv.ofBijective φ hbij, fun x => hs x⟩

end bounded_height_framework_2.gaussian_theta_transformations.Dual
