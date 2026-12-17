import Proofs.valuation_chart_existence
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open Module
open scoped NNReal Classical

theorem opaque_theorem_16 : setup_and_skeleton_imply_isomorphism_extension := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' π hπ
  have hV := hM.tocompatible_valuation_axioms
  have hW := hM'.tocompatible_valuation_axioms
  have A : ∀ i, ∃ φ : S.K i ≃ₐ[L] S'.K (π i), ∀ f, M.v i f ≤ 1 → M'.red (π i) f = φ (M.red i f) := by
    intro i
    choose g g1 g2 using hV.reduced_surjective i
    have le : ∀ {f}, M.v i f ≤ 1 → M'.v (π i) f ≤ 1 := fun h => hπ i ▸ h
    have wd : ∀ f, M.v i f ≤ 1 → M'.red (π i) (g (M.red i f)) = M'.red (π i) f := fun f hf =>
      (hW.cast_zmod_eq_iff_dvd (le (g1 _)) (le hf)).mpr (hπ i ▸ (hV.cast_zmod_eq_iff_dvd (g1 _) hf).mp (g2 _))
    have card_le_pow_self : ∀ c, M'.red (π i) (g (algebraMap L _ c)) = algebraMap L _ c := fun c => by
      rw [← hV.extend_valuation_algebra_map, wd _ ((hV.ext i _).le.trans (b.b_algebraMap_le_one c)), hW.extend_valuation_algebra_map]
    let ψ : S.K i →ₐ[L] S'.K (π i) :=
      { toFun := fun y => M'.red (π i) (g y)
        map_one' := by simpa using card_le_pow_self 1
        map_zero' := by simpa using card_le_pow_self 0
        map_mul' := fun y y' => by
          rw [← hW.cast_zmod_mul _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.val_mul_le_one (g1 y) (g1 y')),
            hV.cast_zmod_mul _ _ _ (g1 y) (g1 y'), g2, g2]
        map_add' := fun y y' => by
          rw [← hW.cast_zmod_add _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.v_add_le_one (g1 y) (g1 y')),
            hV.cast_zmod_add _ _ _ (g1 y) (g1 y'), g2, g2]
        commutes' := card_le_pow_self }
    refine ⟨.ofBijective ψ ⟨ψ.toRingHom.injective, fun y => ?_⟩, fun f hf => (wd f hf).symm⟩
    obtain ⟨f, hf, rfl⟩ := hW.reduced_surjective _ y
    exact ⟨M.red i f, wd f (hπ i ▸ hf)⟩
  choose φ hφ using A
  refine ⟨⟨π, φ⟩, rfl, hφ, .ofBijective _ ((K.skel L S).2.2.2.2.2.2 S' ⟨π, φ⟩).1, rfl,
    fun β => ⟨hπ β.1, fun f hf => ?_⟩⟩
  have := G.def_X.frame_place_compat _ _ _ ⟨(φ β.1).toRingEquiv, .refl L, (φ β.1).commutes⟩ β.2 (M.red β.1 f)
  exact ⟨(congrArg _ (hφ β.1 f hf)).trans this.1, (congrArg _ (hφ β.1 f hf)).trans this.2⟩

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
