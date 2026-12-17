import Proofs.transcendental_degree_conjectures

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable.alg_closed_finite_rank_lemmas

open Module IntermediateField

theorem alg_closed_algebraic_in_base_alg_closed_finite_rank_lemmas {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed L] {y : Ω}
    (hy : IsAlgebraic L y) : ∃ a : L, algebraMap L Ω a = y :=
  minpoly.mem_range_of_degree_eq_one (A := L) (x := y)
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hy.isIntegral))

theorem finrank_restrict_scalars_eq {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)
    (N : IntermediateField L⟮t⟯ Ω) (ht : t ∈ N.restrictScalars L) :
    finrank L⟮(⟨t, ht⟩ : N.restrictScalars L)⟯ (N.restrictScalars L) = finrank L⟮t⟯ N := by
  let i : L⟮(⟨t, ht⟩ : N.restrictScalars L)⟯ ≃+* L⟮t⟯ :=
    ((liftAlgEquiv _).trans (equivOfEq (lift_adjoin_simple L (N.restrictScalars L) ⟨t, ht⟩))).toRingEquiv
  let j : N.restrictScalars L ≃+* N :=
    { toFun := fun x => ⟨x.1, (mem_restrictScalars L).1 x.2⟩
      invFun := fun x => ⟨x.1, (mem_restrictScalars L).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact Algebra.finrank_eq_of_equiv_equiv i j (by ext; rfl)

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable.alg_closed_finite_rank_lemmas

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

open Module IntermediateField alg_closed_finite_rank_lemmas

theorem local_theorem_a_long_chain : long_chain_implies_transcendental_degree_lower_bound := by
  intro extended_scheme_structure_instance bound push_bound push extension_preserves_strong_property form lift_to_QD g hg Ω F _ _ _ _ hG n K _ _ hK L Ω' _ _ _ _ _ _ t hb N φ hφ
    ⟨x, hx⟩
  obtain ⟨i, p, hip, hgen, -⟩ := hK
  by_cases hM : ∃ μ, Transcendental L (φ (i μ))
  · exact bound g Ω F hG L Ω' t hb N (φ.comp i) (fun μ => hφ _) hM
  have := N.2
  have := hb.l_alg_closed
  have := hb.char
  have := hG.def_X
  have := hG.alg
  have hA : ∀ y : K, ¬Transcendental L (φ y) → ∃ a : L, algebraMap L Ω' a = φ y := fun y h =>
    alg_closed_algebraic_in_base_alg_closed_finite_rank_lemmas (not_not.1 h)
  have hM' : ∀ μ, ∃ a : L, algebraMap L Ω' a = φ (i μ) := fun μ => hA _ fun h => hM ⟨μ, h⟩
  let ρ : L ≃+* (algebraMap L Ω').range := RingEquiv.ofBijective (algebraMap L Ω').rangeRestrict
    ⟨fun a b h => (algebraMap L Ω').injective (congrArg Subtype.val h), (algebraMap L Ω').rangeRestrict_surjective⟩
  let ψ : finite_set_of_pullbacks Ω F →+* L :=
    ρ.symm.toRingHom.comp ((φ.toRingHom.comp i.toRingHom).codRestrict _ fun μ => RingHom.mem_range.2 (hM' μ))
  have hψ : ∀ μ, algebraMap L Ω' (ψ μ) = φ (i μ) := fun μ =>
    congrArg Subtype.val (ρ.apply_symm_apply ⟨φ (i μ), RingHom.mem_range.2 (hM' μ)⟩)
  let _ : Algebra (finite_set_of_pullbacks Ω F) L := ψ.toAlgebra
  have : FaithfulSMul (finite_set_of_pullbacks Ω F) L := (faithfulSMul_iff_algebraMap_injective _ _).2 ψ.injective
  have : IsTorsionFree (finite_set_of_pullbacks Ω F) L := Module.IsTorsionFree.trans_faithfulSMul (finite_set_of_pullbacks Ω F) L L
  let e₀ : Ω →ₐ[finite_set_of_pullbacks Ω F] L := IsAlgClosed.lift
  have he₀ : ∀ μ : finite_set_of_pullbacks Ω F, e₀ μ.1 = ψ μ := e₀.commutes
  let e : Ω →ₐ[ℂ] L := { e₀.toRingHom with
    commutes' := fun c => (he₀ (algebraMap ℂ _ c)).trans ((algebraMap L Ω').injective (by
      rw [hψ, i.commutes, φ.commutes, ← IsScalarTower.algebraMap_apply])) }
  have he : ∀ μ : finite_set_of_pullbacks Ω F, algebraMap L Ω' (e μ.1) = φ (i μ) := fun μ => by
    rw [show e μ.1 = ψ μ from he₀ μ, hψ]
  have hp : ∃ l f, Transcendental L (φ (p l f)) := by
    by_contra hc
    push Not at hc
    apply hx
    have hle : (⊤ : IntermediateField ℂ K).map φ ≤ (⊥ : IntermediateField L Ω').restrictScalars ℂ := by
      rw [← hgen, adjoin_map, adjoin_le_iff]
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_restrictScalars ℂ, mem_bot]
      rcases hy with ⟨μ, rfl⟩ | hy
      · exact hM' μ
      · obtain ⟨l, f, rfl⟩ := Set.mem_iUnion.1 hy
        exact hA _ (hc l f)
    obtain ⟨a, ha⟩ := mem_bot.1 ((mem_restrictScalars ℂ).1 (hle ((mem_map _).2 ⟨x, mem_top, rfl⟩)))
    rw [← ha]
    exact isAlgebraic_algebraMap a
  obtain ⟨l, f, hf⟩ := hp
  obtain ⟨j, hjc, h_nonneg⟩ := lift_to_QD g hg Ω F hG Ω' ((algebraMap L Ω').comp e.toRingHom) (φ.toRingHom.comp (p l))
    fun c f' hf' => by
      have hc : c ∈ finite_set_of_pullbacks Ω F := ((form g hg Ω F hG).1 c).1 (hf' ▸ f'.2)
      show φ (p l f') = algebraMap L Ω' (e c)
      rw [hip l ⟨c, hc⟩ f' hf']
      exact (he ⟨c, hc⟩).symm
  have hL : ∀ a : L, algebraMap L Ω' a ∈ N.1 := fun a => N.1.algebraMap_mem ⟨algebraMap L Ω' a, L⟮t⟯.algebraMap_mem a⟩
  have h_power_eq_3 : ∀ y : F, j y ∈ N.1 := by
    intro y
    have hy : y ∈ Submodule.span Ω (galois_invariant_subfield Ω F : Set F) := by rw [(form g hg Ω F hG).2.1]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => rw [h_nonneg ⟨y, hy⟩]; exact hφ _
    | zero => rw [map_zero]; exact N.1.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact N.1.add_mem ha hb
    | smul c a _ ha => rw [Algebra.smul_def, map_mul, hjc]; exact N.1.mul_mem (hL (e c)) ha
  let N' : IntermediateField L Ω' := N.1.restrictScalars L
  let F' : IntermediateField L Ω' := adjoin L (Set.range j)
  have h_rank_function : F' ≤ N' := adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact (mem_restrictScalars L).2 (h_power_eq_3 y))
  let j' : F →+* F' := j.codRestrict F' fun y => subset_adjoin L _ ⟨y, rfl⟩
  have group_morphism_eq_of_hom_eq : compatible_field_extension e.toRingHom j' := by
    refine ⟨fun c => Subtype.ext (hjc c), ?_, ⟨f.1, ?_⟩⟩
    · apply lift_injective F'
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    · refine (transcendental_algebraMap_iff (algebraMap F' Ω').injective).1 ?_
      rw [show algebraMap F' Ω' (j' f.1) = φ (p l f) from h_nonneg f]
      exact hf
  obtain ⟨h_separation_3, gen_bound, -⟩ := extended_scheme_structure_instance.ext.1 Ω F L F' e.toRingHom j' group_morphism_eq_of_hom_eq
  have ht : t ∈ N' := (mem_restrictScalars L).2 (N.1.algebraMap_mem ⟨t, mem_adjoin_simple_self L t⟩)
  have hrank : finrank L⟮(⟨t, ht⟩ : N')⟯ N' = finrank L⟮t⟯ N.1 := finrank_restrict_scalars_eq t N.1 ht
  have pred_trace : Transcendental L (⟨t, ht⟩ : N') :=
    (transcendental_algebraMap_iff (algebraMap N' Ω').injective).1 hb.trans
  have h_n_ne_zero : alg_closed_char_zero_with_transcendental_ext L N' :=
    ⟨hb.l_alg_closed, hb.char, ⟨⟨t, ht⟩, pred_trace, Module.finite_of_finrank_pos (hrank ▸ finrank_pos)⟩⟩
  obtain ⟨X, hX⟩ := push L F' N' (inclusion h_rank_function) ⟨t, ht⟩ pred_trace
  have extension_preserves := push_bound L F' X (extension_preserves_strong_property g hg Ω F hG L F' e j' group_morphism_eq_of_hom_eq X)
  rw [gen_bound, hG.v_rank_eq_g] at extension_preserves
  calc g ≤ 2 * finrank L⟮t⟯ N.1 := by omega
    _ ≤ 10 ^ 30 * finrank L⟮t⟯ N.1 := Nat.mul_le_mul_right _ (by norm_num)

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable
