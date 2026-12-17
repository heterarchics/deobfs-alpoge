module
public import Proofs.transcendental_valuation

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [transcendental_extension_class_valuation_derivation_degree k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [transcendental_extension_class_valuation_derivation_degree k'' G]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem finite_dim_adjoin_algebra_map_iff (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L] (t : F) :
    FiniteDimensional k⟮t⟯ L ↔ FiniteDimensional k⟮algebraMap F L t⟯ L := by
  have h : k⟮t⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e := ((k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).trans (equivOfEq h)).toRingEquiv
  refine ⟨fun _ => Module.Finite.of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun _ => rfl),
    fun _ => Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) (RingHom.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rfl

theorem field_extension_with_base_equiv.equivalence_instance {m : field_extension_with_base_equiv k F k' E} (h : m.field_extension_degree = 1) : m.unramified_condition ∧ Function.Bijective m.project_x ∧
    genus k F = genus k' E ∧ (∀ Q, m.pull (embed_pair_at_index (m.project_x Q)) = embed_pair_at_index Q) ∧
    ∀ D, bounded_dimension (m.pull D) = bounded_dimension D := by
  classical
  have cylinder_indicator : m.unramified_condition := fun Q => by
    have s := m.sum_multiplicities_over_fiber (m.project_x Q)
    have f := m.mmap_fiber_finite (m.project_x Q)
    rw [h, show (∑ᶠ (Q') (_ : m.project_x Q' = m.project_x Q), m.e Q') = ∑ Q' ∈ f.toFinset, m.e Q' from
      finsum_mem_eq_finite_toFinset_sum _ f] at s
    have := Finset.single_le_sum (f := m.e) (s := f.toFinset) (fun i _ => (m.e_positive i).le)
      (show Q ∈ f.toFinset by simp)
    have := m.e_positive Q
    omega
  have inj : Function.Injective m.project_x := fun Q Q' e => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((cylinder_indicator.card (m.project_x Q')).trans h)
    exact (Set.mem_singleton_iff.1 (ha.le e)).trans (Set.mem_singleton_iff.1 (ha.le rfl)).symm
  have surjectivity_alpha := m.ramification_index_eq_one_iff_surjective.1 h
  have hh : ∀ D, bounded_dimension (m.pull D) = bounded_dimension D := fun D => by
    let j : bounded_element_submodule D →+ bounded_element_submodule (m.pull D) :=
      { toFun := fun f => ⟨m.φ f, (m.pull_preserves_support D f).2 f.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have commutator_maps_B_to_L : Function.Bijective j := ⟨fun a b e => Subtype.ext (m.φ.injective (congrArg Subtype.val e)),
      fun g => (surjectivity_alpha g).elim fun f hf => ⟨⟨f, (m.pull_preserves_support D f).1 (hf ▸ g.2)⟩, Subtype.ext hf⟩⟩
    exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv m.σ (AddEquiv.ofBijective j commutator_maps_B_to_L) m.σ.bijective
      fun r f => Subtype.ext (by
        change m.φ (r • f.1) = m.σ r • m.φ f.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, m.comm])).symm
  refine ⟨cylinder_indicator, ⟨inj, m.mmap_fiber_map_surjective⟩, ?_, fun Q => Finsupp.ext fun Q' => ?_, hh⟩
  · obtain ⟨N, hN⟩ := canonical_galois_element_satisfies_property (k := k') (F := E)
    refine (integral_covering_and_lifting.eq ⟨N, fun D hD => ?_⟩).symm
    have e : (m.pull D).degree = D.degree := by rw [m.pull_degree_eq_mul_degree, h, Nat.cast_one, one_mul]
    rw [← hh, ← e]
    exact hN _ (e ▸ hD)
  · rw [m.pull_apply_eq_mul, cylinder_indicator Q', one_mul, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr inj.eq_iff rfl rfl

theorem field_extension_with_base_equiv.morphism_eq_of_infinite_agreement {m n : field_extension_with_base_equiv k F k' E} (hσ : m.σ = n.σ) (h : {Q | m.project_x Q = n.project_x Q}.Infinite) :
    m = n := by
  refine field_extension_with_base_equiv.ext (RingHom.ext fun f => ?_) hσ
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  by_contra c
  refine h ((((polys_coeff_ne_one_finite (k := k') ((map_ne_zero m.φ).2 hf)).union
    (polys_coeff_ne_one_finite (k := k') ((map_ne_zero n.φ).2 hf))).union
    (polys_coeff_ne_one_finite (k := k') (sub_ne_zero.2 c))).subset fun Q hQ => ?_)
  by_contra q
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
  have a := Q.valuation_sub_algebra_map_lt_one q.1.1.le
  have b := Q.valuation_sub_algebra_map_lt_one q.1.2.le
  rw [m.ev_witt_map_commutes, hσ, show m.project_x Q = n.project_x Q from hQ, ← n.ev_witt_map_commutes] at a
  have := Q.1.map_sub_lt a b
  rw [sub_sub_sub_cancel_right, q.2] at this
  exact this.false

theorem transcendental_extension_class_valuation_derivation_degree.sub_2 (L : IntermediateField k F) (hL : L ≠ ⊥) : transcendental_extension_class_valuation_derivation_degree k L := by
  obtain ⟨t, t1, t2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hL)
  have tr : Transcendental k t := transcendental_iff_not_in_range.2 fun e => t2 (IntermediateField.mem_bot.2 e)
  have := (finite_dim_adjoin_algebra_map_iff (k := k) F (⟨t, t1⟩ : L)).2 (transcendental_finite_dimensional_valuation_derivation_degree tr)
  exact ⟨⟨t, t1⟩, (transcendental_algebraMap_iff (algebraMap L F).injective).1 tr,
    Module.Finite.of_injective (IsScalarTower.toAlgHom _ L F).toLinearMap (algebraMap L F).injective⟩

omit [IsAlgClosed k] in
theorem transcendental_extension_class_valuation_derivation_degree.ext (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] : transcendental_extension_class_valuation_derivation_degree k L := by
  obtain ⟨t, t1, t2⟩ := transcendental_extension_class_valuation_derivation_degree.ex (k := k) (F := F)
  exact ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 t1,
    (finite_dim_adjoin_algebra_map_iff L t).1 (Module.Finite.trans F L)⟩

end valuation_derivation_degree.V

end
