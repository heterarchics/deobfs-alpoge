import Proofs.galois_stabilizer_p_adic

namespace galois_stabilizer_arithmetic.padic_norm_roots_of_unity

open NumberField Module IntermediateField

noncomputable def ring_aut_to_alg_equiv_hom (k : intermediate_field_Q_galois_stabilizer_arithmetic) : stabilizer_of_intermediate_field k →* (algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem artin_map_injective (k : intermediate_field_Q_galois_stabilizer_arithmetic) : Function.Injective (ring_aut_to_alg_equiv_hom k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem artin_map_range_is_fixing_subgroup (k : intermediate_field_Q_galois_stabilizer_arithmetic) : (ring_aut_to_alg_equiv_hom k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem fixed_field_fixing_subgroup_eq {k : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField k] {N : Subgroup (stabilizer_of_intermediate_field k)} (hN : finitely_generated_stabilizer N) :
    (fixedField (N.map (ring_aut_to_alg_equiv_hom k))).fixingSubgroup = N.map (ring_aut_to_alg_equiv_hom k) := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set algebraic_closure_Q_galois_stabilizer_arithmetic)).fixingSubgroup ≤ N.map (ring_aut_to_alg_equiv_hom k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (ring_aut_to_alg_equiv_hom k), Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end galois_stabilizer_arithmetic.padic_norm_roots_of_unity
