import Proofs.galois_stabilizer_p_adic

namespace galois_stabilizer_arithmetic.ideal_theory_valuation

variable {p : ℕ} [Fact p.Prime]

instance alg_closure_is_algebraic_closure : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance alg_closure_is_galois_padic_algebraic_closure_galois : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic

noncomputable def ring_aut_to_alg_equiv_hom : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic →* (algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem exists_map_embedding (S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic) : ∃ (L : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : FiniteDimensional ℚ L)
    (r : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L), (r g y : algebraic_closure_Q_galois_stabilizer_arithmetic) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set algebraic_closure_Q_galois_stabilizer_arithmetic)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance, (AlgEquiv.restrictNormalHom L).comp ring_aut_to_alg_equiv_hom,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set algebraic_closure_Q_galois_stabilizer_arithmetic) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem ring_aut_finite_order_on_finite_set (S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic) (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := exists_map_embedding S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end galois_stabilizer_arithmetic.ideal_theory_valuation
