module
public import Proofs.extended_index_valuation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_quotient_ker_eq_p (p : transcendental_witness L) (h : ∀ a : 𝓞 L, p.1.ι a = p.1.ι a ^ (p.1.P : ℕ)) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) := by
  classical
  obtain ⟨⟨P, ι⟩, _⟩ := p
  dsimp only at h ⊢
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [Nat.card_congr (RingHom.quotientKerEquivRange ι).toEquiv]
  set f : Polynomial (algebraic_closure_zmod P) := Polynomial.X ^ (P : ℕ) - Polynomial.X with hf
  have rational_in_zmultiples_implies_zero : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (algebraic_closure_zmod P) P.2.one_lt
  have hsub : (ι.range : Set (algebraic_closure_zmod P)) ⊆ (f.roots.toFinset : Set (algebraic_closure_zmod P)) := by
    rintro _ ⟨a, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots rational_in_zmultiples_implies_zero, Polynomial.IsRoot.def, hf]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact (h a).symm
  have hfin : (ι.range : Set (algebraic_closure_zmod P)).Finite := (Finset.finite_toSet _).subset hsub
  apply le_antisymm
  · calc Nat.card ι.range = Nat.card (ι.range : Set (algebraic_closure_zmod P)) := rfl
      _ ≤ Nat.card (f.roots.toFinset : Set (algebraic_closure_zmod P)) := Nat.card_mono (Finset.finite_toSet _) hsub
      _ = f.roots.toFinset.card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = P := FiniteField.X_pow_card_sub_X_natDegree_eq (algebraic_closure_zmod P) P.2.one_lt
  · have hinj : Function.Injective (ZMod.castHom (dvd_refl (P : ℕ)) (algebraic_closure_zmod P)) :=
      (ZMod.castHom _ _).injective
    have hrange : Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (algebraic_closure_zmod P)) ⊆ (ι.range : Set (algebraic_closure_zmod P)) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨((n.val : ℕ) : 𝓞 L), ?_⟩
      rw [map_natCast, ZMod.castHom_apply, ZMod.natCast_val]
    calc (P : ℕ) = Nat.card (ZMod (P : ℕ)) := (Nat.card_zmod _).symm
      _ = Nat.card (Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (algebraic_closure_zmod P))) :=
        (Nat.card_range_of_injective hinj).symm
      _ ≤ Nat.card (ι.range : Set (algebraic_closure_zmod P)) := Nat.card_mono hfin hrange

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
