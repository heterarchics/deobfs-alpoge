module
public import Proofs.sl2z_coset_permutation
public import Proofs.mobius_sl2z_action

@[expose] public section
namespace valuation_height_bounds_3

open UpperHalfPlane MvPolynomial
open scoped MatrixGroups

private theorem sl2_reduction_preserves_mul (p : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    (M * N).map ((↑) : ℤ → ZMod p) = M.map ((↑) : ℤ → ZMod p) * N.map ((↑) : ℤ → ZMod p) :=
  Matrix.map_mul (f := Int.castRingHom (ZMod p))

private def sl2z_action_on_zmodp_valuation_height_bounds_5_3 (p : ℕ) (g : SL(2, ℤ)) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun v := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v
  invFun v := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec, ← sl2_reduction_preserves_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp
  right_inv v := by
    simp only [Matrix.mulVec_mulVec, ← sl2_reduction_preserves_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp

private theorem sl2z_action_apply (p : ℕ) (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g v = (g.1.map ((↑) : ℤ → ZMod p)).mulVec v := rfl

private theorem sum_invariant_under_sl2z {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (g : SL(2, ℤ)) (f : (Fin 2 → ZMod p) → M) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g a) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0), f a := by
  refine Finset.sum_equiv (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g) (fun a => ?_) (fun _ _ => rfl)
  have h0 : sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g 0 = 0 := by simp [sl2z_action_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr ⟨fun h => by rw [h, h0], fun h => (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g).injective (h.trans h0.symm)⟩

theorem mvPolynomial_rename_under_sl2z (hW : theta_modular_covariance) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    (g : SL(2, ℤ)) (τ : ℍ) :
    modular_polynomial_product k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (modular_polynomial_product k p l τ) := by
  obtain ⟨e, he⟩ := sl2z_permutation_on_cosets l hl g
  change _ = rename (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g)) _
  simp only [modular_polynomial_product]
  rw [map_sub (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g))),
    map_mul (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g)))]
  congr 1
  · rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun B => ?_
    obtain ⟨γ, hγ⟩ := he B
    rw [map_sub (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g))), rename_X, Option.map_none, map_sum,
      ← sum_invariant_under_sl2z p g]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g))), rename_X, rename_C, Option.map_some,
      sl2z_action_apply]
    congr 2
    rw [equivariant_map_under_sl2z hl.pos hγ, Matrix.mulVec_mulVec, ← sl2_reduction_preserves_mul, hγ,
      sl2_reduction_preserves_mul, ← Matrix.mulVec_mulVec]
    exact congrArg _ (hW k p γ _ _)
  · congr 1
    · rw [map_sub (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g))), rename_X, Option.map_none,
        map_sum, ← sum_invariant_under_sl2z p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g))), rename_X, rename_C,
        Option.map_some, sl2z_action_apply]
      congr 2
      exact congrArg (fun z => (_ * z) ^ l) (hW k p g _ _)
    · rw [map_sub (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g))),
        map_pow (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g))), rename_X,
        Option.map_none, map_sum, ← sum_invariant_under_sl2z p g]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g))),
        map_pow (rename (R := ℂ) (Option.map (sl2z_action_on_zmodp_valuation_height_bounds_5_3 p g))), rename_X,
        rename_C, Option.map_some, sl2z_action_apply, ← Matrix.mulVec_smul]
      congr 2
      exact congrArg _ (hW k p g _ _)

end valuation_height_bounds_3
