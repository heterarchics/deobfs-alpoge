import Proofs.eigenvalue_decomposition

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem opaque_implication_a_to_b : eigenvalue_implication_a_to_b := by
  intro hE L V V' _ _ _ _ _ e ζ T T' W f h hf
  have := h.fin
  have fin_n_vector : ∀ U ≤ W, finrank L U = finrank L ↥(U ⊓ LinearMap.ker f) + finrank L (U.map f) := fun U hU => by
    have := Submodule.finiteDimensional_of_le hU
    rw [← (f.domRestrict U).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, add_comm]
  have power_2 : ∀ (k : ℕ), ∀ v ∈ W, (T' ^ k) (f v) = f ((T ^ k) v) := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      exact fun v frame_derivative_formula => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← hf v frame_derivative_formula, ih _ (h.map v frame_derivative_formula)]
  have r1 : multiplicative_homomorphism_structure e ζ T (W ⊓ LinearMap.ker f) := ⟨h.pos, h.prim, inferInstance, fun v frame_derivative_formula => ⟨h.map v frame_derivative_formula.1,
    (hf v frame_derivative_formula.1).trans ((congrArg T' frame_derivative_formula.2).trans (map_zero _))⟩, fun v frame_derivative_formula => h.pow v frame_derivative_formula.1⟩
  have r2 : multiplicative_homomorphism_structure e ζ T' (W.map f) := ⟨h.pos, h.prim, inferInstance,
    by rintro _ ⟨v, frame_derivative_formula, rfl⟩; exact ⟨_, h.map v frame_derivative_formula, hf v frame_derivative_formula⟩, by rintro _ ⟨v, frame_derivative_formula, rfl⟩; rw [power_2 e v frame_derivative_formula, h.pow v frame_derivative_formula]⟩
  have eq := (sum_eq_sum_iff_of_le (s := range e) (f := summand_weight ζ T W)
    (g := fun j => summand_weight ζ T (W ⊓ LinearMap.ker f) j + summand_weight ζ T' (W.map f) j) fun j _ => by
      rw [summand_weight, fin_n_vector _ inf_le_left, inf_right_comm]
      refine Nat.add_le_add_left (Submodule.finrank_mono ?_) _
      rintro _ ⟨v, frame_derivative_formula, rfl⟩
      exact ⟨⟨v, frame_derivative_formula.1, rfl⟩, End.mem_eigenspace_iff.2 (by rw [← hf v frame_derivative_formula.1, End.mem_eigenspace_iff.1 frame_derivative_formula.2, map_smul])⟩).1
    (by rw [sum_add_distrib, (hE L V e ζ T _ h).1, (hE L V e ζ T _ r1).1, (hE L V' e ζ T' _ r2).1, fin_n_vector W le_rfl])
  refine ⟨r1, r2, fun j => ?_⟩
  have := eq _ (mem_range.2 (Nat.mod_lt j h.pos))
  unfold summand_weight at this ⊢
  rwa [pow_eq_pow_mod j h.prim.pow_eq_one]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
