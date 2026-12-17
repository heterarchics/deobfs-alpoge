module
public import Proofs.diophantine_approx_bound_5

@[expose] public section

namespace diophantine_approximation_height_bounds.Pair

open MvPolynomial

variable (P : Pair)

def adjoin_inverse_eval (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))

theorem x_i_in_adjoin_inverse_eval (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.adjoin_inverse_eval g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem inverse_eval_in_adjoin_inverse_eval (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.adjoin_inverse_eval g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem adjoin_inverse_eval_fg (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.adjoin_inverse_eval g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [adjoin_inverse_eval]

def FinitelyGeneratedSubalgebra.mk_data_from_adjoin_inverse_eval {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.adjoin_inverse_eval g) : P.FinitelyGeneratedSubalgebra f where
  A := P.adjoin_inverse_eval g
  fg := P.adjoin_inverse_eval_fg g
  coordinate_function_in_set := P.x_i_in_adjoin_inverse_eval g
  curve_coeff_in_ring := hf

end diophantine_approximation_height_bounds.Pair
