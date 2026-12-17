module
public import Proofs.shift_poly_coefficient

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace minpoly_binary_substitution
open MvPolynomial

variable {K : Type*} [Field K]

def aeval_linear_substitution_minpoly_binary_substitution (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 - C α * X 1 - C b, X 0 - C α' * X 1 - C b']

def aeval_inverse_substitution (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')),
    C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b'))]

theorem substitution_inverse_left {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    aeval_linear_substitution_minpoly_binary_substitution α α' b b' (aeval_inverse_substitution α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (aeval_linear_substitution_minpoly_binary_substitution α α' b b').comp (aeval_inverse_substitution α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [aeval_linear_substitution_minpoly_binary_substitution, aeval_inverse_substitution]
      linear_combination X 0 * hinv
    · simp [aeval_linear_substitution_minpoly_binary_substitution, aeval_inverse_substitution]
      linear_combination X 1 * hinv
  exact congrArg (fun φ => φ G) key

theorem inverse_transform_left {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    aeval_inverse_substitution α α' b b' (aeval_linear_substitution_minpoly_binary_substitution α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (aeval_inverse_substitution α α' b b').comp (aeval_linear_substitution_minpoly_binary_substitution α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [aeval_linear_substitution_minpoly_binary_substitution, aeval_inverse_substitution]
      linear_combination (X 0 + C b) * hinv
    · simp [aeval_linear_substitution_minpoly_binary_substitution, aeval_inverse_substitution]
      linear_combination (X 1 + C b') * hinv
  exact congrArg (fun φ => φ G) key

theorem transform_shift_invariance (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    aeval_linear_substitution_minpoly_binary_substitution α α' b b' (shift b b' G) = aeval_linear_substitution_minpoly_binary_substitution α α' 0 0 G := by
  have key : (aeval_linear_substitution_minpoly_binary_substitution α α' b b').comp (shift b b') = aeval_linear_substitution_minpoly_binary_substitution α α' 0 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [aeval_linear_substitution_minpoly_binary_substitution, shift]
  exact congrArg (fun φ => φ G) key

theorem transform_swap_symmetry (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    aeval_linear_substitution_minpoly_binary_substitution α α' b b' (rename (Equiv.swap 0 1) G) = aeval_linear_substitution_minpoly_binary_substitution α' α b' b G := by
  simp only [aeval_linear_substitution_minpoly_binary_substitution, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

theorem transform_commutes_with_ring_map {L : Type*} [Field L] (φ : K →+* L) (α α' b b' : K)
    (G : MvPolynomial (Fin 2) K) :
    map φ (aeval_linear_substitution_minpoly_binary_substitution α α' b b' G) = aeval_linear_substitution_minpoly_binary_substitution (φ α) (φ α') (φ b) (φ b') (map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [aeval_linear_substitution_minpoly_binary_substitution]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    fin_cases i <;> simp [aeval_linear_substitution_minpoly_binary_substitution]

end minpoly_binary_substitution
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
