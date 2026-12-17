import Mathlib

noncomputable section

open MvPolynomial Matrix

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.homogeneous_polynomials.sylvester_matrix_construction

abbrev antidiag_finsupp_fin3 (n : ℕ) : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag n

def shifted_antidiag_fin3 (δ : ℕ) : Finset (Fin 3 →₀ ℕ) := if 3 ≤ δ then antidiag_finsupp_fin3 (δ - 3) else ∅

abbrev index_type_for_matrix_construction (δ : ℕ) : Type := (Fin 3 × shifted_antidiag_fin3 δ) ⊕ antidiag_finsupp_fin3 (δ - 2)

abbrev doubled_antidiag_fin3 (δ : ℕ) : Type := antidiag_finsupp_fin3 (2 * δ - 4)

def first_larger_coordinate (α μ : Fin 3 →₀ ℕ) : Fin 3 := if α 0 < μ 0 then 0 else if α 1 < μ 1 then 1 else 2

variable {R : Type*} [CommRing R]

def homogeneous_iterated_pderiv (n : ℕ) (α : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    MvPolynomial (Fin 3) R :=
  ∑ μ ∈ antidiag_finsupp_fin3 n,
    if first_larger_coordinate α μ = j then monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0

def matrix_from_polynomial_family (n : ℕ) (α : Fin 3 →₀ ℕ) (F : Fin 3 → MvPolynomial (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j => homogeneous_iterated_pderiv n α (F i) j

def matrix_entry_from_polynomial_and_index (δ : ℕ) (G : MvPolynomial (Fin 3) R) : index_type_for_matrix_construction δ → MvPolynomial (Fin 3) R
  | .inl (i, β) => monomial β.1 1 * pderiv i G
  | .inr α => (matrix_from_polynomial_family (δ - 1) α.1 fun i => pderiv i G).det

def sylvester_matrix_from_polynomial (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (index_type_for_matrix_construction δ) (doubled_antidiag_fin3 δ) R :=
  Matrix.of fun r γ => (matrix_entry_from_polynomial_and_index δ G r).coeff γ.1

theorem antidiag_fin3_cardinality (n : ℕ) : (antidiag_finsupp_fin3 n).card = (n + 2).choose 2 := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]

theorem shifted_antidiag_cardinality (δ : ℕ) :
    (shifted_antidiag_fin3 δ).card = if 3 ≤ δ then (δ - 1).choose 2 else 0 := by
  unfold shifted_antidiag_fin3
  split_ifs with h
  · rw [antidiag_fin3_cardinality, show δ - 3 + 2 = δ - 1 by omega]
  · rfl

theorem index_types_equal_cardinality (δ : ℕ) : Fintype.card (index_type_for_matrix_construction δ) = Fintype.card (doubled_antidiag_fin3 δ) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, shifted_antidiag_cardinality, antidiag_fin3_cardinality, antidiag_fin3_cardinality]
  rcases Nat.lt_or_ge δ 3 with h | h
  · simp only [show ¬ 3 ≤ δ by omega, ↓reduceIte, show δ - 2 = 0 by omega,
      show 2 * δ - 4 = 0 by omega, mul_zero, zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega,
      show 2 * (k + 3) - 4 + 2 = 2 * k + 4 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 : ℕ) : ℚ) = ((2 * k + 4).choose 2 : ℕ) := by
      push_cast; rw [key, key, key]; push_cast; ring
    exact_mod_cast this

def index_type_bijection (δ : ℕ) : doubled_antidiag_fin3 δ ≃ index_type_for_matrix_construction δ := (Fintype.equivOfCardEq (index_types_equal_cardinality δ)).symm

def submatrix_sylvester_on_doubled_antidiagonal (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (doubled_antidiag_fin3 δ) (doubled_antidiag_fin3 δ) R :=
  (sylvester_matrix_from_polynomial δ G).submatrix (index_type_bijection δ) id

def elementary_symmetric_poly (δ : ℕ) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ) :=
  ∑ μ ∈ antidiag_finsupp_fin3 δ, monomial μ (X μ)

def determinant_of_submatrix_sylvester (δ : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ :=
  (submatrix_sylvester_on_doubled_antidiagonal δ (elementary_symmetric_poly δ)).det

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.homogeneous_polynomials.sylvester_matrix_construction
