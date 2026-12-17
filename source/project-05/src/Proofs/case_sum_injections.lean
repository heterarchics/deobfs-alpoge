module
public import Proofs.index_type_constructions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open MvPolynomial

abbrev index_type_q_r (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev case_sum_type (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ index_type_q_r N q r₁ ⊕
    (index_type_q_r N q r₁ × Fin N × Fin (N - 1)) ⊕ index_type_q_r N q r₁ ⊕ Fin 8

namespace case_sum_type
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : case_sum_type N q d r₁ := .inl (b, i)
abbrev case_2 (ρ : Fin d) : case_sum_type N q d r₁ := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : case_sum_type N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : case_sum_type N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev u (g : index_type_q_r N q r₁) : case_sum_type N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev y' (g : index_type_q_r N q r₁) (i : Fin N) (b : Fin (N - 1)) : case_sum_type N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev A (g : index_type_q_r N q r₁) : case_sum_type N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev one_2 (k : Fin 8) : case_sum_type N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev sc_nnreal : case_sum_type N q d r₁ := one_2 0
abbrev constant_1 : case_sum_type N q d r₁ := one_2 1
abbrev constant_2 : case_sum_type N q d r₁ := one_2 2
abbrev a : case_sum_type N q d r₁ := one_2 3
abbrev var_four : case_sum_type N q d r₁ := one_2 4
abbrev g : case_sum_type N q d r₁ := one_2 5
abbrev Q_times_opaque_zero_le_J : case_sum_type N q d r₁ := one_2 6
abbrev var_seven : case_sum_type N q d r₁ := one_2 7
end case_sum_type

abbrev variable_sum_type (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (index_type_q_r N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

def matrix_row_poly (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (case_sum_type N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (case_sum_type.y b j)

def minor_det_poly (j : Fin N) : MvPolynomial (case_sum_type N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (case_sum_type.y b (skip_index_height_and_lattice_definitions j i)) : MvPolynomial (case_sum_type N q d r₁) R))

def group_product_poly (G : index_type_q_r N q r₁ → ℕ) (g : index_type_q_r N q r₁) : MvPolynomial (case_sum_type N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (case_sum_type.u g') ^ G g'

def define_hilbert_inequality_polynomials (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (e : ℕ) (G : index_type_q_r N q r₁ → ℕ) (gaussian_summability_and_fourier_approximation : ℕ) : variable_sum_type N q d r₁ → MvPolynomial (case_sum_type N q d r₁) R
  | .inl (ρ, i, b) => X (case_sum_type.n ρ i b) - X (case_sum_type.case_2 ρ) * matrix_row_poly R B (h_lift_growth_bound ρ) i b
  | .inr (.inl ρ) => X (case_sum_type.n' ρ) - X (case_sum_type.case_2 ρ) * X case_sum_type.sc_nnreal
  | .inr (.inr (.inl k)) =>
    ![X case_sum_type.constant_1 - (∑ ρ : Fin d, X (case_sum_type.case_2 ρ)) ^ e * X case_sum_type.sc_nnreal,
      X case_sum_type.constant_2 - X case_sum_type.constant_1 * ∏ g : index_type_q_r N q r₁, X (case_sum_type.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * matrix_row_poly R B g.1 i b - X (case_sum_type.u g) ^ (g.2 i : ℕ) * X (case_sum_type.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : index_type_q_r N q r₁, X (case_sum_type.A g) * group_product_poly R G g) - C (M : R) ^ gaussian_summability_and_fourier_approximation,
      C (M₀ : R) * minor_det_poly R j₁ - X case_sum_type.g * X case_sum_type.a,
      C (M₀ : R) * (minor_det_poly R j₂ + C (pair_element : R) * minor_det_poly R j₁) - X case_sum_type.g * X case_sum_type.var_four,
      X case_sum_type.Q_times_opaque_zero_le_J * X case_sum_type.a + X case_sum_type.var_seven * X case_sum_type.var_four - C (M₀ : R)] k
end

def select_variable_by_index {N q d r₁ : ℕ} : ℕ → case_sum_type N q d r₁
  | 0 => case_sum_type.constant_2
  | _ + 1 => case_sum_type.var_four

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
