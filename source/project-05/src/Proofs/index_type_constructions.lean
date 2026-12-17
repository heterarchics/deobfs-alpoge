module
public import Proofs.conductor_height_bound
public import Proofs.height_data_rules

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open MvPolynomial

abbrev index_type_injections (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace index_type_injections
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : index_type_injections N q d := .inl (b, i)
abbrev case_2 (ρ : Fin d) : index_type_injections N q d := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : index_type_injections N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : index_type_injections N q d := .inr (.inr (.inr (.inl ρ)))
abbrev u (f : Fin q) (i : Fin N) : index_type_injections N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : index_type_injections N q d := .inr (.inr (.inr (.inr (.inr (.inl (f, i, b))))))
abbrev A (f : Fin q) : index_type_injections N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev one_2 (k : Fin 8) : index_type_injections N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev sc_nnreal : index_type_injections N q d := one_2 0
abbrev constant_1 : index_type_injections N q d := one_2 1
abbrev constant_2 : index_type_injections N q d := one_2 2
abbrev a : index_type_injections N q d := one_2 3
abbrev var_four : index_type_injections N q d := one_2 4
abbrev g : index_type_injections N q d := one_2 5
abbrev Q_times_opaque_zero_le_J : index_type_injections N q d := one_2 6
abbrev var_seven : index_type_injections N q d := one_2 7
end index_type_injections

abbrev variable_type_height_and_lattice_definitions (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

def skip_index_height_and_lattice_definitions {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section
variable (R : Type) [CommRing R] {N q d : ℕ}

def constant_one_embedding (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (index_type_injections N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (index_type_injections.y b j)

def minor_determinant_height_and_lattice_definitions (j : Fin N) : MvPolynomial (index_type_injections N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (index_type_injections.y b (skip_index_height_and_lattice_definitions j i)) : MvPolynomial (index_type_injections N q d) R))

def product_over_complement_vars (f : Fin q) : MvPolynomial (index_type_injections N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (index_type_injections.u f' i)

def polynomial_system_equations (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (e G r : ℕ) : variable_type_height_and_lattice_definitions N q d → MvPolynomial (index_type_injections N q d) R
  | .inl (ρ, i, b) => X (index_type_injections.n ρ i b) - X (index_type_injections.case_2 ρ) * constant_one_embedding R B (h_lift_growth_bound ρ) i b
  | .inr (.inl ρ) => X (index_type_injections.n' ρ) - X (index_type_injections.case_2 ρ) * X index_type_injections.sc_nnreal
  | .inr (.inr (.inl k)) =>
    ![X index_type_injections.constant_1 - (∑ ρ : Fin d, X (index_type_injections.case_2 ρ)) ^ e * X index_type_injections.sc_nnreal,
      X index_type_injections.constant_2 - X index_type_injections.constant_1 * ∏ f : Fin q, ∏ i : Fin N, X (index_type_injections.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * constant_one_embedding R B f i b - X (index_type_injections.u f i) ^ r * X (index_type_injections.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (index_type_injections.A f) * product_over_complement_vars R f) - C (M : R),
      C (M₀ : R) * minor_determinant_height_and_lattice_definitions R j₁ - X index_type_injections.g * X index_type_injections.a,
      C (M₀ : R) * (minor_determinant_height_and_lattice_definitions R j₂ + C (pair_element : R) * minor_determinant_height_and_lattice_definitions R j₁) - X index_type_injections.g * X index_type_injections.var_four,
      X index_type_injections.Q_times_opaque_zero_le_J * X index_type_injections.a + X index_type_injections.var_seven * X index_type_injections.var_four - C (M₀ : R)] k
end

def select_variable_index {N q d : ℕ} : ℕ → index_type_injections N q d
  | 0 => index_type_injections.constant_2
  | _ + 1 => index_type_injections.var_four

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
