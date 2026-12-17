module
public import Proofs.nth_power_locus_density

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_conjectures

open NumberField Module Polynomial

def splitting_field_degree_bound : Prop :=
  ∀ (F : Type) [Field F] (f : F[X]), finrank F f.SplittingField ≤ f.natDegree.factorial

def polynomial_factorization_via_roots : Prop :=
  ∀ (L : Type) [Field L] (k : ℕ) (a : Fin (k + 2) → L), Function.Injective a →
    ∃ ρ : Fin (k + 1) → L, good_tuple_condition_height_bound_conjectures_2 ρ ∧ ∃ c : L, c ≠ 0 ∧
      ∀ x : L, ∏ i, (x - a i) = c * prod_x_minus_elements ρ ((x - a 0) / (a 1 - a 0))

def polynomial_inversion_identity : Prop :=
  ∀ (L : Type) [Field L] (m : ℕ) (a : Fin (m + 1) → L), Function.Injective a →
    ∃ b : Fin m → L, Function.Injective b ∧ ∃ c : L, c ≠ 0 ∧ ∀ x : L, x ≠ a 0 →
      (∏ i, (x - a i)) * (x - a 0)⁻¹ ^ (m + 1) = c * ∏ j, ((x - a 0)⁻¹ - b j)

def main_implication_3 : Prop :=
  splitting_field_degree_bound → polynomial_factorization_via_roots → polynomial_inversion_identity → (∀ N k e : ℕ, main_multivariable_approximation N (k + 2) → matrix_split_data N k e) →
    uniform_bounded_n_power_locus

end bounded_height_framework.height_bound_conjectures
