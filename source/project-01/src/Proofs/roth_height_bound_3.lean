module
public import Proofs.multivariable_height_bound
public import Proofs.iterated_power_growth_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework_2.V.primcodable_structure
open Fintype (card)

def rename_option_to_sum {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  rename (fun o : Option σ => o.elim (.inr l) .inl) (R l)

def height_bound_statement_height_bound_roth_theorem (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n β : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ),
    card σ ≤ n → card ν ≤ 2 ^ β → (∀ l, bounded_height_number_field_conditions (2 ^ β) (R l)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), trivial_square_zero_spec (rename_option_to_sum R) x v →
      has_small_degree_annihilator (e n β (finrank ℚ F)) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b ≤
          (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (x (.inl i)) + err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def height_bound_with_error_function_height_bound_roth_theorem (E : ℕ → ℕ → ℕ) : Prop :=
  height_bound_statement_height_bound_roth_theorem (fun n β d => E (n + d) β) fun n β d L => L + E (n + d) β

def error_schedule_ab (a β : ℕ) : ℕ := is_scalar_tower_map 4 (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1))

def main_height_bound_theorem_height_bound_roth_theorem_3 : Prop := height_bound_with_error_function_height_bound_roth_theorem error_schedule_ab

def error_schedule_g (g : ℕ) : ℕ := is_scalar_tower_map 5 (10 ^ 8 * (g + 1) ^ 3)

def height_bound_conjunction_for_g : Prop := height_bound_framework_2.height_bound_multivariable error_schedule_g error_schedule_g ∧ height_bound_framework_2.height_bound_simplex error_schedule_g error_schedule_g

end bounded_height_framework_2.V.height_bound_roth_theorem
