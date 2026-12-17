module
public import Proofs.schwarz_lemma_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def number_field_embedding_lower_bound_height_and_lattice_definitions : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (β : F), β ≠ 0 →
    Real.exp (-((Module.finrank ℚ F : ℝ) * height_with_unity_prepended ![β])) ≤ ‖σ β‖

def height_sum_upper_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (x : Fin n → ℤ), x ≠ 0 →
    height_with_unity_prepended ![∑ i, α i * (x i : F)] ≤ height_with_unity_prepended α + Real.log (n * sup_norm_integer_vector x)

def height_reduction_orthogonal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (α : Fin (m + 1) → F) (y x : Fin (m + 1) → ℤ),
    y ≠ 0 → y ⬝ᵥ x = 0 → ∃ (α' : Fin m → F) (x' : Fin m → ℤ),
      ∑ i, α' i * (x' i : F) = ∑ i, α i * (x i : F) ∧ sup_norm_integer_vector x' ≤ sup_norm_integer_vector x ∧
        height_with_unity_prepended α' ≤ height_with_unity_prepended α + Real.log (2 * sup_norm_integer_vector y)

def cons_single_extension {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin n → F :=
  Fin.cons α fun j => Pi.single j 1

def index_skip_reindex {n : ℕ} (i₀ : Fin n) : Fin n → Fin (n + 1) := fun i => if i = i₀ then 0 else i.succ

def linear_independence_and_product_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (i₀ : Fin n), α i₀ ≠ 0 →
    LinearIndependent F (fun i => cons_single_extension α (index_skip_reindex i₀ i)) ∧ simplified_place_product_bound (cons_single_extension α) = height_bound_alpha α ∧
      ∀ (σ : F →+* ℂ) (x : Fin n → ℤ),
        ∏ i : Fin n, ‖∑ j : Fin n, σ (cons_single_extension α (index_skip_reindex i₀ i) j) * (x j : ℂ)‖ ≤
          ‖∑ j, σ (α j) * (x j : ℂ)‖ * sup_norm_integer_vector x ^ (n - 1)

def height_basic_inequalities : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F), 0 ≤ height_with_unity_prepended α ∧ 1 + height_with_unity_prepended α ≤ height_bound_alpha α) ∧
    ∀ (n : ℕ) (x : Fin n → ℤ), x ≠ 0 → 1 ≤ sup_norm_integer_vector x

def recursive_degree_bound_height_and_lattice_definitions_2 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, d, _ => d
  | m + 2, d, t =>
    max (d * (m + 3 + A (m + 2) (m + 3) d t)) (recursive_degree_bound_height_and_lattice_definitions_2 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t))

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
