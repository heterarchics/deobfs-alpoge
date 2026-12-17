module

public import Proofs.empty_module_2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def polynomial_map_condition_indexed_norm_entropy_fiber_2 (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  polynomial_interpolation_condition_entropy_decomposition_determinant_2 (fun v a b => (A v a b).map (Int.castRingHom ℚ)) e S T

structure valuation_structure_indexed_norm_entropy_fiber (V : Type) [Fintype V] [DecidableEq V] where
  val : ∀ {X : V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ
  G : ℝ
  g : Finset V → ℝ
  g_nonneg : ∀ S, 0 ≤ g S
  g_le_b : ∀ S, g S ≤ G
  mono : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ},
    integer_representable S T → S ≠ 0 → val S ≤ val T
  eval_eq_identity_under_condition : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ},
    S ≠ 0 → T ≠ 0 → val (kronecker_2 S T) ≤ val S + val T
  pow : ∀ {X : V → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (n : ℕ), T ≠ 0 → val (power_sum_product_bound n T) = n * val T
  sum_le : ∀ {X : V → Type} {ι : Type} [∀ v, Fintype (X v)] [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ},
    (∀ i, T i ≠ 0 → val (T i) ≤ s) → ∑ i, T i ≠ 0 → val (∑ i, T i) ≤ s + G * Real.log (Fintype.card ι)
  map_gen_x : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}, polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T → S ≠ 0 → val S ≤ val T
  unit : ∀ {X : V → Type} {M : Type} [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V),
    T ≠ 0 → val (kronecker_2 T (constant_on_finset_indicator (A := M) S)) = val T + g S * Real.log (Fintype.card M)

def index_var {Λ : V → Type} (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v l, #{i | c v (z v i) = l} = τ v l then power_sum_product_bound n T z else 0

def weighted_type_sum {Λ : V → Type} [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) (τ : ∀ v, Λ v → ℕ) : ℝ := ∑ v, ∑ l, β v l * τ v l

namespace valuation_structure_indexed_norm_entropy_fiber
variable (φ : valuation_structure_indexed_norm_entropy_fiber V)

def sup_valuation_ratio (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : ℝ :=
  sSup {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ index_var (fun _ a => a) T n τ ≠ 0 ∧
    r = (φ.val (index_var (fun _ a => a) T n τ) + weighted_type_sum wt τ) / n}

end valuation_structure_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
