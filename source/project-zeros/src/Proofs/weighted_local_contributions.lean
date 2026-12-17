module

public import Proofs.empty_module_placeholder_2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

section good_family_preservation
variable {k : Type} [Field k] {ι : Type}
def max_nat_degree (f g : k[X]) : ℕ := max f.natDegree g.natDegree
def linear_combination_at_point (l : OnePoint k) (f g : k[X]) : k[X] := l.elim f fun v => g - C v * f
def boundary_weight_probabilistic_independence_bounds (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ :=
  b.elim (D - q.natDegree) fun v => rootMultiplicity v q
open Classical in
def local_contribution (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if linear_combination_at_point l f g = 0 then a else min (a : ℤ) (2 * boundary_weight_probabilistic_independence_bounds b (max_nat_degree f g) (linear_combination_at_point l f g) - a)
def approx_error (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, local_contribution (a v) (b v) (l v) f g - 2 * max_nat_degree f g
def global_weighted_sum (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := approx_error a N id id f g
open Classical in
def slope_to_one_point (x y : k) : OnePoint k := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
def reduce_modulo_place (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (slope_to_one_point (f.coeff (max_nat_degree f g)) (g.coeff (max_nat_degree f g))) fun v => slope_to_one_point (f.eval v) (g.eval v)
def optimal_coprime_pair (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → global_weighted_sum a N f' g' ≤ global_weighted_sum a N f g
end good_family_preservation

section Split
variable {k : Type} [Field k] {ι : Type}
def admissible_pair_condition (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧
    ∀ v ∈ N, linear_combination_at_point (l v) x y = 0 ∨ 2 * n v ≤ boundary_weight_probabilistic_independence_bounds (b v) D (linear_combination_at_point (l v) x y)
def arithmetic_polynomial (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)
end Split
def wt (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ :=
  2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
def small_primes_finset (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
