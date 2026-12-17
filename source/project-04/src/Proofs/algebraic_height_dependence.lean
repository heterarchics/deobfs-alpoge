import Mathlib
set_option autoImplicit false
open Polynomial Filter IntermediateField
open scoped ENNReal
noncomputable section
namespace algebraic_height_dependence
abbrev algebraic_closure_Q_ideal_saturation_main_theorems : Type := AlgebraicClosure ℚ

def finite_preimage_x {k : Type} [Field k] (f : k[X]) : Prop :=
  ∃ p q c : k, (f - C p) * (f - C q) = C c * ((X - C p) * (X - C q)) * derivative f ^ 2

structure height_structure_algebraic_height_dependence (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] where
  S : IntermediateField algebraic_closure_Q_ideal_saturation_main_theorems Ω
  K : IntermediateField algebraic_closure_Q_ideal_saturation_main_theorems Ω
  ht : Ω → ℝ≥0∞
  fin : ∀ a ∈ S, ht a ≠ ⊤
  mem_iff_zero_ht : ∀ a, a ∈ K ↔ a ∈ S ∧ ht a = 0
  add : ∀ a b, ht (a + b) ≤ ht a + ht b
  mul : ∀ a b, ht (a * b) ≤ ht a + ht b
  inv : ∀ a, ht a⁻¹ = ht a
  rat : ∀ (p q : Polynomial K) (a : Ω), IsCoprime p q → aeval a q ≠ 0 →
    ht (aeval a p / aeval a q) = (max p.natDegree q.natDegree : ℕ) * ht a
  root : ∀ (p : Polynomial Ω) (a : Ω), p.Monic → p.eval a = 0 → ht a ≤ ∑ i ∈ Finset.range p.natDegree, ht (p.coeff i)
  box : ∀ (a b s z : Ω) (m n : ℕ), s ≠ 0 →
    s ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} →
    s * z ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} → ht z ≤ m * ht a + n * ht b
  taylor_series_at : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → Ω) (g : Ω) (δ : Derivation algebraic_closure_Q_ideal_saturation_main_theorems Ω Ω) (i : ι),
    AlgebraicIndependent algebraic_closure_Q_ideal_saturation_main_theorems y → (∀ j, y j ∈ S) → g ∈ S → IsAlgebraic (adjoin algebraic_closure_Q_ideal_saturation_main_theorems (Set.range y)) g →
    (∀ j, δ (y j) = if j = i then 1 else 0) → ht (δ g) ≤ 2 * (ht g + ∑ j, ht (y j))

structure chain_threshold_structure {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] (H : height_structure_algebraic_height_dependence Ω) where
  f : algebraic_closure_Q_ideal_saturation_main_theorems[X]
  two : 2 ≤ f.natDegree
  z : ℕ → Ω
  mem : ∀ a, z a ∈ H.S
  step : ∀ a, aeval (z (a + 1)) f = z a
  pos : H.ht (z 0) ≠ 0

def schwarzian_derivative {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] (f : algebraic_closure_Q_ideal_saturation_main_theorems[X]) (x : Ω) : Ω :=
  aeval x (derivative^[3] f) / aeval x (derivative f) - 3 / 2 * (aeval x (derivative^[2] f) / aeval x (derivative f)) ^ 2

def minimally_dependent (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] {ι : Type} (y : ι → Ω) : Prop :=
  ¬ AlgebraicIndependent K y ∧ ∀ i : ι, AlgebraicIndependent K fun j : {j : ι // j ≠ i} => y j.1

def depends_on_finitely_many_coords {I ι : Type} (U : Ultrafilter I) (ξ : ι → I → algebraic_closure_Q_ideal_saturation_main_theorems) : Prop :=
  ∃ P : MvPolynomial ι algebraic_closure_Q_ideal_saturation_main_theorems, P ≠ 0 ∧ ∀ᶠ t in U, MvPolynomial.eval (fun i => ξ i t) P = 0

def iterate_eval (f : algebraic_closure_Q_ideal_saturation_main_theorems[X]) (x : algebraic_closure_Q_ideal_saturation_main_theorems) (n : ℕ) : algebraic_closure_Q_ideal_saturation_main_theorems := (fun a => f.eval a)^[n] x
def iterate_injective_x (f : algebraic_closure_Q_ideal_saturation_main_theorems[X]) (x : algebraic_closure_Q_ideal_saturation_main_theorems) : Prop := Function.Injective (iterate_eval f x)

def equivalent_characters {I : Type} (U : Ultrafilter I) (m n : I → ℕ) : Prop :=
  ∃ (a b : ℕ) (c : ℤ), 0 < a ∧ 0 < b ∧ ∀ᶠ t in U, (a : ℤ) * m t - b * n t = c

def grid_index_type {I : Type} (w : I → algebraic_closure_Q_ideal_saturation_main_theorems) : Prop :=
  ∃ (r : ℕ) (β : Fin r → algebraic_closure_Q_ideal_saturation_main_theorems) (N : I → Fin r → ℤ), (∀ j, β j ≠ 0) ∧ ∀ t, w t = ∏ j, β j ^ N t j

def model_conductor_agreement (f g : algebraic_closure_Q_ideal_saturation_main_theorems[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (x y : algebraic_closure_Q_ideal_saturation_main_theorems) (m n : I → ℕ),
  iterate_injective_x f x → iterate_injective_x g y → Tendsto m U atTop → Tendsto n U atTop →
  depends_on_finitely_many_coords U ![fun t => iterate_eval f x (m t), fun t => iterate_eval g y (n t)] → equivalent_characters U m n

def unit_independent_family {ι : Type} (f : ι → algebraic_closure_Q_ideal_saturation_main_theorems[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (s : Finset ι) (x : ι → algebraic_closure_Q_ideal_saturation_main_theorems)
  (n : ι → I → ℕ), (∀ i ∈ s, iterate_injective_x (f i) (x i) ∧ Tendsto (n i) U atTop) →
  depends_on_finitely_many_coords U (fun i : {i // i ∈ s} => fun t => iterate_eval (f i.1) (x i.1) (n i.1 t)) →
  ∃ s' ⊆ s, (∀ i ∈ s', ∀ j ∈ s', equivalent_characters U (n i) (n j)) ∧ depends_on_finitely_many_coords U (fun i : {i // i ∈ s'} => fun t => iterate_eval (f i.1) (x i.1) (n i.1 t))
end algebraic_height_dependence
