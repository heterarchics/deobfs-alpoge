module

public import Proofs.flat_valuation_support

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

def fiber_marginal_sum (T : (∀ v, X v) → ℚ) (A : Type) (z : ∀ p : V × A, X p.1) : ℚ :=
  open Classical in ∑ x : ∀ v, X v, if ∀ p, z p = x p.1 then T x else 0

def flat_submodular_inequality (G : Flat) (T : (∀ v, X v) → ℚ) (y : V → euclidean_plane) (c : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → euclidean_plane),
    G.val (mk_valuation_data_entropy_decomposition_determinant T y) + c * eval_subst_valuation k ≤ G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T A) fun p => y p.1 + k p.2)

def section_data (T : (∀ v, X v) → ℚ) (y : V → euclidean_plane) (f₀ c : ℝ) : Prop :=
  ∀ G : Flat, f₀ ≤ G.val (mk_valuation_data_entropy_decomposition_determinant T y) → flat_submodular_inequality G T y c

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]

def encode_index_to_vector (ξ : E → ℝ) (L : ℝ) : Bool ⊕ E → euclidean_plane
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[ξ e, 0]

open Classical in
def log_fiber_cardinality (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : ℝ := Real.log #{a : X v | ∃ x, T x ≠ 0 ∧ x v = a}

def integrated_entropy_bound (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), ⨆ e, if s ≤ ξ e then log_fiber_cardinality T (.inr e) else 0) / 2

structure symmetric_function_structure (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (Y : ℝ) (Γ : Type) [Group Γ]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) : Prop where
  ne : T ≠ 0
  sc_Y_nonneg_additive_combinatorics_sieve : 0 ≤ Y
  range : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y
  pullback_finite : ∀ x x', T x ≠ 0 → T x' ≠ 0 → x (.inl false) = x' (.inl false) → ∀ e, x (.inr e) = x' (.inr e)
  chain : ∀ x x', T x ≠ 0 → T x' ≠ 0 → ∀ e e', ξ e ≤ ξ e' → x (.inr e) = x' (.inr e) → x (.inr e') = x' (.inr e')
  inv : ∀ g x, T (fun v => ρ v g (x v)) = T x
  trans : ∀ (s : Bool) x x', T x ≠ 0 → T x' ≠ 0 → ∃ g, ρ (.inl s) g (x (.inl s)) = x' (.inl s)

end chain

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
