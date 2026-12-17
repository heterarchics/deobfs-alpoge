import Proofs.field_height_frame
import Proofs.transcendental_valuation_approx

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module
open scoped NNReal

def norm_of_finset {ι M : Type} [Field M] (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) : ℝ :=
  Real.log (size (fun i => v (a i)) s)

section
variable (F : Type) {M : Type} [Field F] [Field M] [Algebra F M]

def valuation_trivial_on_base_valuation_implication_chain_2 (v : Valuation M ℝ≥0) : Prop := ∀ c, c ≠ 0 → v (algebraMap F M c) = 1

def bounded_set_by_valuation_function (φ : Valuation M ℝ≥0 → ℝ) : Set M := {f | ∀ v, valuation_trivial_on_base_valuation_implication_chain_2 F v → (v f : ℝ) ≤ Real.exp (φ v)}

def algebraic_independence_bounding : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ f, f ≠ 0 ∧ f ∈ bounded_set_by_valuation_function F φ}

def compatibility_condition_extension_data_boundedness (S : Set M) (d : ℕ) : Prop := ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ LinearIndependent F f

def bounded_independent_size (S : Set M) (d : ℕ) : Prop := ∀ e, compatibility_condition_extension_data_boundedness F S e → e ≤ d

def adjoin_is_algebraic_valuation_implication_chain_2 (A : Finset M) : Prop := Algebra.IsAlgebraic (adjoin F (A : Set M)) M

def Cone : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ A, adjoin_is_algebraic_valuation_implication_chain_2 F A ∧ norm_of_finset id A = φ}

structure alg_indep_finite_dim {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  fin : FiniteDimensional (adjoin F (Set.range x)) M

structure good_element_structure_derivation_valuation_approximation {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  top : adjoin F (Set.range x) = ⊤

def is_height_function (η : Finset M → ℝ) : Prop := ∃ (L Ω : Type) (_ : Field L) (_ : Field Ω) (_ : Algebra L Ω) (t : Ω)
  (i : M →+* Ω), transcendental_extension_setup L t ∧ (∀ c, ∃ l, i (algebraMap F M c) = algebraMap L Ω l) ∧ η = ht L t i

def degree_2 {σ : Type} (x : σ → M) : ℕ := finrank (adjoin F (Set.range x)) M

def valuation_growth_condition_valuation_implication_chain_2 (m : ℕ) (X : Finset M) : Prop := ∀ φ d, compatibility_condition_extension_data_boundedness F (bounded_set_by_valuation_function F φ) d → ∀ p₀ : ℕ, ∃ p ≥ p₀,
  compatibility_condition_extension_data_boundedness F (bounded_set_by_valuation_function F (p • (φ + norm_of_finset id X))) (d * p ^ m)

structure bounded_invariant {r : ℕ} (I : (Fin (r + 1) → Finset M) → ℕ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, adjoin_is_algebraic_valuation_implication_chain_2 F (A j)) → 0 < I A
  def_X : ∀ A : Fin r → Finset M, (∀ j, adjoin_is_algebraic_valuation_implication_chain_2 F (A j)) → ∃ (η : Finset M → ℝ) (γ : ℝ), is_height_function F η ∧ 0 < γ ∧
    ∀ B, adjoin_is_algebraic_valuation_implication_chain_2 F B → (I (Fin.cons B A) : ℝ) = γ * η B
  upper : ∀ A, adjoin_is_algebraic_valuation_implication_chain_2 F A → ∀ n : ℕ, bounded_independent_size F (bounded_set_by_valuation_function F (n • norm_of_finset id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))
  cut : ∀ A B, adjoin_is_algebraic_valuation_implication_chain_2 F A → adjoin_is_algebraic_valuation_implication_chain_2 F B → ∀ (n : ℕ) φ d, φ ≤ n • norm_of_finset id A → bounded_independent_size F (bounded_set_by_valuation_function F (φ - norm_of_finset id B)) d →
    bounded_independent_size F (bounded_set_by_valuation_function F φ) (d + I (Fin.cons B fun _ => A) * (n + r).choose r)
  low : ∀ A, adjoin_is_algebraic_valuation_implication_chain_2 F A → ∃ c : ℕ, ∀ n : ℕ,
    compatibility_condition_extension_data_boundedness F (bounded_set_by_valuation_function F ((n + c) • norm_of_finset id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))

end

def scaled_y0 {ι M E : Type} [Field M] [Field E] [Algebra M E] {m : ℕ} (W : Fin m × ι → E) (a : ι → M)
    (A : Fin m → Finset ι) : Fin m × ι ⊕ Fin m → E :=
  Sum.elim W fun j => ∑ i ∈ A j, W (j, i) * algebraMap M E (a i)

def holds_for_all_towers (p : ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E]
    [IsScalarTower F M E], Prop) : Prop :=
  ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E],
    p F M E

section
variable {G : Type} [AddCommGroup G] (C valuation_subring_integrality_condition_def : Set G)

structure convex_cone_data : Prop where
  computable_add_bounded_height_framework : ∀ A ∈ C, ∀ B ∈ C, A + B ∈ C
  sub : C ⊆ valuation_subring_integrality_condition_def
  zero : 0 ∈ valuation_subring_integrality_condition_def
  add_closed : ∀ A ∈ valuation_subring_integrality_condition_def, ∀ B ∈ valuation_subring_integrality_condition_def, A + B ∈ valuation_subring_integrality_condition_def

structure Inter {r : ℕ} (I : (Fin (r + 1) → G) → ℝ) : Prop extends convex_cone_data C valuation_subring_integrality_condition_def where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, A j ∈ C) → 0 < I A
  add : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C,
    I (Fin.cons (B + B') A) = I (Fin.cons B A) + I (Fin.cons B' A)
  mono : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C, B' - B ∈ valuation_subring_integrality_condition_def → I (Fin.cons B A) ≤ I (Fin.cons B' A)

structure multilinear_invariant {m : ℕ} (I : (Fin m → G) → ℝ) : Prop where
  add : ∀ A, (∀ j, A j ∈ C) → ∀ j, ∀ B ∈ C, ∀ B' ∈ C,
    I (Function.update A j (B + B')) = I (Function.update A j B) + I (Function.update A j B')
  mono : ∀ A A', (∀ j, A j ∈ C) → (∀ j, A' j ∈ C) → (∀ j, A' j - A j ∈ valuation_subring_integrality_condition_def) → I A ≤ I A'
  hom : ∀ A, (∀ j, A j ∈ C) → ∀ a : Fin m → ℕ, (∀ j, 0 < a j) → I (fun j => a j • A j) = (∏ j, (a j : ℝ)) * I A

structure Pair (r : ℕ) (l : G → G → ℝ) : Prop extends convex_cone_data C valuation_subring_integrality_condition_def where
  pos : ∀ A ∈ C, ∀ B ∈ C, 0 < l A B
  add : ∀ A ∈ C, ∀ B ∈ C, ∀ B' ∈ C, l A (B + B') = l A B + l A B'
  mono : ∀ A ∈ C, ∀ A' ∈ C, ∀ B ∈ C, ∀ B' ∈ C, A' - A ∈ valuation_subring_integrality_condition_def → B' - B ∈ valuation_subring_integrality_condition_def → l A B ≤ l A' B'
  hom : ∀ A ∈ C, ∀ B ∈ C, ∀ a b : ℕ, 0 < a → 0 < b → l (a • A) (b • B) = a ^ r * b * l A B
  lower : ∀ A ∈ C, ∀ B ∈ C, l A A + (r + 1) * l A B ≤ l (A + B) (A + B)
  upper : ∀ A ∈ C, ∀ B ∈ C, ∀ Q ∈ C, ∀ N ∈ C, ∀ a : ℕ, a • Q - A ∈ valuation_subring_integrality_condition_def → Q - B ∈ valuation_subring_integrality_condition_def →
    (a + 1) * (l (A + B) N - l A N) ≤ r * (a + 1) ^ r * l Q N

structure sieve_data_bundle (r : ℕ) (l : G → G → ℝ) (X : G) : Prop extends Pair C valuation_subring_integrality_condition_def r l where
  mem : X ∈ C
  dom : ∀ A ∈ C, ∀ B ∈ C, ∃ c : ℕ, c • A - B ∈ valuation_subring_integrality_condition_def
  atom_2 : ∀ A ∈ C, ∀ B ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ < l A A - (r + 1) * l A B → ∀ n₀ : ℕ, ∃ n ≥ n₀, n • (A - B) ∈ valuation_subring_integrality_condition_def ∧
    ∃ A' ∈ C, n • (A - B) + X - A' ∈ valuation_subring_integrality_condition_def ∧ θ * n ^ (r + 1) ≤ l A' A'

end

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
