import Mathlib

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField Module
open scoped NNReal

def neg_log (x : ℝ≥0) : ℝ := -Real.log x

section Local
variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def orthogonal_basis (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ a : Fin r → Ω, ν (∑ i, a i • e i) = Finset.univ.sup fun i => b (a i)

def has_orthogonal_basis (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) : Prop :=
  ∃ (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ orthogonal_basis b ν e

variable (Ω) in
def atom_2 (ν : V → ℝ≥0) (e : Fin r → V) : ℝ≥0 := ⨅ g : Matrix.SpecialLinearGroup (Fin r) Ω, ∏ i, ν (∑ j, g.1 i j • e j)

open Classical in
def lift_to_extended_index (W : Submodule Ω V) : Fin (finrank Ω W) → V :=
  if _h : Module.Finite Ω W then fun i => (finBasis Ω W i).1 else 0

def drop (ν ν' : V → ℝ≥0) (W : Submodule Ω V) : ℝ := neg_log (atom_2 Ω ν (lift_to_extended_index W)) - neg_log (atom_2 Ω ν' (lift_to_extended_index W))

def derivation_quotient_rule_derivation_quotient_extension (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) (y : V') : ℝ≥0 := sInf {s | ∃ v ∈ W, f v = y ∧ ν v = s}

def norm_closure (b : Valuation Ω ℝ≥0) (A : Set V) (v : V) : ℝ≥0 :=
  sInf {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}

end Local

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure transcendental_extension_setup : Prop where
  char : CharZero L
  l_alg_closed : IsAlgClosed L
  closed : IsAlgClosed Ω
  trans : Transcendental L t
  alg : Algebra.IsAlgebraic L⟮t⟯ Ω

def ring_hom_data : Type := {b : Valuation Ω ℝ≥0 // (∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1) ∧
  (neg_log (b t) = -1 ∨ ∃ c : L, neg_log (b (t - algebraMap L Ω c)) = 1)}

def finite_intermediate_fields : Type := {N : IntermediateField L⟮t⟯ Ω // FiniteDimensional L⟮t⟯ N}

variable {L t}

def ring_hom_data.row_op_closed_property (b : ring_hom_data L t) (γ : Ω → Ω) (b' : ring_hom_data L t) : Prop := ∀ a, b'.1 a = b.1 (γ a)

def ring_hom_data.equivalent_characters (N : finite_intermediate_fields L t) (b b' : ring_hom_data L t) : Prop := ∀ a ∈ N.1, b.1 a = b'.1 a

def ring_hom_data.stdBasis_x (N : finite_intermediate_fields L t) (b : ring_hom_data L t) : ℝ := sInf {s | 0 < s ∧ ∃ w ∈ N.1, neg_log (b.1 w) = s}

def generic_valuation_property (p : ring_hom_data L t → Prop) : Prop := ∃ a : Ω, a ≠ 0 ∧ ∀ b : ring_hom_data L t, b.1 a = 1 → p b

def finite_dg_structure (φ : ring_hom_data L t → ℝ) : Prop := (∃ N, ∀ b b', ring_hom_data.equivalent_characters N b b' → φ b = φ b') ∧ generic_valuation_property fun b => φ b = 0

open Classical in
structure integral_axioms (I : (ring_hom_data L t → ℝ) → ℝ) : Prop where
  add : ∀ φ ψ, finite_dg_structure φ → finite_dg_structure ψ → I (φ + ψ) = I φ + I ψ
  smul : ∀ (c : ℝ) φ, finite_dg_structure φ → I (c • φ) = c * I φ
  nonneg : ∀ φ, finite_dg_structure φ → 0 ≤ φ → 0 ≤ I φ
  place : ∀ (N : finite_intermediate_fields L t) b, I (fun b' => if ring_hom_data.equivalent_characters N b b' then b.stdBasis_x N else 0) = 1 / finrank L⟮t⟯ N.1

def step_mean : (ring_hom_data L t → ℝ) → ℝ := Classical.epsilon integral_axioms

variable {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

def number_field_p_adic_transfer (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  ∀ (γ : Ω ≃ₐ[N.1] Ω) b b', b.row_op_closed_property γ b' → ∀ a : Fin r → Ω, ν b' (∑ i, a i • e i) = ν b (∑ i, γ (a i) • e i)

def admissible_norm (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) : Prop := (∀ b, has_orthogonal_basis b.1 (ν b) W) ∧
  ∃ (N : finite_intermediate_fields L t) (r : ℕ) (e : Fin r → V), Submodule.span Ω (Set.range e) = W ∧ number_field_p_adic_transfer N ν e ∧
    generic_valuation_property fun b => orthogonal_basis b.1 (ν b) e

def volume_of_submodule (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) : ℝ := step_mean fun b => neg_log (atom_2 Ω (ν b) (lift_to_extended_index W))

def norm_of_vector (ν : ring_hom_data L t → V → ℝ≥0) (v : V) : ℝ := step_mean fun b => neg_log (ν b v)

def lipschitz_volume_bound (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ) : Prop :=
  ∀ W' ≤ W, -(a * (finrank Ω W - finrank Ω W' : ℝ)) ≤ volume_of_submodule ν W - volume_of_submodule ν W'

end bounded_height_framework.reduced_basis_valuation
