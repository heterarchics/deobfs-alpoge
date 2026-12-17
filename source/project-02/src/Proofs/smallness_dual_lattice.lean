module
public import Proofs.hensel_lift_height_bound
public import Proofs.derivation_approximation_main
public import Proofs.auxiliary_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework.One bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

section
variable {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]

def witt_coefficient_filter_condition (w : Option Nat.Primes) (ε : ℝ) (x u : ι → ℚ) : Prop :=
  w.elim (∀ l, weighted_norm_adelic_transcendence_setup none (u l / x l) ≤ ε) fun q => padic_valuation_condition q x u

def witt_vector_bound (x : ι → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (G : ℝ) : Prop :=
  ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧ G ≤ ∑ᶠ w, o w ∧ ∀ w (C' : Matrix β κ ℚ) (C : Matrix β β ℚ),
    (∀ a, witt_coefficient_filter_condition w 1 x ((C' * V + C * U) a)) → weighted_norm_adelic_transcendence_setup w C.det ≤ Real.exp (-o w)

def measure_small_structure (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) (θ : κ → ℚ) : Prop :=
  ∀ w c, witt_coefficient_filter_condition w 1 x (c ᵥ* V) → weighted_norm_adelic_transcendence_setup w (c ⬝ᵥ θ) ≤ w.elim ε fun _ => 1

def exists_nonzero_small_dual (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop := ∃ θ, θ ≠ 0 ∧ measure_small_structure x V ε θ

def good_frame_structure_lattice_embedding_norm_bounds (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop :=
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ ∀ w i, witt_coefficient_filter_condition w ε x ((e * V) i)

def scaled_submatrix {F : Type} [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) : Matrix κ κ F :=
  Matrix.of fun a b => V a (I b) / x (I b)
end

def empty_index_matrix (ι : Type) : Matrix Empty ι ℚ := 0

def local_graded_module_axiom : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → ℚ), (∀ l, x l ≠ 0) →
  (∃ M : Option Nat.Primes → Matrix ι ι ℚ, (Set.range M).Finite ∧ ∀ w, (M w).det ≠ 0 ∧
    ∀ u, witt_coefficient_filter_condition w 1 x u ↔ ∀ l, weighted_norm_adelic_transcendence_setup w ((u ᵥ* M w) l) ≤ 1) ∧
  ∀ w ε u, (witt_coefficient_filter_condition w ε x u → ∀ l, (weighted_norm_adelic_transcendence_setup w (x l) ≤ 1 → weighted_norm_adelic_transcendence_setup w (u l) ≤ w.elim ε fun _ => 1) ∧
      weighted_norm_adelic_transcendence_setup w (u l / x l) ≤ w.elim ε fun q => ((q : ℕ) : ℝ)) ∧
    ((∀ l, weighted_norm_adelic_transcendence_setup w (u l / x l) ≤ 1) → witt_coefficient_filter_condition w 1 x u)

def general_field_invertible_submatrix : Prop := ∀ (F ι κ : Type) [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ)
  (x : ι → F) (V : Matrix κ ι F), (∀ l, x l ≠ 0) → LinearIndependent F V.row →
    ∃ I, (scaled_submatrix x V I).det ≠ 0 ∧ ∀ a l, w (((scaled_submatrix x V I)⁻¹ * V) a l / x l) ≤ 1

def submatrix_bound_and_trivial_cases : Prop := (∀ (ι ι' κ κ' β β' : Type) [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β'] [DecidableEq β]
    [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ)
    (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ) (R : Matrix β' β' ℚ) (e : β' ≃ β) (G G' : ℝ), G' ≤ G →
    V'.submatrix id j = P * V → U'.submatrix id j = Q * V + R * U.submatrix e id → R.det ≠ 0 →
      witt_vector_bound (x' ∘ j) V U G → witt_vector_bound x' V' U' G') ∧
  ∀ (ι κ : Type) [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ),
    (witt_vector_bound x V (empty_index_matrix ι) G ↔ G ≤ 0) ∧ (witt_vector_bound x (empty_index_matrix ι) V G → green_function_bound x V G)

def matrix_factorization : Prop := ∀ (ι κ μ β : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
  (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (G G' : ℝ), (∀ l, x l ≠ 0) →
  LinearIndependent ℚ (fromRows (fromRows V W) U).row → witt_vector_bound x (fromRows V W) U G → witt_vector_bound x V W G' →
    witt_vector_bound x V (fromRows W U) (G + G' - 4 * (card κ + card μ + card β + 1 : ℕ) ^ 2)

def bilinear_form_height_bound_height_bound_roth_theorem : Prop := ∀ (ι κ β : Type) [Fintype κ] [Fintype β] [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ)
  (U : Matrix β ι ℚ) (B : Matrix β β ℚ) (b : Option Nat.Primes → ℝ), B.det ≠ 0 → (Function.support b).Finite →
  (∀ w c c' y y', witt_coefficient_filter_condition w 1 x (c ᵥ* V + y ᵥ* U) → witt_coefficient_filter_condition w 1 x (c' ᵥ* V + y' ᵥ* U) →
    weighted_norm_adelic_transcendence_setup w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (b w)) → witt_vector_bound x V U (-(card β / 2 * ∑ᶠ w, b w) - card β ^ 2)

def main_alternative : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ),
  (∀ l, x l ≠ 0) → LinearIndependent ℚ V.row → 0 < ε → exists_nonzero_small_dual x V ε ∨ good_frame_structure_lattice_embedding_norm_bounds x V (12 ^ card κ / ε)

def solution_height_bound_height_bound_roth_theorem : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ)
  (G Λ : ℝ), (∀ l, x l ≠ 0) → 0 ≤ Λ → measure_small_structure x V (Real.exp Λ) θ → ¬ witt_vector_bound x (empty_index_matrix ι) V G → ∀ I,
  (scaled_submatrix x V I).det ≠ 0 → logHeight ((scaled_submatrix x V I)⁻¹ *ᵥ θ) ≤ G + 2 * ∑ l, logHeight₁ (x l) + Λ + card κ ^ 2

def bounded_denominators_finite_primes_height_bound_roth_theorem_3 : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℚ) (R : ℕ), ∃ S : Finset Nat.Primes,
  (∀ q ∉ S, ∀ l, |padicValRat q (x l)| ≤ R) ∧ R * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * ∑ l, logHeight₁ (x l)

def weighted_norm_abs_val_transfer : Prop := modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem → submatrix_bound_and_trivial_cases
def minor_determinant_scaling : Prop := modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem → local_graded_module_axiom → matrix_factorization
def p_adic_determinant_valuation_bounds : Prop := modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem → bilinear_form_height_bound_height_bound_roth_theorem
def prop_lift_preservation_f : Prop := modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem → simultaneous_approximation_property_adelic_transcendence_setup → local_graded_module_axiom → general_field_invertible_submatrix → main_alternative
def weighted_norm_and_determinant_bounds : Prop := modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem → local_graded_module_axiom → solution_height_bound_height_bound_roth_theorem

end bounded_height_framework.V.height_bound_roth_theorem
