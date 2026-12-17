import Proofs.empty_module_15
import Proofs.bounded_degree_poly_system
import Proofs.transcendental_trivial_residues
import Proofs.polynomial_vanishing_height
set_option autoImplicit false
open IntermediateField E291425 algebraic_height_dependence transcendental_extension_setup bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open scoped Classical
noncomputable section
namespace bounded_ackermann_dependence_framework

@[irreducible] def A : ℕ → ℕ → ℕ
  | 0 => fun x => hilbert_function_degree_bounds.T 99 x
  | j + 1 => fun x => (A j)^[x + 99] x
def dimension_parameters (g : ℕ) (a : algebraic_closure_Q_ideal_saturation_main_theorems) : Prop := bounded_algebraic_dependence g fun _ : Unit => a
def galois_stability_and_eigenvalue_rigidity (g : ℕ) : IntermediateField ℚ algebraic_closure_Q_ideal_saturation_main_theorems := adjoin ℚ {a | dimension_parameters g a}
def cardinality_bounded_dependence_with_constant {Ω τ : Type} [Field Ω] [Fintype τ] (y : τ → Ω) (g : ℕ) (u : Ω) : Prop := card τ ≤ g ∧ bounded_dependence_with_constant g y u
def finite_vanishing_set_exists {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] (s : Set Ω) : IntermediateField algebraic_closure_Q_ideal_saturation_main_theorems Ω :=
  (algebraicClosure (adjoin algebraic_closure_Q_ideal_saturation_main_theorems s) Ω).restrictScalars algebraic_closure_Q_ideal_saturation_main_theorems
def sup_value (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (u v : Ω) : ℕ := (minpoly K⟮u⟯ v).natDegree

structure valuation_data_structure_bounded_ackermann_dependence_framework (Ω τ : Type) [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] (G : ℕ) where
  y : τ → Ω
  ind : AlgebraicIndependent algebraic_closure_Q_ideal_saturation_main_theorems y
  O : ValuationSubring Ω
  card_le_pow_self : ∀ c, algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c ∈ O
  val : Ω → algebraic_closure_Q_ideal_saturation_main_theorems
  spec : ∀ u c, O.valuation (u - algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω c) < 1 → val u = c
  pt : ∀ t, O.valuation (y t - algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω (val (y t))) < 1
  gen : ¬ bounded_algebraic_dependence G fun t => val (y t)
def is_pull_family (P : ∀ (Ω τ : Type) [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] [Fintype τ] (G : ℕ), valuation_data_structure_bounded_ackermann_dependence_framework Ω τ G → Prop) : Prop :=
  ∀ (Ω τ : Type) [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] [IsAlgClosed Ω] [Fintype τ] (G : ℕ) (M : valuation_data_structure_bounded_ackermann_dependence_framework Ω τ G), P Ω τ G M

section
variable {Ω τ : Type} [Field Ω] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems Ω] [Fintype τ] {G : ℕ} (M : valuation_data_structure_bounded_ackermann_dependence_framework Ω τ G)
def valuation_data_structure_bounded_ackermann_dependence_framework.compatibility_condition_extension_data_boundedness (u : Ω) : Prop := M.O.valuation (u - algebraMap algebraic_closure_Q_ideal_saturation_main_theorems Ω (M.val u)) < 1
def valuation_data_structure_bounded_ackermann_dependence_framework.ht (u : Ω) : ℝ := ht_power_le_one (M.val u)
end

end bounded_ackermann_dependence_framework
