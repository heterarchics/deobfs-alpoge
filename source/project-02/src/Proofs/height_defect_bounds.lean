import Proofs.scheme_height_bounds_3

namespace bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame

open Module

def holds_free_lattice_evaluation (p : ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N],
    height_data_structure_scheme_height_bounds K W N → Prop) : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N]
  [Module ℚ N] (Z : height_data_structure_scheme_height_bounds K W N), Z.entropy_admissibility → p K W N Z

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] (Z : height_data_structure_scheme_height_bounds K W N)

def sup_value (s : ℝ) (A A' : Submodule K W) : ℝ := Z.B Z.H (Z.c A' - Z.c A) + s * Z.B Z.f (Z.c A' - Z.c A)

noncomputable def affine_ratio_map (A A' : Submodule K W) : ℝ :=
  rank_in_subset A A' * (Z.ch A' - Z.ch A) - Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)

def q (D : N) : ℝ := Z.B Z.H D ^ 2 - Z.B Z.H Z.H * Z.B D D

def index_type_resolution_approximation_system : Prop := holds_free_lattice_evaluation fun _ _ N _ _ _ _ _ Z => 0 < Z.B Z.f Z.H ∧
  (∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2) ∧
  (∀ P D, 0 < Z.B P P → 0 < Z.B Z.f P → 0 < Z.B D D → 0 ≤ Z.B P D → 0 < Z.B Z.f D) ∧
  ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ), (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2

def approximation_boundedness : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ _ _ _ Z => ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' →
  rank_in_subset A A' ≤ r → (∀ A'', A ≤ A'' → A'' ≤ A' → rank_in_subset A A' * sup_value Z s A A'' ≤ rank_in_subset A A'' * sup_value Z s A A' + δ) →
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * affine_ratio_map Z A A' ≤ C * δ ^ 2

def congruence_subgroups_units : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ _ _ _ Z => ∀ A, A ≠ ⊤ → ∀ η : ℝ, 0 < η → ∃ (A₁ : Submodule _ _) (μ : ℝ), A < A₁ ∧
  sup_value Z 0 A A₁ = μ * rank_in_subset A A₁ ∧ -η ≤ μ ∧ (∀ A'', A ≤ A'' → sup_value Z 0 A A'' ≤ (μ + η) * rank_in_subset A A'') ∧
  (∀ A'', A₁ ≤ A'' → sup_value Z 0 A₁ A'' ≤ (μ + η) * rank_in_subset A₁ A'') ∧ Z.B Z.H Z.H * affine_ratio_map Z A A₁ ≤ η

def power_condition : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ _ _ _ Z => ∀ (A : Submodule _ _) (a : ℝ),
  (∀ A'', A ≤ A'' → sup_value Z 0 A A'' ≤ a * rank_in_subset A A'') → Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * sup_value Z 0 A ⊤

def ultraproduct_transfer_framework : Prop := holds_free_lattice_evaluation fun K W _ _ _ _ _ _ Z => ∀ (Q : Submodule K W) (a : ℝ), finrank K Q = 2 → ∃ C : ℝ, 0 < C ∧
  ∀ X, 0 ≤ Z.B X X → |Z.B Z.H X| ≤ a → ∀ m : ℕ, 0 < m → ∀ l : Fin m → Submodule K W,
    (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) → ∀ E, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X → Z.algebraic_independence_bounding E →
      -C ≤ Z.B E E ∧ Z.B Z.H E ≤ C

def integral_data : Prop := holds_free_lattice_evaluation fun K W _ _ _ _ _ _ Z => ∀ Q : Submodule K W, finrank K Q = 2 → 0 < Z.B (Z.c Q) (Z.c Q) →
  0 ≤ Z.B Z.H (Z.c Q) → 3 * Z.ch Q ≤ Z.B (Z.c Q) (Z.c Q)

def alias_basic_axioms_prop : Prop := index_type_resolution_approximation_system
def implication_axioms_to_approximation : Prop := index_type_resolution_approximation_system → approximation_boundedness
def implication_approximation_to_step : Prop := approximation_boundedness → congruence_subgroups_units
def base_implies_global_bound : Prop := index_type_resolution_approximation_system → congruence_subgroups_units → power_condition
def rank_two_boundedness_prop : Prop := index_type_resolution_approximation_system → ultraproduct_transfer_framework
def implication_axioms_rank_two_to_character : Prop := index_type_resolution_approximation_system → ultraproduct_transfer_framework → integral_data
def weight_exponent_support_bounds : Prop := index_type_resolution_approximation_system → congruence_subgroups_units → power_condition → integral_data → height_inequality_statement_scheme_height_bounds

end bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame
