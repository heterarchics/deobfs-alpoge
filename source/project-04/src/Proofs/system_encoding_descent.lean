import Proofs.analytic_curve_integral_closure
import Proofs.jacobian_chart_compatibility
import Proofs.cone_valuation_inequality_3

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open Cone

variable {g : ℕ}

def step_function_structure_matrix_step_filtration_foundations.pad_with_one {R : Type} [CommRing R] {N : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g) (co : Fin N → ℕ × ℤ) (p : Fin N) : R :=
  C.c (co p).1 (co p).2

def step_function_structure_matrix_step_filtration_foundations.separated_uniform_bound {R : Type} [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g) (S : Finset ℕ) : Prop :=
  C.good_hypotheses ∧ C.compatible_shift_sequences ∧ C.sub_equiv_mapped_inductive ∧ C.cardinality_delta_norm_bounds = S

structure system_encoding_conditions (g : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → ℕ × ℤ) (cell : Fin Q.r → Finset ℕ) : Prop where
  box : Set.range co = full_index_range g ∧ (∀ p, Q.wt p = (co p).2) ∧ ∀ p, p ∈ Q.discriminant_bound_polynomial_coefficient_height_bounds ↔ co p ∈ tail_index_range g
  arithmetic_inequality_main : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | is_admissible_index_set g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ C : step_function_structure_matrix_step_filtration_foundations L g, C.separated_uniform_bound S₀ ∧ C.pad_with_one co = x
  triple_from_pair : ∀ (L : Type) [Field L] [CharZero L] (C : step_function_structure_matrix_step_filtration_foundations L g), C.separated_uniform_bound S₀ → ∀ z,
    z ∈ Q.triple_from_pair (C.pad_with_one co) ↔ ∃ b D, C.valid_transition (cell z.1) b D ∧ D.pad_with_one co = z.2
  nsmul_kernel_card_eq : ∀ (L : Type) [Field L] [CharZero L] (C : step_function_structure_matrix_step_filtration_foundations L g) S b, C.separated_uniform_bound S₀ → Q.valid_transition (C.pad_with_one co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (C.pad_with_one co) b) (pderiv (Sum.inr l) (Q.constrained_kernel_image_submodule S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : step_function_structure_matrix_step_filtration_foundations R g) S, IsUnit (small g : R) → D.good_hypotheses → D.sub_equiv_mapped_inductive → D.cardinality_delta_norm_bounds = cell S →
    D.discriminant_divisibility_discriminant_fiber_algebra fun l => aeval (D.pad_with_one co) (Q.δ S l)

def existence_of_encoding_system : Prop := ∀ G G', level_relation 1 G G' → ∀ (g : ℕ) (S₀ : Finset ℕ), 0 < g → is_admissible_index_set g S₀ →
  ∃ Q co cell, system_encoding_conditions g S₀ Q co cell ∧ Q.size_bound_class (G' g)

def holds_for_all_encodings (P : System → Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → system_encoding_conditions g S₀ Q co cell → P Q

def Val_valid_encoding_pair (Q : System) {R : Type} [CommRing R] (x : Fin Q.N → R) {len : ℕ} (w : Fin 5 → Fin len → R) (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (ρ : R →+* L), Q.is_cone_point (ρ ∘ x) ∧ (∀ i, ∃ l, ρ (w i l) ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ l, ∃ l', O.valuation (ρ (w 3 l)) ≤ O.valuation (ρ (w 2 l'))) ∧ (Q.is_local_section_tuple (ρ ∘ x) →
      (∀ a, Q.equiv_structure (ρ ∘ x) O a ↔ ∀ l', ∃ l, O.valuation (a ^ m * ρ (w 1 l')) ≤ O.valuation (ρ (w 0 l))) ∧
      (Q.good_function_structure_probabilistic_independence_bounds (ρ ∘ x) O ↔ ∃ l', ∀ l, O.valuation (ρ (w 2 l)) ≤ O.valuation (ρ (w 3 l'))))

def descent_to_finitely_generated_subalgebra_integral_covering_and_lifting : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.entropy_admissibility → Q.is_cone_point x → Q.is_local_section_tuple (algebraMap K L ∘ x) → (Q.triple_from_pair (algebraMap K L ∘ x)).encard ≤ c →
    ∃ (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (len : ℕ) (w : Fin 5 → Fin len → R), R.FG ∧ (∀ p, (x' p : K) = x p) ∧
      Val_valid_encoding_pair Q x' w (Q.step_three c) ∧ insert 0 (Set.range fun l => (w 4 l : K)) = insert 0 (Set.range (Q.pow x))

def action_2 {R X : Type} [CommRing R] {len : ℕ} (ρ : X → R →+* ℂ) (w : Fin len → R) (x : X) : ℝ :=
  Real.log (main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation fun l => ρ x (w l))

def height_bound_via_log_differences : Prop := ∀ g S₀ Q co cell, 0 < g → system_encoding_conditions g S₀ Q co cell → ∀ (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (C : step_function_structure_matrix_step_filtration_foundations R g) (len m n : ℕ) (w : Fin 5 → Fin len → R) (X : Type) [TopologicalSpace X]
  (U : structure_with_polynomial_data X n) (ρ : X → R →+* ℂ), C.separated_uniform_bound S₀ → 0 < m → Val_valid_encoding_pair Q (C.pad_with_one co) w m → U.valid_branch_chart →
  (∀ a, U.polynomial_growth_holomorphic fun x => ρ x a) → chart_transition_condition U (fun x => C.map (ρ x))
    ((m : ℝ)⁻¹ • (action_2 ρ (w 0) - action_2 ρ (w 1))) (action_2 ρ (w 2) - action_2 ρ (w 3))

def step_function_structure_matrix_step_filtration_foundations.top_val (C : step_function_structure_matrix_step_filtration_foundations ℂ g) : ℝ := ∑ p ∈ full_index_range g with 0 < p.2, ‖C.c p.1 p.2‖ ^ (2 * (small g / p.2.toNat))

def diophantine_approximation_bound_integral_covering_and_lifting : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (C : X → step_function_structure_matrix_step_filtration_foundations ℂ g)
  (ψ : X → ℝ), 0 < g → U.connected_branch_chart → U.HasGoodLimit ψ → (∀ j w, U.polynomial_growth_holomorphic fun x => (C x).c j w) →
  (∀ x ∈ U.Ω, (C x).separated_uniform_bound S₀ ∧ IsIntegrallyClosed (C x).ring) →
  (∀ σ, U.modular_equation_condition σ → ∃ N e C', entropy_axioms_full (C ∘ σ) N e C' ∧ log_growth_condition_height_bound_conjectures_3 σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.algebraic_independence_bounding ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (C x).top_val) + ε • U.α)) ∧
    (n = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, C x = D)

def encoding_implies_height_bound : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, is_admissible_index_set g S₀ → ∃ Q co cell, system_encoding_conditions g S₀ Q co cell ∧ Q.cone_system_height_sum_bound r ε B) →
    uniform_height_bound_statement_height_bound_conjectures_3_2 g r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def explicit_height_bound_integral_covering_and_lifting : Prop := ∀ s g : ℕ, 0 < g → g ≤ s → uniform_height_bound_statement_height_bound_conjectures_3_2 g s (1 / (s + 1)) (ack 19 (s + 5))

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
