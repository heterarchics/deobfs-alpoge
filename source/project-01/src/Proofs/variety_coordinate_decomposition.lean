import Mathlib
import Proofs.j_invariant_hecke_relation
import Proofs.analytic_foundation_beta
import Proofs.analytic_germ_valuation
import Proofs.matrix_content_modular_forms
import Proofs.monomial_span_vanishing
import Proofs.gamma_transform_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.E

noncomputable section

def variety_with_polynomial_zero_set {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (F : MvPolynomial (Fin n) K) : Set (Fin n → ℂ) :=
  {x | x ∈ complex_affine_variety p ∧ MvPolynomial.aeval x F = 0}

def toC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun k => algebraMap K ℂ (y k)

def bounded_coordinate_condition_set {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ C.V ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ root_coefficient_relations N x i k ∧ root_coefficient_relations N' x i' k'}

def finite_rational_points_property : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ F : MvPolynomial (Fin n) K, F ∉ p →
          (variety_with_polynomial_zero_set p F).Finite ∧ ∀ x ∈ variety_with_polynomial_zero_set p F, ∃ y ∈ affine_variety p, x = toC y

def substitution_degree_bounds : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∃ C : step_function_structure_matrix_step_filtration_foundations n, C.V = complex_affine_variety p ∧
          (∀ k : Fin n, k ∈ C.S ↔ ∀ a : K, MvPolynomial.X k - MvPolynomial.C a ∉ p) ∧
            ∀ k : Fin n, k ∉ C.S → ∃ a : K, C.c k = algebraMap K ℂ a

def weighted_finsupp_sum_def : Prop := finite_rational_points_property ∧ substitution_degree_bounds

def grid_pair : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ T : Finset (Fin n), generic_coordinates T p →
          ∀ C : step_function_structure_matrix_step_filtration_foundations n, C.V = complex_affine_variety p → ∀ P : analytic_data_structure n, Over P C → Indep P (C.S ∩ T)

def subpolynomial_growth_bound : Prop :=
  ∀ (n : ℕ) (C : step_function_structure_matrix_step_filtration_foundations n) (i k i' k' : Fin n), s(i, k) ≠ s(i', k') →
    (∀ P : analytic_data_structure n, Over P C → Indep P (abc_analytic_foundation.H.analytic_log_bound C.S i k i' k')) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ is_algebraic_conjugate (C.c a)) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ j_related_by_hecke N (C.c a) (C.c b)) →
    ∀ ε : ℝ, 0 < ε → ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (bounded_coordinate_condition_set C i k i' k' X).Finite ∧ ((bounded_coordinate_condition_set C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε

def lie_adjugation_intertwining : Prop := subpolynomial_growth_bound

def main_implication_chain_independence_and_growth_bounds : Prop := weighted_finsupp_sum_def → grid_pair → subpolynomial_growth_bound → abc_analytic_foundation.countable_fields

def all_hypotheses_conjunction_independence_and_growth_bounds : Prop := weighted_finsupp_sum_def ∧ grid_pair ∧ lie_adjugation_intertwining

def lemma_chain_to_independence : Prop :=
  abc_analytic_foundation.I.good_uniformization_hypotheses → abc_analytic_foundation.J.class_polynomial_exists → abc_analytic_foundation.J.matrix_relation_conjecture → abc_analytic_foundation.J.relation_axioms → abc_analytic_foundation.P.galois_sum_bound → abc_analytic_foundation.P.s_unit_equation_bound → finite_rational_points_property → grid_pair

def e_condition_prop : Prop :=
  abc_analytic_foundation.P.almost_finite_zeros → abc_analytic_foundation.J.matrix_relation_conjecture → abc_analytic_foundation.J.relation_axioms → abc_analytic_foundation.J.j_combined_conditions → abc_analytic_foundation.H.galois_module_rank_bound → subpolynomial_growth_bound

theorem eq_independence_and_growth_bounds {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : step_function_structure_matrix_step_filtration_foundations n) (hC : C.V = complex_affine_variety p)
    (i k i' k' : Fin n) (X : ℝ) : bounded_separated_set p i k i' k' X = bounded_coordinate_condition_set C i k i' k' X := by
  unfold bounded_separated_set bounded_coordinate_condition_set
  rw [hC]

theorem monotone_in_X_independence_and_growth_bounds {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (i k i' k' : Fin n) {X X' : ℝ} (h : X ≤ X') :
    bounded_coordinate_condition_set C i k i' k' X ⊆ bounded_coordinate_condition_set C i k i' k' X' := by
  rintro x ⟨hx, N, N', hN, hN', hr, hr'⟩
  exact ⟨hx, N, N', hN.trans h, hN'.trans h, hr, hr'⟩

theorem empty_below_one {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) (i k i' k' : Fin n) {X : ℝ} (h : X < 1) :
    bounded_coordinate_condition_set C i k i' k' X = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, N, N', hN, -, hr, -⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hr.lam_ge_1
  linarith

theorem toC_y_in_cell_V {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : step_function_structure_matrix_step_filtration_foundations n) (hC : C.V = complex_affine_variety p)
    (y : Fin n → K) (hy : y ∈ affine_variety p) : toC y ∈ C.V := by
  rw [hC]
  exact ideal_zero_locus_map_to_complex p y hy

theorem algebraMap_eq_cell_c_off_S {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : step_function_structure_matrix_step_filtration_foundations n) (hC : C.V = complex_affine_variety p)
    (y : Fin n → K) (hy : y ∈ affine_variety p) (a : Fin n) (ha : a ∉ C.S) :
    algebraMap K ℂ (y a) = C.c a :=
  C.const a ha (toC y) (toC_y_in_cell_V p C hC y hy)

theorem main_implication_chain_holds_independence_and_growth_bounds : main_implication_chain_independence_and_growth_bounds := by
  intro fourier_parity implies_euclidean_plane intro_hypothesis_9 K residue_field_alg_inst h_kernel_nonzero_11 iA n p hp hdim i k i' k' kernel_nonzero h_contradiction_2 ε hε
  obtain ⟨C, h_exists_21, -, -⟩ := fourier_parity.2 K n p hp hdim
  have h_ae_linear : ∀ P : analytic_data_structure n, Over P C → Indep P (abc_analytic_foundation.H.analytic_log_bound C.S i k i' k') :=
    fun P hP => implies_euclidean_plane K n p hp hdim {i, k, i', k'} h_contradiction_2 C h_exists_21 P hP
  have h_span_insert : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ is_algebraic_conjugate (C.c a) := by
    intro a ha haS homogeneous_component_mul_of_homogeneous
    obtain ⟨y, hy, hy'⟩ := h_contradiction_2.1 a ha (C.c a) homogeneous_component_mul_of_homogeneous
    exact hy' (algebraMap_eq_cell_c_off_S p C h_exists_21 y hy a haS)
  have h_integral : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ j_related_by_hecke N (C.c a) (C.c b) := by
    intro a ha b hb haS h_lin_indep_5 hab N hN
    obtain ⟨y, hy, hy'⟩ := h_contradiction_2.2 a ha b hb N hab
    rw [algebraMap_eq_cell_c_off_S p C h_exists_21 y hy a haS, algebraMap_eq_cell_c_off_S p C h_exists_21 y hy b h_lin_indep_5] at hy'
    exact hy' hN
  obtain ⟨C0, valuation_compat_3⟩ := intro_hypothesis_9 n C i k i' k' kernel_nonzero h_ae_linear h_span_insert h_integral ε hε
  refine ⟨C0, fun X hX => ?_⟩
  rw [eq_independence_and_growth_bounds p C h_exists_21]
  exact valuation_compat_3 X hX

theorem exists_over_cell_dim_one : ∃ (C : step_function_structure_matrix_step_filtration_foundations 1) (P : analytic_data_structure 1), Over P C :=
  ⟨abc_analytic_foundation.I.trivial_cover_one, abc_analytic_foundation.I.trivial_point_one, abc_analytic_foundation.I.trivial_point_over_trivial_cover⟩

end

end abc_analytic_foundation.E
