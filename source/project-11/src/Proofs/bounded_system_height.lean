import Proofs.diophantine_height_bound
import Proofs.homogeneous_polynomial_vanishing
import Proofs.bounded_height_framework
import Proofs.alg_indep_bounding_framework
import Proofs.auxiliary_height_bound
import Proofs.successor_growth_iterate

noncomputable section

namespace multivariate_polynomial_homogeneous.height_bound_main

open _root_.diophantine_approximation_height_bounds _root_.NumberField Height MvPolynomial Module

def bounded_solution_property_height_bound_main_2 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
      bounded_height_framework.number_field_smoothness d ι κ n s k (G k) (G k)

def height_bounded_system (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g 𝓜.dl ∧
    bounded_height_framework.V.algebraic_independence_bounding.bounded_univariate_poly_of_mv g 𝓜.W ∧ (∀ f, bounded_height_framework.V.algebraic_independence_bounding.bounded_univariate_poly_of_mv g (𝓜.el f)) ∧
      ∀ β, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (𝓜.P β)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.main_bounded_solution_theorem (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ) (δ C : ℝ), 0 < s → root_system_properties_multivariate_polynomial_homogeneous 𝓜 I →
    existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I → height_bounded_system g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → (∀ g, ht (c g) ≤ ρ * J) →
          ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl ≠ 0 →
          polynomial_eval_via_hom c t ϑ 𝓜.W = 0 → (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl * v f =
              polynomial_eval_via_hom c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              bounded_height_framework.V.weighted_log_height (fun β => (v (𝓜.lattice_elem_from_scalars β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            multivariate_polynomial_homogeneous.small_height_root_exists e (r * J) t

structure algebraic_system (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] algebraic_system.fintype

def algebraic_system.system_height_bounded {σ : Type} (S : algebraic_system σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (S.H j)) ∧ ∀ i, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (S.R i)

def algebraic_system.system_solution_condition {σ F : Type} [Fintype σ] [Field F] (S : algebraic_system σ) (c : S.γ → F)
    (t : σ → F) : Prop :=
  bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding S.U S.H c ∧
    bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding S.T
      (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def algebraic_system.combined_coefficient_map_height_bound_main_2 {σ F : Type} (S : algebraic_system σ) (c : S.γ → F) (t : σ → F) :
    S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def height_bound_condition_height_bound_main_2 (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] (x : ι → F) (v : σ → ι → F) : Prop :=
  ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
    (∀ w, bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant x v (a w) ≠ 0) ∧ (∀ w, bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant x v (b w) ≠ 0) ∧
      (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        bounded_height_framework.V.weighted_log_height (bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant x v) (fun I s => x (I s)) a b

def main_height_bound_property_height_bound_main_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : algebraic_system σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (ρ i)) → S.system_height_bounded g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
      1 ≤ g' * r → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x v →
        S.system_solution_condition c (x ∘ .inl) → height_bound_condition_height_bound_main_2 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G g) (x ∘ .inl) ∨
          bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G g) (S.combined_coefficient_map_height_bound_main_2 c (x ∘ .inl)) ∨
          multivariate_polynomial_homogeneous.small_height_root_exists (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.inductive_descent_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : algebraic_system σ) (c : S.γ → F)
    (t : σ → F), Fintype.card σ ≤ g → S.system_height_bounded g → S.system_solution_condition c t →
    (bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence g (S.combined_coefficient_map_height_bound_main_2 c t) → ∃ (S' : algebraic_system σ) (c' : S'.γ → F),
      S'.system_height_bounded (G g) ∧ S'.system_solution_condition c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (multivariate_polynomial_homogeneous.small_height_root_exists g r fun i : S.T => t i) → ∃ (S' : algebraic_system σ) (c' : S'.γ → F),
      S'.system_height_bounded (G g) ∧ S'.system_solution_condition c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
        S'.T.card < S.T.card

def direct_height_bound_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x v → height_bound_condition_height_bound_main_2 g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
      bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G g) (x ∘ .inl)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
    bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def unique_solution_height_property (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (ρ i)) → bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x v →
    (∀ v', bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x v' → v' = v) ∧ (∀ s l, bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression (G g) x (v s l)) ∧
      ∀ I, bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression (G g) x (bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant x v I)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_height_bound_main_2 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.combined_lift_properties_conjunction (G : ℕ → ℕ) : Prop :=
  auxiliary_theorem_statement G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_height_bound_main_2 G) ∧ elimination_height_bounds.growth_valuation_discriminant_bounds G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_height_bound_main_2 G) ∧
    log_height_bound_height_bound_main_2 G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_height_bound_main_2 G) ∧
    homogeneous_poly_or_size_bound G G ∧ homogeneous_poly_height_bound_height_bound_main_2 G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_height_bound_main_2 G) ∧
      pair_height_inequality_height_bound_main_2 G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_height_bound_main_2 G)

def iterated_bound_base (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (combined_degree_bound_bounded_height_framework j) + 1) * (combined_degree_bound_bounded_height_framework j + 1)

def seven_fold_iterated_bound (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) : ℕ → ℕ := bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing^[7] (iterated_bound_base B combined_degree_bound_bounded_height_framework)

def base_bound_satisfies_properties : Prop :=
  ∀ B combined_degree_bound_bounded_height_framework : ℕ → ℕ, bounded_height_framework.finite_type_bound_property B → bounded_height_framework.oracle_property combined_degree_bound_bounded_height_framework →
    bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds (iterated_bound_base B combined_degree_bound_bounded_height_framework) ∧ bounded_solution_property_height_bound_main_2 (iterated_bound_base B combined_degree_bound_bounded_height_framework)

def lift_implies_inductive_descent : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → bounded_height_framework.V.algebraic_independence_bounding.inductive_descent_property G'

def triple_lift_implies_all_properties : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 3 G G' → bounded_height_framework.V.algebraic_independence_bounding.size_parameter_class.entropy_admissibility G'

def triple_lift_with_height_bound_preserves_main_theorem : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 3 G G' → bounded_solution_property_height_bound_main_2 G →
    bounded_height_framework.V.algebraic_independence_bounding.main_bounded_solution_theorem G'

def step1_lift_preserves_height_bound_property : Prop :=
  ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G G' → bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.size_parameter_class.entropy_admissibility →
    bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.main_bounded_solution_theorem → main_height_bound_property_height_bound_main_2 G'

def step2_preserves_direct_height_bound : Prop :=
  ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 2 G G' → bounded_height_framework.V.algebraic_independence_bounding.inductive_descent_property G → main_height_bound_property_height_bound_main_2 G → direct_height_bound_property G'

def step1_preserves_combined_lift_properties : Prop :=
  ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G G' → bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.size_parameter_class.entropy_admissibility →
    bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G direct_height_bound_property → bounded_height_framework.V.algebraic_independence_bounding.combined_lift_properties_conjunction G'

def computability_of_combined_lift_properties : Prop :=
  bounded_height_framework.V.algebraic_independence_bounding.computability_preservation_algebraic_independence_bounding → ∀ B combined_degree_bound_bounded_height_framework : ℕ → ℕ, Computable B → Computable combined_degree_bound_bounded_height_framework →
    bounded_height_framework.V.algebraic_independence_bounding.combined_lift_properties_conjunction (seven_fold_iterated_bound B combined_degree_bound_bounded_height_framework) →
      Computable (seven_fold_iterated_bound B combined_degree_bound_bounded_height_framework) ∧ elimination_height_bounds.exists_computable_pair_relation_with_computability

section step_finite_decomposition

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem minimal_bound_exists_2.at {i : ℕ} (h : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G^[99 ^ i] P) (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.degree_lower_bound_by_height hij)

theorem minimal_bound_exists_2.next {i : ℕ} (h : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G^[99 ^ i] P) (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G)
    (hi : i ≤ 99 := by norm_num) : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure (bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing G)^[99 ^ 0] P :=
  fun _ h' => h _ fun b => (hG.iterate_pow_ninety_nine_le_diag hi b).trans (h' b)

theorem lift_step.hereditary_step (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (i : ℕ)
    (h : ∀ G', bounded_height_framework.V.algebraic_independence_bounding.Lift G^[99 ^ i] G' → P G') : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.lift_via_iterate_power i h')

theorem lift_step.hereditary_base_case (hG : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G)
    (h : ∀ G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G^[99 ^ 0] G' → P G') :
    bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure (bounded_height_framework.V.algebraic_independence_bounding.diag_is_fast_growing G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

end step_finite_decomposition

end multivariate_polynomial_homogeneous.height_bound_main
