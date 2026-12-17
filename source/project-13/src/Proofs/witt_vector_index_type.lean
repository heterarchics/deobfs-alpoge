import Proofs.minkowski_subspace_constraints
import Proofs.witt_vector_frobenius_2
import Proofs.eliminating_polynomial_construction
import Proofs.weight_bound_inductive_estimates

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

abbrev move_type (r : ℕ) : Type := index_type_algebraic_number_theory_minkowski r

namespace move_type
variable {r : ℕ}
abbrev index_zero_index_type_constructors_3 : move_type r := .inl 0
abbrev index_one_index_type_constructors_3 : move_type r := .inl 1
abbrev beta : move_type r := .inl 2
abbrev index_type_constructor : move_type r := .inl 3
abbrev zeta : move_type r := .inl 4
abbrev delta_index : move_type r := .inl 5
abbrev epsilon_index : move_type r := .inl 6
abbrev lead : move_type r := .inl 7
abbrev eta_index : move_type r := .inl 8
abbrev theta_index : move_type r := .inl 9
abbrev index_var (j : Fin (r ^ 2 + 1)) : move_type r := .inr j
end move_type

abbrev ring_dim (r m : ℕ) : move_type r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def evaluate_witt_polynomials (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) :
    tree_lift_data p (Fin 5) (computable_with_exp_bound K (ring_dim r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* computable_with_exp_bound K (ring_dim r m))) (teichm_ller_lift p (ring_dim r m) K) (ρ j)

def submodule_from_evaluated_polynomials (k : ℕ) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) :
    Submodule K (computable_with_exp_bound K (ring_dim r m)) :=
  evaluation_submodule_bounded_height_framework p K (m + 1) k (evaluate_witt_polynomials p K r m ρ)

def variable_to_witt (y : move_type r) : computable_with_exp_bound K (ring_dim r m) := map_stab p (ring_dim r m) K (X y)

def base_pair : tree_lift_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m)) :=
  ![teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3, teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3]

def construct_polynomials_from_witt_data (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (move_type r) (WittVector p K) :=
  constraint_system_algebraic_number_theory_minkowski r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def eval2_witt_map_weighted_homogeneous_ideal_bound (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (computable_with_exp_bound K (ring_dim r m)) :=
  eval₂ (WittVector.map (C : K →+* computable_with_exp_bound K (ring_dim r m))) (base_pair p K r m) G

def interpolation_product {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (computable_with_exp_bound K (ring_dim r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 - WittVector.map C (θ w) * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3)

end

def height_bound_max_expression (q r : ℕ) (τ : move_type r → ℝ) : ℝ :=
  max (τ move_type.index_zero_index_type_constructors_3) (max (τ move_type.index_one_index_type_constructors_3) ((r * τ move_type.beta + τ move_type.index_type_constructor) / q))

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (evaluation_submodule_height_bound_framework_4)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (restricted_evaluation_sum twisted_gl_map witt_p_weight)

def witt_divisibility_prop : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (I : grid_index_type (const_fin_fun 2 (m + 1))) (y : move_type r)
    (L U : WittVector p (computable_with_exp_bound K (ring_dim r m)))
    (N : ℕ), P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * degree_2 p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) ∉ (U.coeff j).vars) →
    ∃ R : computable_with_exp_bound K (ring_dim r m),
      ev K (const_fin_fun 2 (m + 1)) ![L, WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U]
          (D p K I P) =
        variable_to_witt p K r m y ^ N * R

def witt_weight_descent_prop : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : move_type r) (N : ℕ)
      (Q R : computable_with_exp_bound K (ring_dim r m))
    (ω : move_type r → ℝ) (γ : ℝ), Q = variable_to_witt p K r m y ^ N * R → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω γ →
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω (γ - N * ω y)

def frobenius_power_monomial_lift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → move_type r) (N : Fin n → ℕ)
    (Q : computable_with_exp_bound K (ring_dim r m)), Function.Injective y → (∀ j, ∃ R, Q = variable_to_witt p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, variable_to_witt p K r m (y j) ^ N j) * R

def witt_vector_algebra_map : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ)
      (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1)))
    (x : tree_lift_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m)))
    (w : WittVector p (computable_with_exp_bound K (ring_dim r m))) (D' Λ Γ : ℝ),
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * evaluate_witt_polynomials p K r m ρ j₀ * w]) P -
        restricted_evaluation_sum p K m P x ![0, WittVector.map C c' * evaluate_witt_polynomials p K r m ρ j₀ * w] ∈
      submodule_from_evaluated_polynomials p K r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((Λ + Γ) * D')

def witt_vector_polynomial_factorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (computable_with_exp_bound K (ring_dim r m))),
    WittVector.truncate (m + 1) (interpolation_product p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p
            ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) +
          eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def filtered_module_membership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) (j₀ : Fin 5)
    (c' : WittVector p K)
    (Y w : WittVector p (computable_with_exp_bound K (ring_dim r m))) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (interpolation_product p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
        WittVector.map C c' * evaluate_witt_polynomials p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (witt_p_weight p (const_fin_fun 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤
        Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p
        ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) + Y * w).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1
                         (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m)) →
    (interpolation_product p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (base_pair p K r m) P -
        ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          restricted_evaluation_sum p K m P
            ![WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3,
              WittVector.map C (θ v) * (WittVector.teichmuller p
                  ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) + Y * w]
            ![0, WittVector.map C c' * evaluate_witt_polynomials p K r m ρ j₀ * w] ∈
      submodule_from_evaluated_polynomials p K r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def divisibility_by_power_of_variable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (y : move_type r) (L U : WittVector p (computable_with_exp_bound K (ring_dim r m)))
    (E' : tree_lift_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m))) (N : ℕ), P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g → (N : ℝ) ≤
        g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) ∉ (U.coeff j).vars) →
    ∃ R, restricted_evaluation_sum p K m P ![L, WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U] E' =
        variable_to_witt p K r m y ^ N * R

def frobenius_coefficient_identities : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    map_stab p (ring_dim r m) K (map (twisted_gl_map p K m) (ρ j)) ∈ submodule_from_evaluated_polynomials p K r m k ρ

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (submodule_intersection_construction_height_bound_framework_4 submodule_span_product bound_q_s_l_m bound_r_s_l_m bound_s_l_m_alt bound_q_m bound_s_l_m global_bound_constant)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (graded_subgroup_construction norm_closure_properties weighted_homogeneous_ideal_bound ghost_component_weight witt_p_weight bound_div_16)
open bounded_height_framework.height_bound_framework (homogeneous_decomposition_statement_height_bound_framework_4)
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def jacobian_determinant_polynomial_witt_vector_decomposition (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (move_type r) K :=
  ∏ j, X (move_type.index_var j) ^ (ex r j - 1)

def weighted_bound_estimates : Prop := graded_subgroup_construction → norm_closure_properties → filtered_module_membership → divisibility_by_power_of_variable → weighted_homogeneous_ideal_bound →
    witt_weight_descent_prop →
  homogeneous_decomposition_statement_height_bound_framework_4 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (N₀ : ℕ),
    P ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (witt_p_weight p (const_fin_fun 2 (m + 1))) N₀ →
    ∃ tree_lift_data : computable_with_exp_bound K (ring_dim r m),
      variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P -
          variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_lift_data ∈
        submodule_from_evaluated_polynomials p K r m k (construct_polynomials_from_witt_data p K r (bound_q_m q m) g₀ θ s₀ n₀ M) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ) ∧
      tree_lift_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ) ∧
      ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
        tree_lift_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ
          ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta)

def witt_subring_supported_away : Prop := graded_subgroup_construction → norm_closure_properties → filtered_module_membership → divisibility_by_power_of_variable → frobenius_power_monomial_lift →
    homogeneous_decomposition_statement_height_bound_framework_4 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (N₀ : ℕ),
    P ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (witt_p_weight p (const_fin_fun 2 (m + 1))) N₀ →
    ev K _ (base_pair p K r m) P ∈
      (Submodule.span K {map_stab p (ring_dim r m) K (jacobian_determinant_polynomial_witt_vector_decomposition K r) ^ bound_s_l_m_alt s l m} ⊔
          submodule_from_evaluated_polynomials p K r m k (construct_polynomials_from_witt_data p K r (bound_q_m q m) g₀ θ s₀ n₀ M)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ)

def valuation_ball_decomposition : Prop := ghost_component_weight → weighted_bound_estimates → witt_subring_supported_away → frobenius_coefficient_identities →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    map_stab p _ K h ∈ submodule_span_product p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (tree_lift_data A : Fin n → computable_with_exp_bound K (ring_dim r m)),
      variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
            map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) -
          ∑ j, variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_lift_data j * A j ∈
        submodule_from_evaluated_polynomials p K r m k (construct_polynomials_from_witt_data p K r (bound_q_m q m) g₀ θ s₀ n₀ M) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * bound_div_16 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 κ ∧
          tree_lift_data j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * bound_div_16 q r s l m κ : ℝ) ∧
        (∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
          tree_lift_data j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ
            ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ
                move_type.beta)) ∧
        tree_lift_data j ∈ (Submodule.span K {variable_to_witt p K r m move_type.lead ^ bound_s_l_m_alt s l m} ⊔
            submodule_from_evaluated_polynomials p K r m k (construct_polynomials_from_witt_data p K r (bound_q_m q m) g₀ θ s₀ n₀ M)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (4 * bound_div_16 q r s l m κ : ℝ)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open bounded_height_framework.height_bound_framework (submodule_span_product bound_q_s_l_m bound_q_m global_bound_constant recursive_sequence_definition)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (ghost_component_weight)

def submodule_family_construction (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : witt_vector_over_Zp p) (θ : Fin n → witt_vector_over_Zp p)
    (s₀ n₀ M : witt_vector_over_Zp p)
    (τ : move_type r → ℝ) : ℕ → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim r m)) :=
  p_adic_null_submodule p (m + 1) k (constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) (product_linear_factors_witt_vector_height_bounds_3 g₀ θ) s₀ n₀ M) (constant_zero_sequence r)
      (recursive_sequence_base_and_step q s l m κ) τ
    (recursive_sequence_definition 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r))

def shifted_embedding_fixpoints : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 →
      h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (move_type r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X move_type.index_zero_index_type_constructors_3 ^ δ = aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h * Q₁ + X
          move_type.index_zero_index_type_constructors_3 ^ G * Q₂ +
        (X move_type.eta_index * X move_type.index_zero_index_type_constructors_3 + X move_type.theta_index * X move_type.index_one_index_type_constructors_3 - C c) * Q₃

def p_adic_submodule_membership_witt_vector_decomposition_3 : Prop := ghost_component_weight → weighted_bound_estimates → witt_subring_supported_away → frobenius_coefficient_identities → valuation_ball_decomposition →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_over_Zp p) (θ : Fin q → witt_vector_over_Zp p) (s₀ n₀ M : witt_vector_over_Zp p),
      IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h ∈ submodule_span_product p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m θ (r ^ 2) l
             (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
    map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * aeval
             ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) ∈
      (submodule_family_construction p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submodule_from_evaluated_polynomials p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k
            (construct_polynomials_from_witt_data p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r (bound_q_m q m) g₀ θ s₀ n₀ M)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((global_bound_constant 1 q r s l m κ / 2 : ℕ) : ℝ)

def degree_bound_frobenius_twist : Prop := frobenius_coefficient_identities → shifted_embedding_fixpoints →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_over_Zp p) (θ : Fin q → witt_vector_over_Zp p) (s₀ n₀ M : witt_vector_over_Zp p),
      IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ (bound_q_s_l_m q s l m + δ)) ∈
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X move_type.index_zero_index_type_constructors_3) ^ recursive_sequence_base_and_step q s l m κ 1} ⊔
        submodule_from_evaluated_polynomials p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k
            (construct_polynomials_from_witt_data p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r (bound_q_m q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (X move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h)}) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((global_bound_constant 1 q r s l m κ / 2 : ℕ) : ℝ)

def monomial_weight_bounds : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      (δ : ℕ), δ ≤ κ →
    ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
      map_stab p (ring_dim r m) K (X move_type.index_zero_index_type_constructors_3 ^ (bound_q_s_l_m q s l m + δ)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1
               (global_bound_constant 1 q r s l m κ : ℝ) ∧
      map_stab p (ring_dim r m) K (X move_type.index_zero_index_type_constructors_3 ^ (bound_q_s_l_m q s l m + δ)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ (recursive_sequence_definition 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r) 1)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds
open bounded_height_framework.height_bound_framework (bound_q_s_l_m bound_q_m global_bound_constant power_sum_coefficient_sequence bound_with_kappa bound_m_times_base recursive_sequence_definition)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (ghost_component_weight)

theorem final_main_theorem_witt_vector_decomposition (poly_eval_hypothesis : ghost_component_weight) (h_extra_13 : weighted_bound_estimates) (h_poly_eval_2 : witt_subring_supported_away) (h_intro_var_14 : frobenius_coefficient_identities)
    (h_identity_fixes_period : valuation_ball_decomposition) (h_weight_bound_7 : p_adic_submodule_membership_witt_vector_decomposition_3) (h_nonzero_degree_zero : shifted_embedding_fixpoints) (matrix_reduction_2 : degree_bound_frobenius_twist)
    (algebraic_input : monomial_weight_bounds) : existence_of_eliminating_polynomial_witt_vector_height_bounds_3 := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by
    unfold power_sum_coefficient_sequence bound_with_kappa; positivity
  have hSB : global_bound_constant 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s l m κ
          (1 + 1)) := rfl
  have norm_inv_two_real_le_one : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by
      unfold power_sum_coefficient_sequence bound_with_kappa
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (bound_q_m q m + bound_m_times_base s l m + bound_q_s_l_m q s l m + power_sum_coefficient_sequence 1 q s
        l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hhom, hδ, hmem⟩ := hC p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) θ (r ^ 2) hθ norm_inv_two_real_le_one hκ
  refine ⟨bound_q_s_l_m q s l m + δ, ?_⟩
  have degree_le_x : 2 * (global_bound_constant 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := h_weight_bound_7 poly_eval_hypothesis h_extra_13 h_poly_eval_2 h_intro_var_14 h_identity_fixes_period q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs
      hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := matrix_reduction_2 h_intro_var_14 h_nonzero_degree_zero q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ height_bound_with_discriminant_height_and_lattice_definitions hhom hδ
  obtain ⟨h2, h3⟩ := algebraic_input q s l m κ r hq hr p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) δ hδ τ hτ
  have key := bounded_height_framework.A.null_space_inductive_chain (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : move_type r => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) (product_linear_factors_witt_vector_height_bounds_3 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := recursive_sequence_definition 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r))
    (U := fun j _ => map_stab p _ _ (X (constant_zero_sequence r j)) ^ recursive_sequence_base_and_step q s l m κ j)
    (F := fun j => if j = 0 then
      map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
               (X move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h)
      else map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ (bound_q_s_l_m q s l m + δ)))
    (d := 1) le_rfl degree_le_x ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨bounded_height_framework.A.integral_monotone_weight_bound_inductive_estimates (by exact_mod_cast hk) h2, h3⟩

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end
