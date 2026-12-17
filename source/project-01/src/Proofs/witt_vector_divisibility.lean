import Proofs.witt_vector_index_type

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.height_bound_framework (evaluation_submodule_height_bound_framework_4)
open bounded_height_framework_2.height_bound_framework.polynomial_data_structure (restricted_evaluation_sum scale_lattice_mod_M witt_p_weight)

def divisibility_by_power : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) (y : move_type r) (L U : WittVector p (computable_with_exp_bound K (ring_dim r m)))
    (N : ℕ), P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * degree_2 p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) ∉ (U.coeff j).vars) →
    ∃ R : computable_with_exp_bound K (ring_dim r m),
      ev K (const_fin_fun 2 (m + 1)) ![L, WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U] (D p K I P) =
        variable_to_witt p K r m y ^ N * R

def valuation_divisibility_descent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : move_type r) (N : ℕ) (Q R : computable_with_exp_bound K (ring_dim r m))
    (ω : move_type r → ℝ) (γ : ℝ), Q = variable_to_witt p K r m y ^ N * R → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω γ →
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω (γ - N * ω y)

def coprime_factorization_descent_weighted_homogeneous_ideal_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → move_type r) (N : Fin n → ℕ)
    (Q : computable_with_exp_bound K (ring_dim r m)), Function.Injective y → (∀ j, ∃ R, Q = variable_to_witt p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, variable_to_witt p K r m (y j) ^ N j) * R

def evaluation_difference_bound_weighted_homogeneous_ideal_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (x : valuation_ring_structure p (Fin 2) (computable_with_exp_bound K (ring_dim r m)))
    (w : WittVector p (computable_with_exp_bound K (ring_dim r m))) (D' Λ Γ : ℝ),
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w]) P -
        restricted_evaluation_sum p K m P x ![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w] ∈
      submodule_from_polys p K r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((Λ + Γ) * D')

def witt_vector_polynomial_factorization_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (computable_with_exp_bound K (ring_dim r m))),
    WittVector.truncate (m + 1) (interpolation_product p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) +
          eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def witt_vector_truncation_bound_weighted_homogeneous_ideal_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (computable_with_exp_bound K (ring_dim r m))) (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (interpolation_product p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (witt_p_weight p (const_fin_fun 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) + Y * w).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m)) →
    (interpolation_product p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (base_pair p K r m) P -
        ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          restricted_evaluation_sum p K m P
            ![WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) + Y * w]
            ![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w] ∈
      submodule_from_polys p K r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def teichmuller_divisibility_factorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (y : move_type r) (L U : WittVector p (computable_with_exp_bound K (ring_dim r m)))
    (E' : valuation_ring_structure p (Fin 2) (computable_with_exp_bound K (ring_dim r m))) (N : ℕ), P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (ring_dim r m)) ∉ (U.coeff j).vars) →
    ∃ R, restricted_evaluation_sum p K m P ![L, WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U] E' = variable_to_witt p K r m y ^ N * R

def frobenius_coefficient_identities : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    d_minus p (ring_dim r m) K (map (scale_lattice_mod_M p K m) (ρ j)) ∈ submodule_from_polys p K r m k ρ

end bounded_height_framework_2.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
