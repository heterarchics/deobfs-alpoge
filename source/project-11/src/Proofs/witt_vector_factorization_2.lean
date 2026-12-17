import Proofs.diophantine_auxiliary_bounds
import Proofs.liouville_witt_cardinality

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

abbrev const_dep_two (n : ℕ) : Fin 2 → ℕ := fun _ => n

def witt_vector_pair_product (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) :=
  WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))) α * teichm_ller_lift p (const_dep_two n)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 0 +
    WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))) β * teichm_ller_lift p (const_dep_two n)
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1

def aeval_witt_vector_polynomial (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p
    (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) :=
  aeval (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F

def ideal_from_witt_vector_evaluation {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (computable_with_exp_bound K dep)) (t : ℝ) : Ideal (computable_with_exp_bound K dep) :=
  Ideal.span
      ((weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Unit => n) K 1 t).map
      (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (computable_with_exp_bound K dep))

def rename_witt_vector_algebra_map (p : ℕ) [Fact p.Prime] (n : ℕ) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (const_dep_two n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule (fun _ : Fin 3 => n))

def witt_vector_polynomial_from_integer_poly (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    witt_vector_family p Unit (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n) :=
  fun j => aeval (teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (phi_polynomial_shift F j)

def bounded_discriminant_conjecture : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → height_bound_framework d F → eval_two_var F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ bounded_height_framework.negation_vector D ≤ (2 * d) ^ 3 * (1 + Real.log (poly_coefficient_norm F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬
        (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ eval_two_var F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F)

def witt_vector_factorization_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ eval_two_var F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F) →
    ∃ α β : Fin d → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
        (∀ j < n, (aeval_witt_vector_polynomial p n F).coeff j = (∏ i, witt_vector_pair_product p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j →
          (α i * β j - α j * β i).coeff 0 ≠ 0

def witt_vector_existence_property (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n), Q ≠ 0 ∧ Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 e ∧
      ∀ i, Q ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n (α i) (β i)) ν

def sufficient_condition_via_growth_bound : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomial_tail_sum_diophantine_approximation_bounds_3 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
        witt_vector_existence_property n d e ν

def sufficient_condition_via_lambda_bound : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) →
        witt_vector_existence_property n d e ν

def product_ideal_membership_liouville_witt_cardinality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
        (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E →
    (∀ i, Q ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n (α i) (β i)) t) →
    map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (∏ i, witt_vector_pair_product p n (α i) (β i)) t

def derivative_ideal_shift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))
    (ν c : ℝ) (I : grid_index_type (const_dep_two n)), Q ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) ν →
        field_extension_degree p 1 I ≤ c →
    D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I Q ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_vector_pair_product p n α β) (ν - c)

def homogeneous_polynomial_extraction : Prop :=
  ∀ (n N₁ : ℕ) (p : ℕ) [Fact p.Prime], 1 ≤ n → bound_exponent_liouville_witt_cardinality (2 * (n - 1)) N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] (Q : computable_with_exp_bound K (const_dep_two n)) (γ : ℝ), Q ≠ 0 →
        Q ∈ weight_eq_submodule p (const_dep_two n) K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ bound_exponent_liouville_witt_cardinality (2 * (n - 1)) N₁ ∧ map_stab p (const_dep_two n) K h ∈ ideal_from_degree_bound p (4 * n - 1) Q

def polynomial_divisibility_property_liouville_witt_cardinality : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def approximation_property_liouville_witt_cardinality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ)
      (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ weight_eq_submodule p (const_dep_two n)
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E →
    E ≤ k → A ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (aeval_witt_vector_polynomial p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤
        (d * (1 + s) - κ) * lam →
    ∃ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ⊓
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      rename_witt_vector_algebra_map p n A - P ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) * weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E

def evaluation_nonvanishing_liouville_witt_cardinality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬
      (p : ℤ) ∣ x * y →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 3 => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (evaluation_triple F x y))
      (map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def submultiplicativity_of_binomial_tail_sum : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → binomial_tail_sum_diophantine_approximation_bounds_3 n (c * s) ≤ c
      * binomial_tail_sum_diophantine_approximation_bounds_3 n s

def parameter_constraints_liouville_witt_cardinality (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    bound_exponent_liouville_witt_cardinality (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def parameter_existence_via_growth : Prop :=
  submultiplicativity_of_binomial_tail_sum → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, height_condition_kappa n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, parameter_constraints_diophantine_approximation_bounds_3_3 n d (compute_index_n_d_t n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        parameter_constraints_liouville_witt_cardinality n d (compute_index_n_d_t n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomial_tail_sum_diophantine_approximation_bounds_3 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def parameter_existence_via_lambda : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, height_condition_kappa_alt n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), parameter_constraints_diophantine_approximation_bounds_3_3 n d (compute_index_n_d_t n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      parameter_constraints_liouville_witt_cardinality n d (compute_index_n_d_t n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def main_assembly_liouville_witt_cardinality : Prop :=
  bounded_discriminant_conjecture → witt_vector_factorization_property → product_ideal_membership_liouville_witt_cardinality → derivative_ideal_shift →
      homogeneous_polynomial_extraction → polynomial_divisibility_property_liouville_witt_cardinality → approximation_property_liouville_witt_cardinality → evaluation_nonvanishing_liouville_witt_cardinality →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → parameter_constraints_liouville_witt_cardinality n d k K h e t₀ ν →
        witt_vector_existence_property n d e ν →
      main_property_diophantine_approximation_bounds_3_2 n d k K h e t₀ κ

theorem final_theorem_growth_version (hC : submultiplicativity_of_binomial_tail_sum) (hP : parameter_existence_via_growth) (h5 :
    sufficient_condition_via_growth_bound)
    (hA : main_assembly_liouville_witt_cardinality) (h1 : bounded_discriminant_conjecture)
    (h2 : witt_vector_factorization_property) (h4 : product_ideal_membership_liouville_witt_cardinality) (reduction_coordinate_height_dichotomy : derivative_ideal_shift)
        (h7 : homogeneous_polynomial_extraction) (z_sub_x_ne_zero : polynomial_divisibility_property_liouville_witt_cardinality) (h_sub_ne_zero : approximation_property_liouville_witt_cardinality)
    (eval_sum_result : evaluation_nonvanishing_liouville_witt_cardinality) : admissible_bound_existence compute_index_n_d_t height_condition_kappa := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem final_theorem_lambda_version (hP : parameter_existence_via_lambda) (h5 :
    sufficient_condition_via_lambda_bound)
    (hA : main_assembly_liouville_witt_cardinality) (h1 : bounded_discriminant_conjecture) (h2 : witt_vector_factorization_property)
    (h4 : product_ideal_membership_liouville_witt_cardinality) (reduction_coordinate_height_dichotomy : derivative_ideal_shift) (h7 : homogeneous_polynomial_extraction)
        (z_sub_x_ne_zero : polynomial_divisibility_property_liouville_witt_cardinality) (h_sub_ne_zero : approximation_property_liouville_witt_cardinality) (eval_sum_result : evaluation_nonvanishing_liouville_witt_cardinality) :
    admissible_bound_existence compute_index_n_d_t height_condition_kappa_alt := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
