import Proofs.vertex_weight_encoding
import Proofs.sum_type_poly_eval

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open bounded_height_framework bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
open bounded_height_framework.E

variable [size_parameter_class]

def frobenius_twist_weight_rename : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], size_parameter_class.clamped_quantized_step d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : computable_with_exp_bound K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ size_parameter_class.clamped_quantized_step d n M) →
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval z (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) θ'

def main_step_monomial_case : Prop := tower_double_exp_bound.monotonicity_of_height_under_congruence → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) → tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ), (∀ c, (ρ
        c).totalDegree ≤ k) →
    tower_double_exp_bound.pointwise_congruence_mod_p_n p n y' (tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : grid_index_type
        (fun _ : κ => n)) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (tower_double_exp_bound.color_assignment ι κ φ n s)) (derivative_extension_analytic : ℝ),
      3 * tower_double_exp_bound.base_weight k s * N < field_extension_degree p 1 B → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * field_extension_degree p 1 B + derivative_extension_analytic < N →
      tower_double_exp_bound.existence_of_lattice_element p N y' (base_precondition_recursive_bound_estimates κ n i ⊓ tower_double_exp_bound.base_hyperedge κ n) (tower_double_exp_bound.algebra_equiv_rename_constant_color
          (κ := κ) (φ := φ) (s := s) p n
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (fun c => aeval (teichm_ller_lift p (fun _ : ι => n)
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c))
          (monomial B 1)) * A)

def main_step_atom_case : Prop := tower_double_exp_bound.monotonicity_of_height_under_congruence → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) → tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ), (∀ j, j <
        s → ∀ f, (u j f).totalDegree ≤ k) →
    tower_double_exp_bound.pointwise_congruence_mod_p_n p n y' (tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (tower_double_exp_bound.color_assignment ι κ φ n s))
        (derivative_extension_analytic : ℝ),
      0 ≤ gg → (gg + 3 * tower_double_exp_bound.base_weight k s) * N < E → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * (E : ℝ) + derivative_extension_analytic <
          N →
      tower_double_exp_bound.existence_of_lattice_element p N y' (base_precondition_recursive_bound_estimates κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg
          + tower_double_exp_bound.base_weight k s)))
        (tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n (map_stab p _ _ (MvPolynomial.map
            (Int.castRingHom _)
            (u i f))) ^ E * A)

def main_lemma_step_two : Prop := tower_double_exp_bound.monotonicity_of_height_under_congruence → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ]
    [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) → tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ),
    tower_double_exp_bound.pointwise_congruence_mod_p_n p n y' (tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (tower_double_exp_bound.color_assignment ι κ φ n s)) (complex_invariance derivative_extension_analytic : ℝ),
      0 < (i : ℕ) → C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → complex_invariance + derivative_extension_analytic < N →
      ∃ S : Finset (grid_index_type (fun _ : ι => n)), (∀ J ∈ S, field_extension_degree p 1 J ≤ 2 * tower_double_exp_bound.base_weight k s * N ∧
          tower_double_exp_bound.algebra_map_via_embedding (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                (fun _ : ι => n) (tower_double_exp_bound.difference_map_for_index_i (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance ∧
          ∀ i' : Fin s, i' < i → tower_double_exp_bound.algebra_map_via_embedding (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                (fun _ : ι => n) (tower_double_exp_bound.difference_map_for_index_i (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (tower_double_exp_bound.filtered_prefix_subset κ i')) (2 * tower_double_exp_bound.base_weight k s * N)) ∧
        tower_double_exp_bound.existence_of_lattice_element p N y' (base_precondition_recursive_bound_estimates κ n i) (tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s)
            p n C * A -
          ∑ J ∈ S, tower_double_exp_bound.algebra_map_via_embedding (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                (fun _ : ι => n) (tower_double_exp_bound.difference_map_for_index_i (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def solution_compatibility_conditions (x : encoding_tuple_type ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + tower_double_exp_bound.inv_twelve_k_sq k / k ≤ normalized_vertex_weight x l ∧ (normalized_vertex_weight x l : ℝ) ≤ τ l +
      tower_double_exp_bound.inv_twelve_k_sq k / k + 3 / size_parameter_class.sz k) ∧
  (∀ i : Fin s, γ i + 2 * tower_double_exp_bound.inv_twelve_k_sq k ≤ normalized_layer_value x i)

open Classical in
def solution_weight_conditions (x : encoding_tuple_type ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, tower_double_exp_bound.affine_coefficient_sum k s (i + 1) (normalized_layer_value x i) + tower_double_exp_bound.geometric_term k s (i + 1) *
      tower_double_exp_bound.inv_twelve_k_sq k ≤
      ∑ f ∈ Finset.univ.filter
          (fun f => x.2.2.2 i f = true), dq i f * tower_double_exp_bound.natural_log_evaluation k s (i + 1)
          (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * tower_double_exp_bound.natural_log_evaluation k s (i + 1) (x.2.2.1 i f) ≤ tower_double_exp_bound.geometric_term k s (i + 1) *
          (k : ℝ) ^ 2 / 3)
end

def main_existence_statement_combinatorial_weight_encoding : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      sufficient_conditions ι κ φ n s k →
  k < size_parameter_class.sz k ∧ ∀ x : encoding_tuple_type ι φ s k, (main_construction_combinatorial_weight_encoding ι κ φ n s k x).problem_valid

def solution_construction : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p_adic_solution_uniqueness_implies_norm_bound : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧
      τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ p_adic_solution_uniqueness_implies_norm_bound j f ∧ p_adic_solution_uniqueness_implies_norm_bound j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * p_adic_solution_uniqueness_implies_norm_bound j f) →
    ∃ x : encoding_tuple_type ι φ s k, solution_compatibility_conditions x g τ γ ∧ solution_weight_conditions x (fun i f => p_adic_solution_uniqueness_implies_norm_bound i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (size_parameter_class.sz k : ℝ) ≤ p_adic_solution_uniqueness_implies_norm_bound i f)

def main_p_adic_approximation : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      sufficient_conditions ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : encoding_tuple_type ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) → tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ),
    solution_compatibility_conditions x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    size_parameter_class.sz k < p → (size_parameter_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p → tower_double_exp_bound.pointwise_congruence_mod_p_n p n y'
        (tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (tower_double_exp_bound.floor_scaled_geometric_coefficient k s (i + 1) N) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (fun _ : ι => n)),
      (∀ a, P a ∈ tower_double_exp_bound.submodule_intersection_construction_recursive_bound_estimates p n k
          (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c)) τ γ
          (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (tower_double_exp_bound.color_assignment ι κ φ n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions
          (tower_double_exp_bound.filtered_prefix_subset κ i)) (tower_double_exp_bound.scaled_weight_recursive_bound_estimates k s
          (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (tower_double_exp_bound.partial_sum_bound_recursive_bound_estimates_2 k s (i + 1) * N) →
        ∃ h : (∏ a, tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ filtration_submodule_graded_ideal_witt_constructions p
            (tower_double_exp_bound.color_assignment ι κ φ n s)
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N,
          (⟨_, h⟩ : filtration_submodule_graded_ideal_witt_constructions p (tower_double_exp_bound.color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ∈ submodule_from_lattice p
              (tower_double_exp_bound.color_assignment ι κ φ n s) N y'
              (layer_precondition κ n x i)

def auxiliary_ideal_membership : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : encoding_tuple_type ι φ s k) (p : ℕ) [Fact p.Prime]
      (N : ℝ),
    solution_compatibility_conditions x g τ γ → (size_parameter_class.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (fun _ : ι => n)),
    (m : ℝ) ≤ tower_double_exp_bound.geometric_term k s (i + 1) * N → (∀ a, P a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (γ i)) →
    ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (tower_double_exp_bound.color_assignment ι κ φ n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions
        (tower_double_exp_bound.filtered_prefix_subset κ i)) (tower_double_exp_bound.scaled_weight_recursive_bound_estimates k s
        (i + 1) * N) →
      (∏ a, tower_double_exp_bound.algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weight_lt_submodule_graded_ideal_witt_constructions_2 p (tower_double_exp_bound.color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                                                              (fun l => (indicator_weight_combinatorial_weight_encoding κ x i l : ℝ)) (tower_double_exp_bound.affine_coefficient_sum k s
                                                              (i + 1) (normalized_layer_value x i) * N)

def main_theorem_hypotheses_combinatorial_weight_encoding : Prop := tower_double_exp_bound.monotonicity_of_height_under_congruence → auxiliary_ideal_membership →
    tower_double_exp_bound.multivariate_hilbert_nullstellensatz_bound → main_step_monomial_case →
    main_step_atom_case → main_lemma_step_two → main_p_adic_approximation

def tau_bound_from_solution_combinatorial_weight_encoding_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : encoding_tuple_type ι φ s k), 1 ≤ k →
  ∀ l, (main_construction_combinatorial_weight_encoding ι κ φ n s k x).τ l ≤ 1

def auxiliary_nondivisibility_result : Prop := tower_double_exp_bound.logarithmic_height_bound_recursive_bound_estimates → ∀ (ι κ φ : Type) [Fintype ι] [Fintype
    κ] [Fintype φ]
    (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      sufficient_conditions ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : encoding_tuple_type ι φ s k),
    (((Q + 1) * size_parameter_class.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ negation_vector (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * size_parameter_class.sz k : ℕ) : ℝ) * (negation_vector
        (y l) - e l * Real.log q) ≤ J) →
    (∀ i, height_bound_algebraic_independence k ((Q + 1) * size_parameter_class.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
        solution_compatibility_conditions x g τ γ →
    admissible_data_approximation_framework_3 (main_construction_combinatorial_weight_encoding ι κ φ n s k x) Q J q (adic_divisibility_auxiliary.evaluate_sum_on_type (s := s) (k := k) n y w
        ρ pl) (adic_divisibility_auxiliary.degree_map_on_type (s := s) (k :=
        k) n e pl)

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
