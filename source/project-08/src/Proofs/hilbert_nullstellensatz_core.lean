import Proofs.assignment_weight_existence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def mem_support_pair (y : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ) (w : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))))
    (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N, (⟨Q, h⟩ : filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ∈ submodule_from_lattice p _ N y w

variable (n) in
def embed_index_vector (i : Fin s) (v : tree_node_tree_pullback_submodule (fun _ : ι => n)) : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def rename_alg_hom_hilbert_nullstellensatz_core_3 (i : Fin s) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
  rename (embed_index_vector (κ := κ) (φ := φ) n i)
def poly_eval_map : tree_truncation_data p (diagram_energy_bounds ι κ φ s) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) := teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
def poly_difference_map (i : Fin s) : tree_truncation_data p ι (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) :=
  fun l => poly_eval_map (κ := κ) (φ := φ) (n := n) p (.inl l) - poly_eval_map (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

def product_in_ideal_class_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    valid_assignment_conditions x g τ γ → (tower_height k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)),
    (m : ℝ) ≤ geometric_decay_term_power_sum_bounds k s (i + 1) * N → (∀ a, P a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (γ i)) →
    ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
      (∏ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weight_lt_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => (indicator_weight_hilbert_nullstellensatz_core κ x i l : ℝ)) (affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i) * N)

def monomial_case_bound : Prop := congruence_monotonicity_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : grid_index_type (fun _ : κ => n)) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) (derivative_extension_analytic : ℝ),
      3 * base_scale_factor k s * N < dual_vector_sum_formula p 1 B → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * dual_vector_sum_formula p 1 B + derivative_extension_analytic < N →
      mem_support_pair p N y' (atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n) (pair_shift (κ := κ) (φ := φ) (s := s) p n
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c))
          (monomial B 1)) * A)

def atom_power_case_bound : Prop := congruence_monotonicity_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) (derivative_extension_analytic : ℝ),
      0 ≤ gg → (gg + 3 * base_scale_factor k s) * N < E → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * (E : ℝ) + derivative_extension_analytic < N →
      mem_support_pair p N y' (atom_collection κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + base_scale_factor k s)))
        (pair_shift (κ := κ) (φ := φ) (s := s) p n (map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def linear_combination_remainder_bound : Prop := congruence_monotonicity_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ),
    tower_height k < p → (tower_height k : ℝ) ≤ N → approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) (complex_invariance derivative_extension_analytic : ℝ),
      0 < (i : ℕ) → C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → complex_invariance + derivative_extension_analytic < N →
      ∃ S : Finset (grid_index_type (fun _ : ι => n)), (∀ J ∈ S, dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N ∧
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance ∧
          ∀ i' : Fin s, i' < i → rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i')) (2 * base_scale_factor k s * N)) ∧
        mem_support_pair p N y' (atom_collection κ n i) (pair_shift (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)

def evaluation_membership_bounds_hilbert_nullstellensatz_core_3 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, pair_shift (κ := κ) (φ := φ) (s := s) p n (map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) ∧
  ∀ B : grid_index_type (fun _ : κ => n), pair_shift (κ := κ) (φ := φ) (s := s) p n
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c)) (monomial B 1)) ∈
    weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k * dual_vector_sum_formula p 1 B)

def framework_implication_chain : Prop := congruence_monotonicity_bound → parameter_growth_conditions → product_in_ideal_class_ideal_membership_bounds → evaluation_membership_bounds_hilbert_nullstellensatz_core_3 → monomial_case_bound → atom_power_case_bound → linear_combination_remainder_bound → product_ideal_membership_ideal_membership_bounds

end bounded_height_framework.hilbert_nullstellensatz_core
