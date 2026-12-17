import Proofs.assignment_weight_existence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def mem_support_pair (y : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ) (w : boolean_formula (move_type (structure_equiv_lift ι κ φ s) (lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k))))
    (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) N, (⟨Q, h⟩ : forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) N) ∈ submodule_from_lattice p _ N y w

variable (n) in
def embed_index_vector (i : Fin s) (v : tree_node_tree_pullback_submodule (fun _ : ι => n)) : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def rename_alg_hom_hilbert_nullstellensatz_core_3 (i : Fin s) : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) →ₐ[probabilistic_independence_bounds.positive_valuation_set p] main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
  rename (embed_index_vector (κ := κ) (φ := φ) n i)
def poly_eval_map : triplet_structure p (structure_equiv_lift ι κ φ s) (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) := teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p)
def poly_difference_map (i : Fin s) : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) :=
  fun l => poly_eval_map (κ := κ) (φ := φ) (n := n) p (.inl l) - poly_eval_map (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

def product_in_ideal_class_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    valid_assignment_conditions x g τ γ → (tower_height k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)),
    (m : ℝ) ≤ C_map_subtype_commutes k s (i + 1) * N → (∀ a, P a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (γ i)) →
    ∀ R : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
      (∏ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weight_lt_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (fun l => (indicator_weight_hilbert_nullstellensatz_core κ x i l : ℝ)) (affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i) * N)

def monomial_case_bound : Prop := congruence_monotonicity_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : spanning_communicator_condition (fun _ : κ => n)) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) (derivative_extension_analytic : ℝ),
      3 * base_scale_factor k s * N < degree_2 p 1 B → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * degree_2 p 1 B + derivative_extension_analytic < N →
      mem_support_pair p N y' (atom_collection κ n i ⊓ scaled_zeta_value κ n) (pair_shift (κ := κ) (φ := φ) (s := s) p n
        (ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p)) (ρ c))
          (monomial B 1)) * A)

def atom_power_case_bound : Prop := congruence_monotonicity_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) (derivative_extension_analytic : ℝ),
      0 ≤ gg → (gg + 3 * base_scale_factor k s) * N < E → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * (E : ℝ) + derivative_extension_analytic < N →
      mem_support_pair p N y' (atom_collection κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + base_scale_factor k s)))
        (pair_shift (κ := κ) (φ := φ) (s := s) p n (conjugate_tau p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def linear_combination_remainder_bound : Prop := congruence_monotonicity_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ),
    tower_height k < p → (tower_height k : ℝ) ≤ N → approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) (complex_invariance derivative_extension_analytic : ℝ),
      0 < (i : ℕ) → C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → complex_invariance + derivative_extension_analytic < N →
      ∃ S : Finset (spanning_communicator_condition (fun _ : ι => n)), (∀ J ∈ S, degree_2 p 1 J ≤ 2 * base_scale_factor k s * N ∧
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance ∧
          ∀ i' : Fin s, i' < i → rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i')) (2 * base_scale_factor k s * N)) ∧
        mem_support_pair p N y' (atom_collection κ n i) (pair_shift (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.positive_valuation_set p) J C) *
            ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) (poly_difference_map (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)

def evaluation_membership_bounds_hilbert_nullstellensatz_core_3 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, pair_shift (κ := κ) (φ := φ) (s := s) p n (conjugate_tau p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) 1 k) ∧
  ∀ B : spanning_communicator_condition (fun _ : κ => n), pair_shift (κ := κ) (φ := φ) (s := s) p n
      (ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p)) (ρ c)) (monomial B 1)) ∈
    weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) 1 (k * degree_2 p 1 B)

def framework_implication_chain : Prop := congruence_monotonicity_bound → parameter_growth_conditions → product_in_ideal_class_ideal_membership_bounds → evaluation_membership_bounds_hilbert_nullstellensatz_core_3 → monomial_case_bound → atom_power_case_bound → linear_combination_remainder_bound → product_ideal_membership_ideal_membership_bounds

end bounded_height_framework.hilbert_nullstellensatz_core
