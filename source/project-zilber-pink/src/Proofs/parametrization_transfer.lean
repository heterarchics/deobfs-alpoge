import Proofs.transcendence_size_config
import Proofs.p_adic_approximation_4

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
open bounded_height_framework.E bounded_height_framework.E.diophantine_approximation_main_3

variable [size_bound_class]

def main_rank_bound : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], size_bound_class.scaled_product_sum d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ size_bound_class.scaled_product_sum d n M) →
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) (coefficients_small_mod_p T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval z (Ξ l)) (coefficients_small_mod_p T) θ'

def monomial_case_bound : Prop := congruence_monotonicity_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : spanning_communicator_condition (fun _ : κ => n)) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) (derivative_extension_analytic : ℝ),
      3 * base_scale_factor k s * N < degree_2 p 1 B → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * degree_2 p 1 B + derivative_extension_analytic < N →
      mem_support_pair p N y' (atom_collection κ n i ⊓ scaled_zeta_value κ n) (pair_shift (κ := κ) (φ := φ) (s := s) p n
        (ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p)) (ρ c))
          (monomial B 1)) * A)

def atom_power_case_bound : Prop := congruence_monotonicity_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) (derivative_extension_analytic : ℝ),
      0 ≤ gg → (gg + 3 * base_scale_factor k s) * N < E → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * (E : ℝ) + derivative_extension_analytic < N →
      mem_support_pair p N y' (atom_collection κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + base_scale_factor k s)))
        (pair_shift (κ := κ) (φ := φ) (s := s) p n (conjugate_tau p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def linear_combination_remainder_bound : Prop := congruence_monotonicity_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ),
    approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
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


section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def valid_assignment_conditions (x : index_data_structure ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + inverse_twelve_k_sq k / k ≤ normalized_index_value x l ∧ (normalized_index_value x l : ℝ) ≤ τ l + inverse_twelve_k_sq k / k + 3 / size_bound_class.sz k) ∧
  (∀ i : Fin s, γ i + 2 * inverse_twelve_k_sq k ≤ normalized_coordinate_transcendence_size_parameter x i)

open Classical in
def transcendence_structure_bounded_growth_height_transcendence (x : index_data_structure ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i) + C_map_subtype_commutes k s (i + 1) * inverse_twelve_k_sq k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f) ≤ C_map_subtype_commutes k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def sz_bound_and_solution_property_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ φ n s k →
  k < size_bound_class.sz k ∧ ∀ x : index_data_structure ι φ s k, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).problem_valid

def assignment_existence : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p_adic_solution_uniqueness_implies_norm_bound : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ p_adic_solution_uniqueness_implies_norm_bound j f ∧ p_adic_solution_uniqueness_implies_norm_bound j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * p_adic_solution_uniqueness_implies_norm_bound j f) →
    ∃ x : index_data_structure ι φ s k, valid_assignment_conditions x g τ γ ∧ transcendence_structure_bounded_growth_height_transcendence x (fun i f => p_adic_solution_uniqueness_implies_norm_bound i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (size_bound_class.sz k : ℝ) ≤ p_adic_solution_uniqueness_implies_norm_bound i f)

def product_ideal_membership_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ),
    valid_assignment_conditions x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    size_bound_class.sz k < p → (size_bound_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p → approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (floor_scaled_decay k s (i + 1) N) → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodule_intersection_condition p n k (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p)) (ρ c)) τ γ
          (fun j f => conjugate_tau p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (accumulated_bound k s (i + 1) * N) →
        ∃ h : (∏ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) N,
          (⟨_, h⟩ : forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) N) ∈ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (rule_kernel_hilbert_nullstellensatz_core κ n x i)

def weight_bound_via_dp : Prop := zero_sum_existence → congruence_monotonicity_bound → main_rank_bound → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : index_data_structure ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ) (dp : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    size_bound_class.sz k < p → (size_bound_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p → approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → transcendence_structure_bounded_growth_height_transcendence x dq →
    (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).rule_inequality p N y' dp →
    ∀ i : Fin s, height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (is_killing_subalgebra κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) ≤ growth_factor_expr k s i / size_bound_class.sz k

def combined_framework_conclusion_ideal_membership_bounds : Prop := zero_sum_existence → dimension_ratio_bound → congruence_monotonicity_bound → main_rank_bound → product_ideal_membership_ideal_membership_bounds → weight_bound_via_dp → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ) (dp : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    size_bound_class.sz k < p → (size_bound_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p → approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → transcendence_structure_bounded_growth_height_transcendence x dq →
    (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).rule_inequality p N y' dp →
    valid_assignment_conditions x g τ γ → modular_vanishing_criterion n s k p z ρ u g τ γ

def product_in_ideal_class_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    valid_assignment_conditions x g τ γ → (size_bound_class.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)),
    (m : ℝ) ≤ C_map_subtype_commutes k s (i + 1) * N → (∀ a, P a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (γ i)) →
    ∀ R : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
      (∏ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weight_lt_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (fun l => (indicator_weight_hilbert_nullstellensatz_core κ x i l : ℝ)) (affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i) * N)

def framework_implication_chain : Prop := congruence_monotonicity_bound → product_in_ideal_class_ideal_membership_bounds → evaluation_membership_bounds_hilbert_nullstellensatz_core_3 → monomial_case_bound → atom_power_case_bound → linear_combination_remainder_bound → product_ideal_membership_ideal_membership_bounds

def tau_upper_bound_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : index_data_structure ι φ s k), 1 ≤ k →
  ∀ l, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).τ l ≤ 1

def main_approximation_implication_ideal_membership_bounds : Prop := polynomial_evaluation_bound_hilbert_nullstellensatz_core → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : index_data_structure ι φ s k),
    (((Q + 1) * size_bound_class.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ one_le_pow_2 (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * size_bound_class.sz k : ℕ) : ℝ) * (one_le_pow_2 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, height_bound_algebraic_independence k ((Q + 1) * size_bound_class.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → valid_assignment_conditions x g τ γ →
    admissible_data_approximation_framework_2 (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) Q J q (eval_integer_coefficient (s := s) (k := k) n y w ρ pl) (eval_exponent_function (s := s) (k := k) n e pl)

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
