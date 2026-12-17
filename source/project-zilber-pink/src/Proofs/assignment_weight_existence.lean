import Proofs.geometric_decay_bounds
import Proofs.submodule_distance_ratio
import Proofs.schwarz_lemma_p_adic_core
import Proofs.congruence_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def valid_assignment_conditions (x : index_data_structure ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + inverse_twelve_k_sq k / k ≤ normalized_index_value x l ∧ (normalized_index_value x l : ℝ) ≤ τ l + inverse_twelve_k_sq k / k + 3 / tower_height k) ∧
  (∀ i : Fin s, γ i + 2 * inverse_twelve_k_sq k ≤ normalized_coordinate_transcendence_size_parameter x i)

open Classical in
def transcendence_structure_bounded_growth_height_transcendence (x : index_data_structure ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, affine_bound_expr k s (i + 1) (normalized_coordinate_transcendence_size_parameter x i) + C_map_subtype_commutes k s (i + 1) * inverse_twelve_k_sq k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * nonneg_gap k s (i + 1) (x.2.2.1 i f) ≤ C_map_subtype_commutes k s (i + 1) * (k : ℝ) ^ 2 / 3)

def parameter_size_constraints_complexity_degree_bounds (x : index_data_structure ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop :=
  valid_assignment_conditions x g τ γ ∧ transcendence_structure_bounded_growth_height_transcendence x (fun i f => one_le_pow_2 (eval z (u i f)) / J)

def approx_mod_integer (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def submodule_intersection_condition (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ι => n) (j : ℕ) : Submodule (probabilistic_independence_bounds.positive_valuation_set p) (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ι => n) :=
  weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ evaluation_submodule_bounded_height_framework p _ n k r ⊔ null p _ n k r τ γ U j) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k
end

def parameter_growth_conditions : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  growth_factor_expr k s s / tower_height k < (base_scale_factor k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < base_scale_factor k s ∧ 2 ≤ base_scale_factor k s * tower_height k ∧
  accumulated_bound k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → block_count_with_ceil d n k s < tower_height k ∧
    (k + 1 : ℝ) * Real.log ((block_count_with_ceil d n k s + 2) * (k + 1)) + 2 ≤ inverse_twelve_k_sq k / k * tower_height k ∧
    (k + 2) ^ (2 * k + 2) * ((block_count_with_ceil d n k s + 2) ^ k + 8) ≤ tower_height k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ tower_height k ∧
  (k : ℝ) * Real.log (tower_height k) + k * Real.log (k + 1) + 2 ≤ tower_height k / (12 * (k : ℝ) ^ 3)

def sz_bound_and_solution_property_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < tower_height k ∧ ∀ x : index_data_structure ι φ s k, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).problem_valid

def assignment_existence : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p_adic_solution_uniqueness_implies_norm_bound : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ p_adic_solution_uniqueness_implies_norm_bound j f ∧ p_adic_solution_uniqueness_implies_norm_bound j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * p_adic_solution_uniqueness_implies_norm_bound j f) →
    ∃ x : index_data_structure ι φ s k, valid_assignment_conditions x g τ γ ∧ transcendence_structure_bounded_growth_height_transcendence x (fun i f => p_adic_solution_uniqueness_implies_norm_bound i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (tower_height k : ℝ) ≤ p_adic_solution_uniqueness_implies_norm_bound i f)

def polynomial_evaluation_bound_hilbert_nullstellensatz_core : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → height_bound_algebraic_independence k Q J F →
  one_le_pow_2 (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def implication_to_val_property : Prop := polynomial_evaluation_bound_hilbert_nullstellensatz_core → parameter_growth_conditions → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι φ s k), (((Q + 1) * tower_height k : ℕ) : ℝ) ≤ J →
    diophantine_approximation_conditions s k ((Q + 1) * tower_height k) J z ρ u g τ γ → valid_assignment_conditions x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (tower_height k : ℝ) ≤ one_le_pow_2 (eval z (u i f)) / J) →
    (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).Val Q J (x_var_high (s := s) (k := k) n z ρ u)

def existence_of_val_satisfying_assignment : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * tower_height k : ℕ) : ℝ) ≤ J → diophantine_approximation_conditions s k ((Q + 1) * tower_height k) J z ρ u g τ γ →
    ∃ x : index_data_structure ι φ s k, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).Val Q J (x_var_high (s := s) (k := k) n z ρ u) ∧ parameter_size_constraints_complexity_degree_bounds x J z u g τ γ

def product_ideal_membership_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ),
    valid_assignment_conditions x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → N ^ 3 ≤ p → approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (floor_scaled_decay k s (i + 1) N) → main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodule_intersection_condition p n k (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p)) (ρ c)) τ γ
          (fun j f => conjugate_tau p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (accumulated_bound k s (i + 1) * N) →
        ∃ h : (∏ a, pair_shift (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) N,
          (⟨_, h⟩ : forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) N) ∈ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (rule_kernel_hilbert_nullstellensatz_core κ n x i)

def weight_bound_via_dp : Prop := zero_sum_existence → congruence_monotonicity_bound → main_rank_bound → parameter_growth_conditions → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : index_data_structure ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ) (dp : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → N ^ 3 ≤ p → approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → transcendence_structure_bounded_growth_height_transcendence x dq →
    (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).rule_inequality p N y' dp →
    ∀ i : Fin s, height_data_distance p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (is_killing_subalgebra κ n i) (rule_kernel_hilbert_nullstellensatz_core κ n x i) ≤ growth_factor_expr k s i / tower_height k

def combined_framework_conclusion_ideal_membership_bounds : Prop := zero_sum_existence → dimension_ratio_bound → congruence_monotonicity_bound → main_rank_bound → product_ideal_membership_ideal_membership_bounds → weight_bound_via_dp → parameter_growth_conditions → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : index_data_structure ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℤ) (dp : lifting_condition_teichmuller_lift_congruence ι s (majorant_bound_xkt ι n s k) → structure_equiv_lift ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    tower_height k < p → (tower_height k : ℝ) ≤ N → N ^ 3 ≤ p → approx_mod_integer p n y' (x_var_high (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → transcendence_structure_bounded_growth_height_transcendence x dq →
    (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).rule_inequality p N y' dp →
    valid_assignment_conditions x g τ γ → modular_vanishing_criterion n s k p z ρ u g τ γ

end bounded_height_framework.hilbert_nullstellensatz_core
