import Proofs.tower_pow_iteration
import Proofs.orbit_growth_bounds
import Proofs.height_chain_counting
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds
open MvPolynomial Module Matrix E291425 height_chain_conjectures height_chain_conjectures.L height_chain_conjectures.C canonical_height_and_annihilator_conjectures.exp_dominance_condition
open canonical_height_and_annihilator_conjectures (sublevel_set)
noncomputable section

def existence_of_constant_for_nonvanishing : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, c ≤ 2 ^ (N + 1) * (9 + 18 * N) + 329 * (N + 1) ^ 2 ∧
  ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : height_chain_conjectures.homogeneous_injective_system K N s) (X Y : Set (finsupp_zmod_p K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y → ¬ field_data (c * s ^ c) X
def existence_of_embedding_relation_with_bounds (N : ℕ) : Prop := ∃ L k c : ℕ, L + k + c ≤ Q.T (185 + 20 * N) N ∧
  ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, height_chain_conjectures.homogeneous_injective_system K N (e j)) (X : ℕ → Set (finsupp_zmod_p K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).rational_point_structure (X j) (X (j + 1))) → (∀ j ≤ L, main_arithmetic_geometry_results U (X j)) →
  ∃ relation_data_fast_growing_bounds_algebraic : (K →+* dual_algebraic_closure_Q) → (K →+* dual_algebraic_closure_Q) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', relation_data_fast_growing_bounds_algebraic σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      log_discriminant_height_chain_conjectures K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', relation_data_fast_growing_bounds_algebraic σ σ' → ∃ γ : Fin (N + 1) → embedding_data_multivariate_system_framework dual_algebraic_closure_Q N, psi_conditions (W ^ k) γ ∧
      exists_nonvanishing_homogeneous (W ^ k) (X 0) fun x => ∃ a : dual_algebraic_closure_Q, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def nonvanishing_under_small_product : Prop := ∀ N, ∃ c ≤ Q.T 20 N, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.homogeneous_injective_system K N δ) (σ : K →+* dual_algebraic_closure_Q)
  (g : monomial_map_structure N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → paired_orthogonality g → c * finrank ℚ K * ε ≤ 1 →
    ¬ field_data (c * finrank ℚ K ^ c) (sublevel_set f ε)
def existence_of_linear_transform_with_height_bound (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∀ s : ℕ, 2 ≤ s → 100 * (N + 1) * 2 ^ N ≤ s * η → ∃ b ≤ iterated_power_tower_bounded_height_finiteness (T 40 (N + s)) 1,
  ∀ (K : Type) [Field K] [NumberField K] (Φ : height_chain_conjectures.homogeneous_injective_system K N s)
  (X Y : Set (finsupp_zmod_p K N)) (U : ℝ), b * (finrank ℚ K : ℝ) * (1 + log_discriminant_height_chain_conjectures K) ≤ U → Φ.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y →
    ∃ u : GL (Fin (N + 1)) K, exists_nonvanishing_homogeneous b X fun x => ht (u.1.mulVec x) ≤ η * U
def nonvanishing_with_degree_bound : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c ≤ iterated_power_tower_bounded_height_finiteness (T 80 (N + δ)) 1, ∃ κ ≤ Q.T (195 + 20 * N) N,
  ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.homogeneous_injective_system K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ field_data (c * finrank ℚ K ^ κ) (sublevel_set f ε)
def existence_of_height_sequence_with_growth : Prop := ∀ q, ∃ (lam : ℝ) (c κ : ℕ), c ≤ T 800 q ∧ κ ≤ Q.T 228 q ∧ κ ≤ c ∧ 2 ≤ lam ^ κ ∧ 1 < lam ∧
  ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : chain_of_boxes K q (c * finrank ℚ K ^ κ) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, main_arithmetic_geometry_results H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ κ * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def existence_of_height_bound_for_projective_sets : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, q + c ≤ Q.T 4 δ ∧ ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ field_data D {x : finsupp_zmod_p K 2 | x ≠ 0 ∧ f.exterior_clifford_module_structure x} → (∀ P ∈ S, f.equivariant_projection P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : chain_of_boxes K q n T, ∀ ν ≤ T, main_arithmetic_geometry_results H₀ (C.Y ν)
def existence_of_orbit_structure_under_nonvanishing : Prop := ∀ δ (δ0 : 0 < δ), ∃ c ≤ Q.T 2 δ, ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ) (D : ℕ) (x : finsupp_zmod_p K 2),
  x ≠ 0 → ¬ f.exterior_clifford_module_structure x → ¬ field_data D {y | ∃ j ≤ c * D ^ c, y = f.H_det_one^[j] x} → Nonempty (orbit_structure f δ0 D (c * D ^ c) x)
def lower_bound_on_degree_times_epsilon : Prop := ∀ δ, 2 ≤ δ → ∃ c ≤ T 850 δ, ∃ κ ≤ Q.T 230 δ,
  ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (iterate_99 : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, height_chain_conjectures.homogeneous_injective_system K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, iterate_99^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (iterate_99 s) = δ * m s) →
  (∀ s, field_data (c * finrank ℚ K ^ κ) (subexponential_growth_set (construct_submodule_family iterate_99 ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def lower_bound_on_degree_times_epsilon_with_orbit : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c ≤ T 880 δ, ∃ κ ≤ Q.T 231 δ,
  ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ) (D a : ℕ)
  (x : finsupp_zmod_p K 2) (ε : ℝ) (Z : orbit_structure f δ0 D a x), ¬ f.exterior_clifford_module_structure x → x ∈ sublevel_set f.additive_spec_hom_left_component ε → (∀ s, ¬ no_valuation_minus_one (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ κ) * ε
def lower_bound_on_degree_times_epsilon_for_abelian_variety : Prop := ∃ c ≤ iterated_power_tower_bounded_height_finiteness (T 81 5) 1, ∃ κ ≤ Q.T 216 1,
  ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ) (P : valuation_ring_structure (alg_closure K) 2)
  (O : surjective_valuation_structure (alg_closure K) P.Φ) (z : P.Φ) (x : finsupp_zmod_p K 2) (ε : ℝ), Over (d_minus f δ0) P P → is_eigenform_under_fixing_subgroup P → no_valuation_minus_one P → stabilizer_of_fixed_point P O → FiniteDimAlgebraicClosure P O z →
    O.special_inverse_set P.y (up x) → ¬ f.exterior_clifford_module_structure x → x ∈ sublevel_set f.additive_spec_hom_left_component ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ κ) * ε
def dichotomy_height_bound_or_special_structure : Prop := ∀ δ b, 2 ≤ δ → ∃ c ≤ T 58 (δ + b), ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ) (σ : K →+* dual_algebraic_closure_Q)
  (D n J : ℕ) (S : Finset (Projectivization K (Fin 3 → K))), ¬ field_data D {x : finsupp_zmod_p K 2 | x ≠ 0 ∧ f.exterior_clifford_module_structure x} → (∀ P ∈ S, f.exterior_clifford_module_structure P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ 65536 < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : chain_of_boxes K (δ ^ 2) n T, ∀ ν ≤ T, main_arithmetic_geometry_results H₀ (C.Y ν)) ∨ Nonempty (tower_data_height_chain_conjectures f σ b D n J)
def bounded_height_existence_hilbert_function_degree_bounds : Prop := ∃ c ≤ T 60 0, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* dual_algebraic_closure_Q) (m : ℕ) (C : sieve_parameter_conditions σ m) (X : Set (finsupp_zmod_p K 1))
  (g : GL (Fin 3) dual_algebraic_closure_Q) (U : ℝ), 1 ≤ U → field_data (c * m ^ c) X → (∀ t ∈ X, reduction_valuation_roth.weighted_sum_sieve_parameters_and_approximation (g.1 *ᵥ C.scaled_y0 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U

def implication_chain_to_main_result_hilbert_function_degree_bounds : Prop := existence_of_constant_for_nonvanishing → (∀ N, existence_of_embedding_relation_with_bounds N) → nonvanishing_under_small_product → (∀ N, 1 ≤ N → existence_of_linear_transform_with_height_bound N) → nonvanishing_with_degree_bound
def main_result_decomposition : Prop := nonvanishing_with_degree_bound → bounded_torsion_cardinality ∧ periodic_point_annihilator_conjecture
def base_case_implication_hilbert_function_degree_bounds : Prop := existence_of_constant_for_nonvanishing → existence_of_embedding_relation_with_bounds 1 → existence_of_height_sequence_with_growth
def inductive_step_implication : Prop := nonvanishing_with_degree_bound → existence_of_height_sequence_with_growth → lower_bound_nonvanishing
def third_derivation : Prop := nonvanishing_with_degree_bound → existence_of_height_bound_for_projective_sets → existence_of_height_sequence_with_growth → cardinality_bound_small_values
def fourth_derivation : Prop := nonvanishing_with_degree_bound → dichotomy_height_bound_or_special_structure → existence_of_height_sequence_with_growth → separating_polynomial_property_bounded_degree_variety_conjectures

end
end hilbert_function_degree_bounds
