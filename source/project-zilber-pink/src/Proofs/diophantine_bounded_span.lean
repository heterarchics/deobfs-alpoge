import Proofs.carlson_transfer_bounds
import Proofs.triangular_lie_ideal
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def shift_indicator_def (lam : ℝ) (w : upper_triangle_function (g + r)) : triplet_structure (g + r) := sym w + corner_pair g (-((lam : ℂ) * I) • (1 : triplet_structure r))
structure main_hypotheses_diophantine_bounded_span {Γ : Type} [Group Γ] (c₀ : ℕ) (ρ : Γ →* multiplicative_submultiplicative (g + r)) (π : Γ →* multiplicative_submultiplicative g) (𝒯 : Set (triplet_structure (g + r))) (A : Set Γ)
    (a : bounded_by_iterated (g + r)) (lam Y : ℝ) : Prop where
  two : 2 ≤ Y
  sz : |lam| ≤ Real.exp Y
  mem : 𝒯 ⊆ extended_siegel_domain g r
  h_fixes_low_vectors : ∀ γ, fixes_low_vectors (ρ γ) ∧ (π γ).1 = submatrix_top_left_sum_type (ρ γ).1
  lift_matrix_invariance : ∀ γ, ∀ T ∈ 𝒯, multiplicative_action_instance (ρ γ).1 T ∈ 𝒯
  pure : compatible_family_truncated_gauge_approximation (fun _ => π) ((fun T _ => delta_i T) '' 𝒯)
  mon : ∀ U : Submodule ℚ (matrix_over (g + r) ℚ), (∀ x ∈ U, is_block_upper_triangular x ∧ ∀ γ, omega_is_good (ρ γ).1 * x * omega_is_good (ρ γ)⁻¹.1 ∈ U) →
    ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ x ∈ U, (to_onnf_abbrev T - to_onnf_abbrev T') * toC x - toC x * (to_onnf_abbrev T - to_onnf_abbrev T') ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U
  gen : Submonoid.closure A = ⊤
  base : a.integral_at_top ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, relation_path_of_length weight_split_data k a (a.map (extend_action (ρ γ)))
  modular_form_norm_estimates : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → shift_indicator_def lam (a.β (m / Q)) ∈ 𝒯 ∧
    ∃ N : ℕ, spectral_gap_data (lie_subalgebra_construction ⊥ (shift_indicator_def lam (a.β (m / Q)))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def main_theorem_statement_diophantine_bounded_span : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* multiplicative_submultiplicative (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : multiplicative_submultiplicative (g + r)),
  main_hypotheses_diophantine_bounded_span c₀ ρ π 𝒯 A a lam Y → fixes_low_vectors δ → shift_le_out (Real.exp Y) (upper_to_real_block (extend_action δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ spectral_gap_data (lie_subalgebra_construction ⊥ T) N ∧ bounded_rational_submodule (lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ T) P

def torus_properties : Prop := ∀ g r, ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ T) T ∧ theta_series_lie_algebra.shifted_set (lie_subalgebra_construction ⊥ T) T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra ⊥ T) T ∧
  (∀ A, is_block_upper_triangular A → A ∈ (lie_subalgebra_construction ⊥ T).normalizer → A ∈ lie_subalgebra_construction ⊥ T) ∧
  ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → matrix_quadratic_form_bounds.compatible_data (omega_is_good γ.1) (lie_subalgebra_construction ⊥ T) (lie_subalgebra_construction ⊥ (multiplicative_action_instance γ.1 T))
def general_block_matrix (B : ℝ) (T : triplet_structure (g + r)) : Prop := shift_le_out B (cast_to_complex (delta_i T)) ∧ shift_le_out B (abs_ev T) ∧ shift_le_out B (at_5 T)
def twist_bound_statement : Prop := ∀ g r, ∃ c : ℕ, ∀ (lam : ℝ), ∀ w ∈ transcendence_flatness_framework (g + r), shift_indicator_def lam w ∈ extended_siegel_domain g r ∧
  (∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → shift_indicator_def lam (extend_action γ w) = multiplicative_action_instance γ.1 (shift_indicator_def lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → shift_le_out B (upper_to_real_block w) → shift_le_out (B ^ c) (shift_indicator_def lam w) ∧ general_block_matrix (B ^ c) (shift_indicator_def lam w)
def existence_of_bounded_extension : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ T ∈ extended_siegel_domain g r, ∀ (γ : multiplicative_submultiplicative (g + r)) (B : ℝ), 2 ≤ B → general_block_matrix B T → fixes_low_vectors γ →
  bounded_element_condition c (multiplicative_action_instance γ.1 T) → shift_le_out (B ^ e) γ.1 ∧ shift_le_out (B ^ e) γ⁻¹.1
def scale_integer_matrix {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def orthogonal_idempotent_decomposition_spectral_decomposition_core (N q : ℕ) (v₀ : theta_series_lie_algebra.is_product_function g r ℤ) (s₀ : neighborhood_structure r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (L : Sub r)
    (𝔮 : Lie (g + r)) : Prop := 0 < q ∧ q ≤ N ∧ s₀.IsSymm ∧ (∀ i j, |v₀ i j| ≤ N) ∧ (∀ i j, |s₀ i j| ≤ N) ∧ principal_element_conditions 𝔥 B L ∧
  matrix_quadratic_form_bounds.compatible_data (six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q s₀)) (mk true 𝔥 B L) 𝔮 ∧ bounded_rational_submodule 𝔥.toSubmodule N ∧ bounded_rational_submodule B N ∧ bounded_rational_submodule L N
def commutation_axiom : Prop := ∀ g r, ∃ e : ℕ, (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), orthogonal_idempotent_decomposition_spectral_decomposition_core N q v₀ s₀ 𝔥 B L 𝔮 →
    bounded_rational_submodule 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : multiplicative_submultiplicative (g + r)) (𝔮 h_lie_subalgebra : Lie (g + r)), shift_le_out N γ.1 → shift_le_out N γ⁻¹.1 →
    matrix_quadratic_form_bounds.compatible_data (omega_is_good γ.1) 𝔮 h_lie_subalgebra → bounded_rational_submodule h_lie_subalgebra.toSubmodule N → bounded_rational_submodule 𝔮.toSubmodule ((N + 2) ^ e)
def probability_x {m n R : Type} [Fintype m] [Fintype n] [Ring R] (l : Matrix m n ℤ) (x : Matrix m n R) : R := ∑ i, ∑ j, l i j * x i j
def property_with_bound : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ e : ℕ, ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, bounded_rational_submodule U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, bounded_rational_submodule U N → x ∉ U → ∃ l : Matrix m n ℤ, shift_le_out ((N + 2) ^ e) l ∧ probability_x l x ≠ 0 ∧
    ∀ y ∈ U, probability_x l y = 0
def cauchy_approximation {R : Type} [CommRing R] (P : Fin r → Fin r → matrix_over g R) (x : theta_series_lie_algebra.is_product_function g r R) : theta_series_lie_algebra.is_product_function g r R :=
  ∑ j, ∑ k, P j k * x * single k j (1 : R)
def projection_bound_statement_diophantine_bounded_span : Prop := ∀ g r, ∃ e : ℕ, ∀ (𝔥 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) τ (X : ℝ), 2 ≤ X → matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ →
  shift_le_out X (cast_to_complex τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → matrix_over g ℚ, (∀ x, cauchy_approximation P x ∈ B) ∧ (∀ x ∈ B, cauchy_approximation P x = x) ∧
    ∀ j k, shift_le_out (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def unique_fixed_point_nearby : Prop := ∀ g (𝒯 : Set (triplet_structure g)) (γ : multiplicative_submultiplicative g) (x : matrix_over g ℚ), 𝒯.Nonempty → 𝒯 ⊆ symm_implies g → approx_mod_integer 4 γ.1 1 →
  (∀ τ ∈ 𝒯, multiplicative_action_instance γ⁻¹.1 τ ∈ 𝒯) → (∀ τ ∈ 𝒯, cast_to_complex τ * toR x = toR x * cast_to_complex τ) → omega_is_good γ.1 * x = x * omega_is_good γ.1

def galois_sum_bound_prop (B : ℝ) (T : triplet_structure (g + r)) : Prop := T ∈ extended_siegel_domain g r ∧ shift_le_out B T ∧ general_block_matrix B T
def holomorphic_function (F : triplet_structure (g + r) → ℂ) : Prop := ∀ T : upper_triangle_function (g + r) → triplet_structure (g + r), (∀ i j, Differentiable ℂ fun w => T w i j) →
  Differentiable ℂ fun w => F (T w)
def divisibility_at_point (𝔮 : Lie (g + r)) (B ε : ℝ) (T₁ : triplet_structure (g + r)) : Prop := galois_sum_bound_prop B T₁ ∧ ∀ (F : triplet_structure (g + r) → ℂ) (M : ℝ), holomorphic_function F →
  (∀ T, galois_sum_bound_prop B T → ‖F T‖ ≤ M) → (∀ T, theta_series_lie_algebra.good_sequence_properties 𝔮 T → F T = 0) → ‖F T₁‖ ≤ M * ε
def membership_characterization_diophantine_bounded_span : Prop := ∀ g r (b : theta_series_lie_algebra.is_product_function g r ℚ) (c : neighborhood_structure r ℚ) 𝔥 B L 𝔮, c.IsSymm → principal_element_conditions 𝔥 B L → matrix_quadratic_form_bounds.compatible_data (six_zero_instance 1 b c) (mk true 𝔥 B L) 𝔮 →
  ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔮 T ↔ matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T) ∧ abs_ev T - map_to_real_x b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B ∧
    at_5 T - real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (abs_ev T)) ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L
def zero_sum_existence : Prop := ∀ g r, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* multiplicative_submultiplicative (g + r)) (π : Γ →* multiplicative_submultiplicative g) (𝒯 : Set (Bool → triplet_structure g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, compatible_family_truncated_gauge_approximation (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  matrix_quadratic_form_bounds.number_theoretic_transfer.approx_condition_A π A B → bounded_rational_submodule 𝔥.toSubmodule N → (∀ T, theta_series_lie_algebra.good_sequence_properties 𝔮 T → matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T)) → theta_series_lie_algebra.good_sequence_properties 𝔮 T₀ → (fun _ => delta_i T₀) ∈ 𝒯 →
  galois_sum_bound_prop B T₀ → (∀ γ, delta_i (multiplicative_action_instance (ρ γ).1 T₀) = multiplicative_action_instance (π γ).1 (delta_i T₀)) → (∀ γ, sub_module_closure_inductive A c γ → divisibility_at_point 𝔮 B ε (multiplicative_action_instance (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (τ false)
def main_rank_bound : Prop := ∀ g r, ∃ c : ℕ, ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : multiplicative_submultiplicative (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  orthogonal_idempotent_decomposition_spectral_decomposition_core N q v₀ s₀ 𝔥 U L 𝔮 → theta_series_lie_algebra.good_sequence_properties 𝔮 T₀ → fixes_low_vectors γ → divisibility_at_point 𝔮 B ε (multiplicative_action_instance γ.1 T₀) → matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i (multiplicative_action_instance γ.1 T₀)) →
  (∀ x : matrix_over g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → omega_is_good (submatrix_top_left_sum_type γ.1) * x = x * omega_is_good (submatrix_top_left_sum_type γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    theta_series_lie_algebra.good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 T₀)
def exponential_covering_existence : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* multiplicative_submultiplicative (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : multiplicative_submultiplicative (g + r)),
  main_hypotheses_diophantine_bounded_span c₀ ρ π 𝒯 A a lam Y → fixes_low_vectors δ → shift_le_out (Real.exp Y) (upper_to_real_block (extend_action δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ shift_indicator_def lam (a.β t) ∈ 𝒯 ∧
      lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : multiplicative_submultiplicative (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        spectral_gap_data (lie_subalgebra_construction ⊥ (shift_indicator_def lam (a.β t))) N ∧ bounded_rational_submodule 𝔮.toSubmodule N' ∧ fixes_low_vectors γ ∧ shift_le_out N' γ.1 ∧ shift_le_out N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, orthogonal_idempotent_decomposition_spectral_decomposition_core N' q v₀ s₀ 𝔥 U L (lie_subalgebra_construction ⊥ (multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β t)))))
def h_apply_property_8 : Prop := ∀ g r c₀ (Γ : Type) [Group Γ] (ρ : Γ →* multiplicative_submultiplicative (g + r)) π 𝒯 A a (lam Y : ℝ), main_hypotheses_diophantine_bounded_span c₀ ρ π 𝒯 A a lam Y →
  ∀ T ∈ 𝒯, (∀ γ ∈ A, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ T) (multiplicative_action_instance (ρ γ).1 T)) → ∀ P ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ T) P
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
