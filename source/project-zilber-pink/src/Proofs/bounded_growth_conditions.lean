import Proofs.diophantine_approximation_bounds_4
import Proofs.approximability_algebraic_ops
set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.Le
theorem apply_group_element_at_index {j R : ℕ} {α β : Type} [Fintype α] [Fintype β] (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (Module.finrank ℚ (Matrix α β ℚ)) :=
  (h.mul h').Le_antitone (by rw [Module.finrank_matrix, Module.finrank_self, mul_one])
end approximation_growth_bounds.Le
namespace theta_series_lie_algebra
open approximation_growth_bounds
def prime_property_type (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j R c ∧ shifted_polynomial_growth c f
namespace prime_property_type
variable {j k R a : ℕ} {f h : ℕ → ℕ}
theorem const (x : Le j R a) : prime_property_type j R fun _ => a := ⟨a, x, shifted_polynomial_growth.const a⟩
theorem identity_is_polynomial_growth : prime_property_type j R fun x => x := ⟨1, Le.rational_num_bound, shifted_polynomial_growth.identity_is_polynomial_growth⟩
theorem mul (x : prime_property_type j R f) (y : prime_property_type j R h) : prime_property_type (j + 1) R fun N => f N * h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, a.add c, b.mul d⟩
theorem add (x : prime_property_type j R f) (y : prime_property_type j R h) : prime_property_type (j + 2) R fun N => f N + h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, (a.add c).add Le.rational_num_bound, b.add d⟩
theorem pow (x : prime_property_type j R f) (y : Le j R a) : prime_property_type (j + 1) R fun N => f N ^ a :=
  let ⟨_, b, c⟩ := x; ⟨_, b.mul y, c.pow a⟩
theorem bound_witness (hR : growth_param_conditions R) (x : prime_property_type 99 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ N, f N ≤ (N + 2) ^ c :=
  let ⟨c, a, b⟩ := x; ⟨c, approximate_function hR a, b⟩
theorem exp_action_on_X (hR : growth_param_conditions R) (x : prime_property_type 98 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, a, h⟩ := x
  refine ⟨2 * c, approximate_function hR (Le.mul Le.rational_num_bound a), fun X schwarz_form_and_metric_smoothness => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one schwarz_form_and_metric_smoothness]) c
end prime_property_type
end theta_series_lie_algebra
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex NumberField
open bilinear_form_shift_operator (exp_decay_factor alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure smooth_decay_condition four_theta_identity_degree_g unit_factor_two extremal_vector_structure Dual)
def submodule_growth_bound_height_bounds_and_theta_series_approximation : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → ∃ c : ℝ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g,
  section_retraction_structure E J θ → four_theta_identity_degree_g g E θ → g ≤ Fintype.card ι → polynomial_data_structure (definable_x E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ polynomial_data_structure (definable_x E θ M P)) ∧ (∀ a, evaluate_over_D a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → polynomial_data_structure (definable_x E θ N P) ∧
      minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N P) ≤ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M P) + c * (minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M (P + Q)) + minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M (P - Q)) - 2 * minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M P) - 2 * minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M Q)| ≤
        c * (minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M 0) + 1)
def norm_torsion_bound : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def torsion_of_small_log_height : Prop := ∃ c : ℕ, c ≤ 5 ∧ ∀ (k : vector_field_and_frame_conditions) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (exp_decay_factor alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure hermitian_complex_structure Std four_theta_identity_degree_g unit_factor_two IsRat map_int_to_rat map_to_real_x commutant_of_J choice_admissibility)
def approximation_to_algebraic_relation_lie_algebra_height_and_submodule_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : vector_field_and_frame_conditions) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), section_retraction_structure E J θ → 0 < N' → 1 ≤ η → 60 * R * norm_sq_of_bounded_degree E J w ≤ 1 →
  (∀ σ, symplectic_structure k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), equivariance_condition_height_bounds_and_theta_series_approximation E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → polynomial_data_structure (definable_x E θ N ((t : ℝ) • w)) ∧ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖structure_morphism_data E (apply_group_element_at_index N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * structure_morphism_data E (apply_group_element_at_index N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + evaluate_over_D (N' • a)) = 0
def standard_submodule_bound_lie_algebra_height_and_submodule_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g
  (k : vector_field_and_frame_conditions) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), section_retraction_structure E J θ → four_theta_identity_degree_g g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → polynomial_data_structure (definable_x E θ M 0) → minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M 0) ≤ X →
  (∀ j, polynomial_data_structure (definable_x E θ M (vᵀ j)) ∧ minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖definable_x E θ M P a‖) → galois_solvability_via_matrix E θ k v → projection_pair_data v ((X + 2) ^ c)
def algebraic_independent_replicate_bound : Prop := ∀ r : ℕ, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ (k : vector_field_and_frame_conditions) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, matrix_quadratic_form_bounds.ex (z j) ∈ k ∧ minimal_height_height_bounds_and_theta_series_approximation ![1, matrix_quadratic_form_bounds.ex (z j)] ≤ X) → projection_pair_data (replicateRow Unit z) ((X + 2) ^ c)
def rational_submodule_span_bound_lie_algebra_height_and_submodule_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ m c : ℕ, m ≤ approximation_growth_bounds.E 2 R₀ ∧
  c ≤ approximation_growth_bounds.E 2 R₀ ∧ ∀ (E : Matrix ι ι ℤ) J (X : ℝ), hermitian_complex_structure E J → Std E →
  0 ≤ X → choice_admissibility (commutant_of_J J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, matroid_isomorphism E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ map_int_to_rat (extract_off_diagonal_block_lie_algebra_height_and_submodule (A l)) ∈ commutant_of_J J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      commutant_of_J J ⊆ Submodule.span ℚ (Set.range fun l => map_int_to_rat (extract_off_diagonal_block_lie_algebra_height_and_submodule (A l)))
def prop_linear_map_continuity : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : vector_field_and_frame_conditions) [NumberField k]
  (w : ι → ℝ) (N : ℕ), section_retraction_structure E J θ → 0 < N → (∀ σ, symplectic_structure k σ → ∃ u b, equivariance_condition_height_bounds_and_theta_series_approximation E θ N σ u w b) → ∃ k' : vector_field_and_frame_conditions,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ triangular_group_structure k' (definable_x E θ N w)
def rational_orthogonal_complement_bound_lie_algebra_height_and_submodule : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → Fintype.card m ≤ R₀ → Fintype.card n ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    bounded_rational_submodule U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ extend_scalars_submodule_theta_series_lie_algebra K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence definable_x lie_subalgebra_construction automorphic_data_structure_automorphic_equivariance_bounds bounded_degree_universal_property equal_rank_and_conjugation quotient_ker_one_minus_sigma_mod_range lie_algebra_padic_definitions height_bound_implications definable_lattice_transfer)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (monotone_predicate_le bounded_growth_embeddings reduction_data_lie_adjugation_intertwining)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def norm_lower_upper_bound_lie_algebra_height_and_submodule (g M b : ℕ) : Prop := ∀ τ : triplet_structure g, hermite_reduction_conditions (1 / N.truncated_composition_in_kernel g) τ → ∀ y,
  Real.exp (-(b * (1 + sum_of_diagonal_imaginary_parts τ))) ≤ ‖box_sum_over_finite_set M τ y‖ ∧ ‖box_sum_over_finite_set M τ y‖ ≤ b
def combined_bound_conditions (g M b : ℕ) : Prop := approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M b ∧ norm_lower_upper_bound_lie_algebra_height_and_submodule g M b ∧ derivation_eval_structure.hypothesis_structure_nonzero_weights g M ∧ derivation_eval_structure.hypothesis_structure_nonzero_weights g (M ^ 2)
def periodic_matrix_and_lattice_bound : Prop := ∀ g M R₀, approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R₀ → ∃ e : ℕ, e ≤ approximation_growth_bounds.E 15 R₀ ∧
  ∀ (τ : triplet_structure g) k η, hermite_reduction_conditions (1 / N.truncated_composition_in_kernel g) τ → monotone_predicate_le M k τ → bounded_growth_embeddings M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |cast_to_complex τ i j| ≤ P) ∧ sum_of_diagonal_imaginary_parts τ ≤ P ∧ bilinear_form_shift_operator.choice_admissibility (bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ)) P ∧ ∃ 𝔩, reduction_data_lie_adjugation_intertwining 𝔩 τ ∧ bilinear_form_shift_operator.choice_admissibility (gaussian_sum_period_domain.approx_star 𝔩) P
def group_representation_denominator_bound : Prop := ∀ g M, derivation_eval_structure.hypothesis_structure_nonzero_weights g M → derivation_eval_structure.hypothesis_structure_nonzero_weights g (M ^ 2) → ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → M ≤ R₀ → ∃ C : ℕ, C ≤ approximation_growth_bounds.E 3 R₀ ∧
  ∀ (τ : triplet_structure g) k, monotone_predicate_le M k τ → ∃ k₁ : vector_field_and_frame_conditions, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : theta_series_lie_algebra.is_product_function g r ℝ) k', k₁ ≤ k' →
    (∀ j, triangular_group_structure k' (definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M (vᵀ j))) → galois_solvability_via_matrix (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) k' v
def group_action_T_set_property : Prop := ∀ g r m, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧
  ∀ τ ∈ symm_implies g, ∀ (v : theta_series_lie_algebra.is_product_function g r ℝ) (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ omega_is_good (ψ l) ∈ bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  bilinear_form_shift_operator.commutant_of_J (-cast_to_complex τ) ⊆ Submodule.span ℚ (Set.range fun l => omega_is_good (ψ l)) →
  projection_pair_data (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (omega_is_good (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : theta_series_lie_algebra.is_product_function g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ bounded_rational_submodule U ((X + 2) ^ c) ∧
    stable_subspace_condition τ v (scale_integer_matrix q v₀) U
def submodule_character_bound : Prop := ∀ g r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧
  ∀ (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (X : ℕ), bounded_rational_submodule U X → ∃ χ : Fin (r * r) → neighborhood_structure r ℤ,
  (∀ l, is_orthogonal_family (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : triplet_structure r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    projection_pair_data (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : neighborhood_structure r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ bounded_rational_submodule L ((Y + 2) ^ c) ∧ lattice_symmetry_condition s U (scale_integer_matrix q s₀) L
def lie_subalgebra_height_bound : Prop := ∀ g r, ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧
  ∀ (𝔩 𝔢 : Submodule ℚ (matrix_over g ℚ)) (U : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : theta_series_lie_algebra.is_product_function g r ℤ) (s₀ : neighborhood_structure r ℤ) (𝔥 : Lie (g + r)), bounded_rational_submodule 𝔩 X → bounded_rational_submodule 𝔢 X → bounded_rational_submodule U X → bounded_rational_submodule L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q' s₀) * A *
    (six_zero_instance 1 (scale_integer_matrix q v₀) (scale_integer_matrix q' s₀))⁻¹ = submodule_of_sub c a v S ∧ anti_commutes_with_J a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  bounded_rational_submodule 𝔥.toSubmodule ((X + 2) ^ c)
def lie_algebra_integral_solution : Prop := ∀ g M b, combined_bound_conditions g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ e : ℕ, e ≤ approximation_growth_bounds.E 16 R₀ ∧
  ∀ (T : triplet_structure (g + r)) k (X : ℕ), bounded_element_condition (1 / N.truncated_composition_in_kernel g) T → good_field_condition M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : theta_series_lie_algebra.is_product_function g r ℤ) (U : _), reduction_data_lie_adjugation_intertwining 𝔩 (delta_i T) ∧ bilinear_form_shift_operator.choice_admissibility (gaussian_sum_period_domain.approx_star 𝔩) ((X + 2) ^ e) ∧
    bilinear_form_shift_operator.choice_admissibility (bilinear_form_shift_operator.commutant_of_J (-cast_to_complex (delta_i T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    bounded_rational_submodule U ((X + 2) ^ e) ∧ stable_subspace_condition (delta_i T) (abs_ev T) (scale_integer_matrix q v₀) U
def number_field_norm_bound_lie_algebra_height_and_submodule : Prop := ∀ g M b, combined_bound_conditions g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 17 R₀ ∧
  ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, height_bounds_and_theta_series_approximation.family_of_points M T k y →
    ∃ N : ℕ, spectral_gap_data (lie_subalgebra_construction ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + height_bounds_and_theta_series_approximation.ht y + 2) ^ c
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
