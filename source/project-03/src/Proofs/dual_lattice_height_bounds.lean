import Proofs.dual_valuation_props
import Proofs.modular_symbol_congruence
import Proofs.lattice_subgroup_factorization
import Proofs.discriminant_error_bound

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open galois_stabilizer_arithmetic kz_exponential_property ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion NumberField Module Height

def dual_lattice_condition {g : ℕ} (L : AddSubgroup (pair_of_rational_vectors (Fin g))) (φ : Fin 8 → pair_of_rational_vectors (Fin (8 * g)) →ₗ[ℚ] pair_of_rational_vectors (Fin g)) : Prop :=
  ∃ a : Matrix (Fin 4) (Fin 4) ℤ, ∀ b, b ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ ↔ ∀ i : Fin 4,
    integrality_condition_galois_lattice_torsion L (φ (i.castAdd 4) b) ∧ φ (i.natAdd 4) b - ∑ j, a i j • φ (j.castAdd 4) b ∈ L

def dual_main_existence : Prop := ∀ (K M : intermediate_field_Q_galois_stabilizer_arithmetic) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (g : ℕ) (X : Ab M e ε (Fin g))
  (π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A), abelian_module_periodicity_structure A X π →
    ∃ W φ l, good_data_structure_galois_lattice_torsion X π W φ l ∧ (∀ γ, is_fourier_type A ε γ → liftability_property_galois_lattice_torsion ε π φ γ) ∧ dual_lattice_condition π.ker φ

def dual_matrix_condition : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) c ε θ,
  eigenform_compatibility_structure (algebraMap dual_algebraic_closure_Q ℂ) Ω c ε θ → is_admissible_theta Ω

def dual_theta_function_lattice : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (K M : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : geometrically_integral_proper_over_spec K) (ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic) (g : ℕ)
  (X : Ab M (algebraMap dual_algebraic_closure_Q ℂ) ε (Fin g)) π, abelian_module_periodicity_structure (⟨A.toOver, A.grp, A.proper, A.integral⟩ : proper_integral_group_object_galois_stabilizer_arithmetic K) X π →
    ∃ m u, 0 < m ∧ dense_kernel_structure A (algebraMap K dual_algebraic_closure_Q) X.Ω m u ∧
      ∀ b : pair_of_rational_vectors (Fin g), Dual.affine_transform X.Ω (Sum.elim b.1 b.2) ∈ u.ker ↔ b ∈ π.ker

def dual_action_pairing : Prop := ∀ (g l : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
  (L : AddSubgroup (pair_of_rational_vectors (Fin g))) (φ : Fin 8 → pair_of_rational_vectors (Fin (8 * g)) →ₗ[ℚ] pair_of_rational_vectors (Fin g)) (Λ : AddSubgroup (Fin g → ℂ)),
  symmetric_positive_definite_imaginary Ω → symmetric_positive_definite_imaginary W → structure_sigma_decomposition_and_lattice W Ω φ l → (∀ x : Fin 8 → pair_of_rational_vectors (Fin g), ∃ b, ∀ i, φ i b = x i) → dual_lattice_condition L φ →
  (∀ z ∈ Λ, complex_intertwiner Ω 1 z) → (∀ b : pair_of_rational_vectors (Fin g), Dual.affine_transform Ω (Sum.elim b.1 b.2) ∈ Λ ↔ b ∈ L) → ∃ T, product_lattice_condition Ω Λ W T

def dual_log_height_scaling : Prop := ∀ (g R : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
  (y : derivation_rank_kernel_structure g R → L), theta_series_zero_linear_term R W ≠ 0 → proportional_to_embedding i (theta_series_zero_linear_term R W) y →
    height_bound_property_dual_space_heights W R (2 * logHeight y / finrank ℚ L)

def dual_bound_expression (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let D := discriminant_bound_number_field.degree_bound_explicit (g + R g n + d)
  (4 * g + 1) * (D.factorial + discriminant_bound_number_field.discriminant_error_bound D) + C (8 * g + n + R g n + D)

def dual_bound_inequality : Prop := theta_analytic_properties → dual_main_existence → dual_matrix_condition → dual_theta_function_lattice → dual_action_pairing → dual_log_height_scaling →
  ∀ (M₁ R : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Monotone C → (single_map_equivalence_data.height_bound_property_admissible_structure_main_existence_3 M₁ fun g n M d => C (g + n + M + d)) →
    (∀ g n, 0 < R g n ∧ 8 ∣ R g n ∧ M₁ (8 * g) n ∣ R g n) → dual_height_bound_statement_dual_space_heights R (dual_bound_expression R C)

end bounded_height_framework.gaussian_theta_transformations.Dual
