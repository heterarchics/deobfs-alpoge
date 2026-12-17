import Proofs.nonvanishing_height_scheme
import Proofs.phase_weighted_frame_product
import Proofs.symplectic_interchange_condition
import Proofs.analytic_family_bounds

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework_2.V.primcodable_structure NumberField Height Module Fintype matrix_quadratic_forms_2 multivariable_power_series_bounds
open scoped Nat

variable {g M : ℕ}

structure matrix_transfer_structure (s : phase_map_structure_matrix_quadratic_forms_2 g M) (Ω W : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Prop where
  det : A.det ^ 4 = κ ^ 8
  null : theta_series_zero_linear_term M Ω = κ • s.null W
  gradient : ∀ e j, rational_point_lattice_term {j} M Ω 0 e = κ * s.phase e * ∑ i, rational_point_lattice_term {i} M W 0 (s.map e) * A i j
  harmonic : ∀ c P, shifted_eval_sum Ω c P = κ ^ 2 * s.phase c.1 * s.phase c.2 *
    shifted_eval_sum W (s.map c.1, s.map c.2) (aeval (fun j => ∑ i, X i * C (A i j)) P)

def theta_series_transformations : Prop := ∀ g M, 0 < M → 4 ∣ M → ∀ T : symmetry_data_matrix_quadratic_forms_2 (Fin g), ∃ (s : phase_map_structure_matrix_quadratic_forms_2 g M)
  (π : Equiv.Perm (even_indexed_pair_type g M)), (∀ e, (π e).1 = s.map e.1) ∧
    ∀ Ω W κ, symmetric_positive_definite_complex_matrix Ω → symmetric_positive_definite_complex_matrix W → T.interchange_condition Ω W κ → ∃ A, matrix_transfer_structure s Ω W κ A

def theta_shifted_eval : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M),
  symmetric_positive_definite_complex_matrix τ → IsLinearMap ℂ (shifted_eval_sum τ c) ∧ ∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (l : ι → Fin g),
    shifted_eval_sum τ c (∏ i ∈ s, X (l i)) = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (rational_point_lattice_term (t.val.map l) M τ 0 c.1 * rational_point_lattice_term ((s \ t).val.map l) M τ 0 c.2)

section Vector
variable (M) {δ : Type} (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ)

def phase_fourth_power_condition (k : ℕ) : Prop := ∀ T : symmetry_data_matrix_quadratic_forms_2 (Fin g), ∃ (s : phase_map_structure_matrix_quadratic_forms_2 g M) (π : Equiv.Perm δ) (ζ : δ → ℂ),
  (∀ j, ζ j ^ (4 * M ^ 2) = 1) ∧ ∀ Ω W κ, symmetric_positive_definite_complex_matrix Ω → symmetric_positive_definite_complex_matrix W → T.interchange_condition Ω W κ →
    theta_series_zero_linear_term M Ω = κ • s.null W ∧ ∀ j, Φ Ω j ^ 4 = κ ^ (4 * k) * (ζ j * Φ W (π j)) ^ 4

structure bounded_nonvanishing_structure [Fintype δ] (n A : ℕ) : Prop where
  pos : 0 < n
  card_le : card δ ≤ A
  bounded_by_system_construction : ∀ j, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_complex_matrix (periodic_on M ξ)} A fun ξ => n * Φ (periodic_on M ξ) j
  norm_le : ∀ Ω, symmetric_positive_definite_complex_matrix Ω → imaginary_part_lower_bound_matrix_quadratic_forms (1 / (4 * (g + 1)! : ℕ)) Ω → ∀ j, ‖n * Φ Ω j‖ ≤ A

def is_pseudo_algebraically_closed_with_transcendence (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ Ω, hermite_reduction_conditions Ω → ∃ j, c * Real.exp (-(r * matrix_quadratic_forms_2.trace_imaginary Ω)) ≤ ‖Φ Ω j‖
end Vector

def parametric_predicate_scheme_admissible_structure_main_existence (P : ∀ (g _ _ _ _ : ℕ) (δ : Type) [Fintype δ], (Matrix (Fin g) (Fin g) ℂ → δ → ℂ) → Prop) : Prop :=
  ∀ (g M k n A : ℕ) (δ : Type) [Fintype δ] (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ), def_factorial_power_bound g ≤ M → 4 ∣ M → 0 < k →
    phase_fourth_power_condition M Φ k → bounded_nonvanishing_structure M Φ n A → P g M k n A δ Φ

def evaluated_family (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → even_indexed_pair_type g M) : ℂ :=
  determinant_of_column_matrix M τ (Subtype.val ∘ E)

variable (G : ℕ → ℕ)

def fiber_bundle_existence : Prop := parametric_predicate_scheme_admissible_structure_main_existence fun g M k n A δ _ Φ => ∃ (S : Type) (_ : Fintype S)
  (X : analytic_family_structure_multivariable_power_series_bounds (Sym2 (Fin g)) (derivation_rank_kernel_structure g M) Unit δ S (4 * k) 0), X.conditions (G (g + M + A)) ∧
    (∀ χ, covering_condition_matrix_quadratic_forms_2 χ → X.coeff_bounded_by_q_pow χ (Real.pi / (32 * (g + 1)!))) ∧ (∀ r, is_pseudo_algebraically_closed_with_transcendence Φ r → X.good_state_structure (4 * r)) ∧
    (∀ s ξ, X.fibre s ξ = 1) ∧ X.denominator = 0 ∧ ∃ s, ∀ Ω, symmetric_positive_definite_complex_matrix Ω → ∃ ξ ∈ X.domain,
      X.base s ξ = theta_series_zero_linear_term M Ω ∧ X.form s ξ = fun j => (n * Φ Ω j) ^ 4

def number_field_height_bound_admissible_structure_main_existence : Prop := parametric_predicate_scheme_admissible_structure_main_existence fun g M k _ A δ _ Φ => ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L), proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : δ → L'),
      i'.comp (algebraMap L L') = i ∧ proportional_to_embedding i' (Φ τ) w ∧
        normalized_log_height_gaussian_theta_transformations_3 L w ≤ (k + 1) * logHeight y + G (g + M + k + A) * finrank ℚ L

def conditional_height_bound_admissible_structure_main_existence : Prop := parametric_predicate_scheme_admissible_structure_main_existence fun g M k _ A δ _ Φ => ∀ (e : ℕ) (r : ℝ), is_pseudo_algebraically_closed_with_transcendence Φ r →
  4 ^ g * (e + 1) * (4 * r) < Real.pi / (32 * (g + 1)!) → ∀ τ, symmetric_positive_definite_complex_matrix τ → Φ τ ≠ 0 ∧ ∀ (L : Type) [Field L]
    [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L) (w : δ → L), proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      proportional_to_embedding i (Φ τ) w →
        (k - 1 / (e + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + M + k + A + e) * finrank ℚ L

def phase_condition_verification : Prop := ∀ g M, 0 < M → 4 ∣ M → phase_fourth_power_condition M (evaluated_family (g := g) M) (g + 2) ∧
  ∀ s D, phase_fourth_power_condition M (fun τ => product_over_groups (g := g) (M := M) (s := s) (D := D) τ) (D * (g + 1) + 2 * s)

def bounded_nonvanishing_verification : Prop := ∀ g M, 0 < M → bounded_nonvanishing_structure M (evaluated_family (g := g) M) (M ^ g) (G (g + M)) ∧
  ∀ s D, bounded_nonvanishing_structure M (fun τ => product_over_groups (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D)) (G (g + M + s + D))

def gaussian_theta_braid (N : ℕ → ℕ) : Prop := ∀ g M, N g ≤ M → 4 ∣ M → is_pseudo_algebraically_closed_with_transcendence (evaluated_family (g := g) M) (N g / M ^ 2)

def scaled_product_admissible_structure_main_existence (M₁ : ℕ → ℕ → ℕ) (N : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g n * (4 * (def_factorial_power_bound g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g))

def twist_data_group_structure : Prop := ∀ G G', Lift G G' → fiber_bundle_existence G'
def lift_preserves_two_properties : Prop := ∀ G G', Lift G G' → fiber_bundle_existence G → number_field_height_bound_admissible_structure_main_existence G'
def iterated_degree_height_bounds : Prop := ∀ G G', Lift G G' → fiber_bundle_existence G → conditional_height_bound_admissible_structure_main_existence G'
def conjunction_implies_main : Prop := theta_series_transformations → theta_shifted_eval → phase_condition_verification
def lift_implies_another_property : Prop := theta_shifted_eval → ∀ G G', Lift G G' → bounded_nonvanishing_verification G'
def iterate_lift_bounds : Prop := twist_data_group_structure → lift_preserves_two_properties → iterated_degree_height_bounds → phase_condition_verification →
  (∀ G G', Lift G G' → bounded_nonvanishing_verification G') → ∀ M₁ N, shifted_kernel_sum_bounds M₁ → gaussian_theta_braid N →
    base_lift_conditions (scaled_product_admissible_structure_main_existence M₁ N)

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
