import Proofs.minkowski_integral_approximation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

def lattice_point_set (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def house_degree_weighted_sum {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def inverse_pair_mod_m {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, polynomial_truncation_agreement m (aeval Φ (aeval G η)) η ∧ polynomial_truncation_agreement m (aeval G (aeval Φ η)) η

def integral_basis_implies_lattice_exists_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k : ℕ) (s : Fin r → 𝓞 F) (ℓ H T : ℝ), 0 < m → m ≤ k →
  (∀ x : 𝓞 F, approximation_by_surjective_eval m x → ∃ P, polynomial_truncation_agreement m (polynomial_evaluation_shift s P) (C x) ∧ bounded_degree_coeff_condition ℓ k P (Real.exp T * house (x : F) + Real.exp H)) →
  Nonempty (adapted_matrix_structure (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H T)
def bounded_divisor_existence_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Δ : 𝓞 F) (G : ℝ), Δ ≠ 0 →
  16 * finrank ℚ F * approximation_constant F * house (Δ : F) ≤ G → ∃ b, bounded_dual_basis_condition b G ∧ ∀ i, Δ ∣ b i
def construction_of_shifted_system : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * log_three_times_bound_plus_house F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * bit_decode F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    good_frame_structure_algebraic_number_theory_minkowski s ℓ (2 * 10 ^ 6 * bit_decode F ^ 2 * (log_three_times_bound_plus_house F + Real.log (K + 1)))

def main_implication_chain_algebraic_number_theory_minkowski_2 : Prop := exists_small_generators_with_height_bound → frame_existence_statement_algebraic_number_theory_minkowski → frame_extension_statement_algebraic_number_theory_minkowski_2 → construction_of_shifted_system
def secondary_implication_chain_algebraic_number_theory_minkowski_2 : Prop := polynomial_evaluation_bounds_2 → frame_surjectivity_statement → relation_ideal_generation
def poly_bounds_and_frame_surj_impl_diff_ideal_rep : Prop := polynomial_evaluation_bounds_2 → frame_surjectivity_statement → differential_ideal_representation
def max_ideal_finitely_gen_impl_annihilator_exists : Prop := maximal_ideal_finitely_generated_over_Z_algebraic_number_theory_minkowski_3 → maximal_ideal_contains_generator_with_annihilator
def annihilator_implies_ideal_power_membership : Prop := maximal_ideal_contains_generator_with_annihilator → polynomial_vanishing_implies_ideal_power_membership
def prop_implication_d_algebraic_number_theory_minkowski : Prop := polynomial_evaluation_bounds_2 → frame_surjectivity_statement → relation_ideal_generation → differential_ideal_representation → polynomial_vanishing_implies_ideal_power_membership → approximation_step_one_algebraic_number_theory_minkowski
def prop_implication_e_algebraic_number_theory_minkowski : Prop := polynomial_evaluation_bounds_2 → approximation_step_two
def prop_implication_f_algebraic_number_theory_minkowski : Prop := polynomial_evaluation_bounds_2 → approximation_step_one_algebraic_number_theory_minkowski → approximation_step_two → bounded_approximation_refinement_prop
def main_implication_chain_algebraic_number_theory_minkowski_5 : Prop := construction_of_shifted_system → polynomial_evaluation_bounds_2 → bounded_approximation_refinement_prop → integral_basis_implies_lattice_exists_algebraic_number_theory_minkowski_3 → main_existence_statement_algebraic_number_theory_minkowski_2
def secondary_implication_chain_algebraic_number_theory_minkowski_3 : Prop := different_kahler_vanishing → surjective_lift_approximation_prop → different_ideal_power_divisibility
def different_implies_local_approximation_kahler_vanishing : Prop := different_kahler_vanishing → kahler_differential_ideal_bound

end bounded_height_framework.algebraic_number_theory_minkowski
