import Proofs.modular_polarization_data
import Proofs.computable_lattice_degree_bound

namespace matrix_quadratic_forms_2

open Matrix galois_stabilizer_spec NumberField

def bounded_finrank_property_transfer (b n : ℕ) (P : ∀ {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e g}, abelian_variety_multiplicative_structure A e g → Prop) : Prop :=
  ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (g : ℕ) (F : abelian_variety_multiplicative_structure A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : rule_entry K) (E : padic_data w), n < E.p → ramification_condition_ramification_uniformization A w) → P F

def lattice_matrix_approximation {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop := ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) ∧ ∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, k • N *ᵥ z ∈ Λ

def computable_lattice_bound_exists_matrix_quadratic_forms_3 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → is_polarizable_by Λ W → star_analytic_gauge_data (extend_omega W) j →
  bounded_integral_multiples j (-J (Fin h) ℤ) t → lattice_matrix_approximation Λ Ω t.factorial → integral_factorization_condition Ω W (H t).factorial

variable (β : ℕ → ℕ)

def computable_matrix_existence : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, bounded_number_field_property (β n) n fun {g} Λ =>
  ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
    is_polarizable_by Λ Ω ∧ bounded_height_representation_matrix_quadratic_forms (H n) Ω ∧ star_analytic_gauge_data (extend_omega Ω) j ∧ bounded_integral_multiples j (-J _ ℤ) (H n)

def computable_two_arg_lattice_bound : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, bounded_number_field_property (β n) n fun Λ =>
  ∀ Ω, lattice_matrix_approximation Λ Ω k.factorial → bounded_height_representation_matrix_quadratic_forms (H n k) Ω

def computable_complex_factorial_bound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, bounded_finrank_property_transfer (β n) n fun F =>
  trace_pairing_representative F.complex (H n).factorial ∧ ∃ E, polarization_condition_matrix_quadratic_forms_2 F.complex E (H n).factorial

def computable_characteristic_bound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, bounded_finrank_property_transfer (β n) n fun F =>
  ∀ χ, cyclotomic_character_action χ → ∃ E, polarization_condition_matrix_quadratic_forms_2 F.complex E (H n).factorial ∧ ∀ s, modular_polarization_relation (F.law s) (χ s) E E

def computable_finite_set_bound : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ ∀ n k,
  ∃ S : ∀ g, Finset (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ × Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ), (∀ g, (S g).card ≤ B n k) ∧
    bounded_finrank_property_transfer (β n) n fun {_ _ _ g} F => ∀ E, polarization_condition_matrix_quadratic_forms_2 F.complex E k.factorial →
      ∃ x ∈ S g, ∃ a, IsUnit a ∧ intertwining_matrix F.complex x.1 a ∧ aᵀ * x.2 * a = E

def computable_uniform_bound_matrix_quadratic_forms : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ β n, exists_conjugate_pair g (min (β n) n) n (B n)

end matrix_quadratic_forms_2
