module
public import Proofs.height_data_rules
public import Proofs.abc_bounded_height_conjecture
public import Proofs.bounded_degree_homogeneous_poly
public import Proofs.factorization_exponent_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

abbrev lie_algebra_basis_structure (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace lie_algebra_basis_structure
variable {r : ℕ}
abbrev property_z_monotone_in_R : lie_algebra_basis_structure r := .inl 0
abbrev restrict_last_coords : lie_algebra_basis_structure r := .inl 1
abbrev coefficient_zero_on_inr : lie_algebra_basis_structure r := .inl 2
abbrev index_three : lie_algebra_basis_structure r := .inl 3
abbrev a : lie_algebra_basis_structure r := .inl 4
abbrev b : lie_algebra_basis_structure r := .inl 5
abbrev c : lie_algebra_basis_structure r := .inl 6
abbrev m : lie_algebra_basis_structure r := .inl 7
abbrev s : lie_algebra_basis_structure r := .inl 8
abbrev t : lie_algebra_basis_structure r := .inl 9
abbrev min_gap_nnreal : lie_algebra_basis_structure r := .inl 10
abbrev q (i : Fin 3) : lie_algebra_basis_structure r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : lie_algebra_basis_structure r := .inr (.inr (v, j))
end lie_algebra_basis_structure

def nat_poly_bound_growth_bound_predicates (r : ℕ) (v : Fin 3) : MvPolynomial (lie_algebra_basis_structure r) ℤ := ∏ j, X (lie_algebra_basis_structure.u v j) ^ ex r j
def power_param (r : ℕ) : MvPolynomial (lie_algebra_basis_structure r) ℤ := ∏ v, ∏ j, X (lie_algebra_basis_structure.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (lie_algebra_basis_structure r) ℤ :=
  ![X lie_algebra_basis_structure.coefficient_zero_on_inr - nat_poly_bound_growth_bound_predicates r 0 * (nat_poly_bound_growth_bound_predicates r 2 * X (lie_algebra_basis_structure.q 1) + X lie_algebra_basis_structure.restrict_last_coords ^ r * nat_poly_bound_growth_bound_predicates r 1 * X (lie_algebra_basis_structure.q 2)),
    X lie_algebra_basis_structure.index_three - nat_poly_bound_growth_bound_predicates r 1 * (nat_poly_bound_growth_bound_predicates r 2 * X (lie_algebra_basis_structure.q 0) - X lie_algebra_basis_structure.property_z_monotone_in_R ^ r * nat_poly_bound_growth_bound_predicates r 0 * X (lie_algebra_basis_structure.q 2)),
    X lie_algebra_basis_structure.a - X lie_algebra_basis_structure.property_z_monotone_in_R ^ r * X lie_algebra_basis_structure.coefficient_zero_on_inr,
    X lie_algebra_basis_structure.b - X lie_algebra_basis_structure.restrict_last_coords ^ r * X lie_algebra_basis_structure.index_three,
    X lie_algebra_basis_structure.c - (X lie_algebra_basis_structure.a + X lie_algebra_basis_structure.b),
    X lie_algebra_basis_structure.m - (X lie_algebra_basis_structure.s * X lie_algebra_basis_structure.b + X lie_algebra_basis_structure.t * X lie_algebra_basis_structure.a),
    X lie_algebra_basis_structure.min_gap_nnreal - power_param r]
def index_to_variable (r : ℕ) : ℕ → lie_algebra_basis_structure r
  | 0 => lie_algebra_basis_structure.min_gap_nnreal
  | _ + 1 => lie_algebra_basis_structure.c

def spectral_decomposition_core (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def exists_renaming_subgroup (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def degree_sequence (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => spectral_decomposition_core m * (l - (2 * s + 1))
  | j + 1 => exists_renaming_subgroup d κ (j + 1)
def indicator_nnreal_module_map_teichmuller (d r s l m κ : ℕ) (τ : lie_algebra_basis_structure r → ℝ) : ℕ → ℝ
  | 0 => d * spectral_decomposition_core m * ((τ lie_algebra_basis_structure.coefficient_zero_on_inr + τ lie_algebra_basis_structure.index_three) * (l + s) + (τ lie_algebra_basis_structure.property_z_monotone_in_R + τ lie_algebra_basis_structure.restrict_last_coords) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ lie_algebra_basis_structure.a) (max (τ lie_algebra_basis_structure.b) (τ lie_algebra_basis_structure.c)) +
      ((d - 1) * τ lie_algebra_basis_structure.c + τ lie_algebra_basis_structure.m) * ∑ i ∈ Finset.range (j + 1), (exists_renaming_subgroup d κ (i + 1) : ℝ)
def threshold_k (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1))

def local_solvability_property (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      conjugate_tau p _ K h ∈ span_product_submodule p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def null_submodule_family (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : lie_algebra_basis_structure r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : lie_algebra_basis_structure r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => teichm_ller_lift p (fun _ : lie_algebra_basis_structure r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, conjugate_tau p _ K (X (index_to_variable r j, i))) ^ g j

def over_product_case : Prop :=
  ∀ s l m κ d r k : ℕ, local_solvability_property s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → threshold_k d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : lie_algebra_basis_structure r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      conjugate_tau p _ (probabilistic_independence_bounds.positive_valuation_set p) (∏ i, X (lie_algebra_basis_structure.c, i) ^ e i * X (lie_algebra_basis_structure.m, i) ^ e' i) ∈
        null_submodule_family p (probabilistic_independence_bounds.positive_valuation_set p) d r m k τ (indicator_nnreal_module_map_teichmuller d r s l m κ τ) (degree_sequence d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def log_house (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def discr_log_bound_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure solution_constraints (d r : ℕ) (δ h o : ℝ) (z : lie_algebra_basis_structure r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z lie_algebra_basis_structure.c ≠ 0 ∧ z lie_algebra_basis_structure.m ≠ 0
  all : ∀ x, log_house (z x) ≤ 10 * d * h
  tower_one_lower_bound : ∀ x ∈ ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three, lie_algebra_basis_structure.a, lie_algebra_basis_structure.b, lie_algebra_basis_structure.c} : Set (lie_algebra_basis_structure r)), log_house (z x) ≤ h + o
  unit : log_house (z lie_algebra_basis_structure.property_z_monotone_in_R) ≤ h / r + o ∧ log_house (z lie_algebra_basis_structure.restrict_last_coords) ≤ h / r + o
  small : log_house (z lie_algebra_basis_structure.m) ≤ o
  implies_E : d * (h - o) ≤ one_le_pow_2 (Algebra.norm ℤ (z lie_algebra_basis_structure.c))
  lo : d * (log_house (z lie_algebra_basis_structure.coefficient_zero_on_inr) + log_house (z lie_algebra_basis_structure.index_three) + h * (δ - 6 / r) - o) ≤ one_le_pow_2 (Algebra.norm ℤ (z lie_algebra_basis_structure.min_gap_nnreal))
  hi : one_le_pow_2 (Algebra.norm ℤ (z lie_algebra_basis_structure.min_gap_nnreal)) ≤ 10 * d * h
end Field

def number_field_generator_property (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - δ) * diophantine_approximation_height_bounds.ht x →
      cF d r * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht x →
      ∃ (h : ℝ) (z : lie_algebra_basis_structure r → 𝓞 F), diophantine_approximation_height_bounds.ht x ≤ h ∧ solution_constraints d r (δ / 2 ^ (d + 2)) h (cF d r * discr_log_bound_height_bound_monomial_system F) z

def rank_bound_height_bound_monomial_system (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def lam_eq (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def inverse_matrix_is_positive (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := rank_bound_height_bound_monomial_system d t * cF d (rank_bound_height_bound_monomial_system d t) + J₀ + Q + 1

def field_structure_main_convergence : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), number_field_generator_property cF → over_product_case → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → local_solvability_property s (lam_eq s d t) m κ →
    number_field_smoothness d (lie_algebra_basis_structure (rank_bound_height_bound_monomial_system d t)) (Fin 7) (m + 1) (d + 1) (threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_eq s d t) m κ) J₀ Q →
    diophantine_approximation_height_bounds.shift_le_x d (1 / (t + 1)) (inverse_matrix_is_positive cF d t J₀ Q)

end bounded_height_framework.height_bound_monomial_system
