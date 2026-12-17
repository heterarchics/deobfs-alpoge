module
public import Proofs.height_data_rules
public import Proofs.abc_bounded_height_conjecture
public import Proofs.homogeneous_polynomial_existence
public import Proofs.prime_factorization_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

abbrev finite_index_full_lattice (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace finite_index_full_lattice
variable {r : ℕ}
abbrev index_zero_index_type_convenience : finite_index_full_lattice r := .inl 0
abbrev index_one_index_type_convenience : finite_index_full_lattice r := .inl 1
abbrev opaque_zero_le_t_minus_invR_times_J : finite_index_full_lattice r := .inl 2
abbrev index_three : finite_index_full_lattice r := .inl 3
abbrev a : finite_index_full_lattice r := .inl 4
abbrev b : finite_index_full_lattice r := .inl 5
abbrev c : finite_index_full_lattice r := .inl 6
abbrev m : finite_index_full_lattice r := .inl 7
abbrev s : finite_index_full_lattice r := .inl 8
abbrev t : finite_index_full_lattice r := .inl 9
abbrev constant_1 : finite_index_full_lattice r := .inl 10
abbrev q (i : Fin 3) : finite_index_full_lattice r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : finite_index_full_lattice r := .inr (.inr (v, j))
end finite_index_full_lattice

def power_2 (r : ℕ) (v : Fin 3) : MvPolynomial (finite_index_full_lattice r) ℤ := ∏ j, X (finite_index_full_lattice.u v j) ^ ex r j
def power_param (r : ℕ) : MvPolynomial (finite_index_full_lattice r) ℤ := ∏ v, ∏ j, X (finite_index_full_lattice.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (finite_index_full_lattice r) ℤ :=
  ![X finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J - power_2 r 0 * (power_2 r 2 * X (finite_index_full_lattice.q 1) + X finite_index_full_lattice.index_one_index_type_convenience ^ r * power_2 r 1 * X (finite_index_full_lattice.q 2)),
    X finite_index_full_lattice.index_three - power_2 r 1 * (power_2 r 2 * X (finite_index_full_lattice.q 0) - X finite_index_full_lattice.index_zero_index_type_convenience ^ r * power_2 r 0 * X (finite_index_full_lattice.q 2)),
    X finite_index_full_lattice.a - X finite_index_full_lattice.index_zero_index_type_convenience ^ r * X finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J,
    X finite_index_full_lattice.b - X finite_index_full_lattice.index_one_index_type_convenience ^ r * X finite_index_full_lattice.index_three,
    X finite_index_full_lattice.c - (X finite_index_full_lattice.a + X finite_index_full_lattice.b),
    X finite_index_full_lattice.m - (X finite_index_full_lattice.s * X finite_index_full_lattice.b + X finite_index_full_lattice.t * X finite_index_full_lattice.a),
    X finite_index_full_lattice.constant_1 - power_param r]
def index_to_variable (r : ℕ) : ℕ → finite_index_full_lattice r
  | 0 => finite_index_full_lattice.constant_1
  | _ + 1 => finite_index_full_lattice.c

def spectral_decomposition_core (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def exists_renaming_subgroup (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def degree_sequence (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => spectral_decomposition_core m * (l - (2 * s + 1))
  | j + 1 => exists_renaming_subgroup d κ (j + 1)
def indicator_nnreal_module_map_teichmuller (d r s l m κ : ℕ) (τ : finite_index_full_lattice r → ℝ) : ℕ → ℝ
  | 0 => d * spectral_decomposition_core m * ((τ finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J + τ finite_index_full_lattice.index_three) * (l + s) + (τ finite_index_full_lattice.index_zero_index_type_convenience + τ finite_index_full_lattice.index_one_index_type_convenience) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ finite_index_full_lattice.a) (max (τ finite_index_full_lattice.b) (τ finite_index_full_lattice.c)) +
      ((d - 1) * τ finite_index_full_lattice.c + τ finite_index_full_lattice.m) * ∑ i ∈ Finset.range (j + 1), (exists_renaming_subgroup d κ (i + 1) : ℝ)
def threshold_k (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1))

def local_solvability_property (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      map_stab p _ K h ∈ span_product_submodule p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def null_submodule_family (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : finite_index_full_lattice r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (computable_with_exp_bound K fun _ : finite_index_full_lattice r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => teichm_ller_lift p (fun _ : finite_index_full_lattice r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, map_stab p _ K (X (index_to_variable r j, i))) ^ g j

def main_theorem_statement_height_bound_monomial_system_2 : Prop :=
  ∀ s l m κ d r k : ℕ, local_solvability_property s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → threshold_k d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : finite_index_full_lattice r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i, X (finite_index_full_lattice.c, i) ^ e i * X (finite_index_full_lattice.m, i) ^ e' i) ∈
        null_submodule_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ (indicator_nnreal_module_map_teichmuller d r s l m κ τ) (degree_sequence d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def log_house (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def discr_log_bound_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure solution_constraints (d r : ℕ) (δ h o : ℝ) (z : finite_index_full_lattice r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z finite_index_full_lattice.c ≠ 0 ∧ z finite_index_full_lattice.m ≠ 0
  all : ∀ x, log_house (z x) ≤ 10 * d * h
  sigma_tendsto_at_top : ∀ x ∈ ({finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J, finite_index_full_lattice.index_three, finite_index_full_lattice.a, finite_index_full_lattice.b, finite_index_full_lattice.c} : Set (finite_index_full_lattice r)), log_house (z x) ≤ h + o
  unit : log_house (z finite_index_full_lattice.index_zero_index_type_convenience) ≤ h / r + o ∧ log_house (z finite_index_full_lattice.index_one_index_type_convenience) ≤ h / r + o
  small : log_house (z finite_index_full_lattice.m) ≤ o
  implies_E : d * (h - o) ≤ negation_vector (Algebra.norm ℤ (z finite_index_full_lattice.c))
  lo : d * (log_house (z finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J) + log_house (z finite_index_full_lattice.index_three) + h * (δ - 6 / r) - o) ≤ negation_vector (Algebra.norm ℤ (z finite_index_full_lattice.constant_1))
  hi : negation_vector (Algebra.norm ℤ (z finite_index_full_lattice.constant_1)) ≤ 10 * d * h
end Field

def number_field_generator_property (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - δ) * diophantine_approximation_height_bounds.ht x →
      cF d r * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht x →
      ∃ (h : ℝ) (z : finite_index_full_lattice r → 𝓞 F), diophantine_approximation_height_bounds.ht x ≤ h ∧ solution_constraints d r (δ / 2 ^ (d + 2)) h (cF d r * discr_log_bound_height_bound_monomial_system F) z

def rank_bound_height_bound_monomial_system (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def s_eq_lam (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def linear_factor_bound_expression_positivity (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := rank_bound_height_bound_monomial_system d t * cF d (rank_bound_height_bound_monomial_system d t) + J₀ + Q + 1

def field_structure_main_convergence : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), number_field_generator_property cF → main_theorem_statement_height_bound_monomial_system_2 → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → local_solvability_property s (s_eq_lam s d t) m κ →
    number_field_smoothness d (finite_index_full_lattice (rank_bound_height_bound_monomial_system d t)) (Fin 7) (m + 1) (d + 1) (threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ) J₀ Q →
    diophantine_approximation_height_bounds.solution_point_data d (1 / (t + 1)) (linear_factor_bound_expression_positivity cF d t J₀ Q)

end bounded_height_framework.height_bound_monomial_system
