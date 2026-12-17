module
public import Proofs.height_data_rules
public import Proofs.abc_bounded_height_conjecture
public import Proofs.homogeneous_polynomial_existence
public import Proofs.prime_factorization_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.number_field_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

abbrev join_of_ring_hom_ranges (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace join_of_ring_hom_ranges
variable {r : ℕ}
abbrev index_zero_index_type_convenience : join_of_ring_hom_ranges r := .inl 0
abbrev weight_of_pair : join_of_ring_hom_ranges r := .inl 1
abbrev opaque_zero_le_t_minus_invR_times_J : join_of_ring_hom_ranges r := .inl 2
abbrev index_three : join_of_ring_hom_ranges r := .inl 3
abbrev a : join_of_ring_hom_ranges r := .inl 4
abbrev b : join_of_ring_hom_ranges r := .inl 5
abbrev c : join_of_ring_hom_ranges r := .inl 6
abbrev m : join_of_ring_hom_ranges r := .inl 7
abbrev s : join_of_ring_hom_ranges r := .inl 8
abbrev t : join_of_ring_hom_ranges r := .inl 9
abbrev teichmuller_product : join_of_ring_hom_ranges r := .inl 10
abbrev q (i : Fin 3) : join_of_ring_hom_ranges r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : join_of_ring_hom_ranges r := .inr (.inr (v, j))
end join_of_ring_hom_ranges

def power_2 (r : ℕ) (v : Fin 3) : MvPolynomial (join_of_ring_hom_ranges r) ℤ := ∏ j, X (join_of_ring_hom_ranges.u v j) ^ ex r j
def modified_energy_functional (r : ℕ) : MvPolynomial (join_of_ring_hom_ranges r) ℤ := ∏ v, ∏ j, X (join_of_ring_hom_ranges.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (join_of_ring_hom_ranges r) ℤ :=
  ![X join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J - power_2 r 0 * (power_2 r 2 * X (join_of_ring_hom_ranges.q 1) + X join_of_ring_hom_ranges.weight_of_pair ^ r * power_2 r 1 * X (join_of_ring_hom_ranges.q 2)),
    X join_of_ring_hom_ranges.index_three - power_2 r 1 * (power_2 r 2 * X (join_of_ring_hom_ranges.q 0) - X join_of_ring_hom_ranges.index_zero_index_type_convenience ^ r * power_2 r 0 * X (join_of_ring_hom_ranges.q 2)),
    X join_of_ring_hom_ranges.a - X join_of_ring_hom_ranges.index_zero_index_type_convenience ^ r * X join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J,
    X join_of_ring_hom_ranges.b - X join_of_ring_hom_ranges.weight_of_pair ^ r * X join_of_ring_hom_ranges.index_three,
    X join_of_ring_hom_ranges.c - (X join_of_ring_hom_ranges.a + X join_of_ring_hom_ranges.b),
    X join_of_ring_hom_ranges.m - (X join_of_ring_hom_ranges.s * X join_of_ring_hom_ranges.b + X join_of_ring_hom_ranges.t * X join_of_ring_hom_ranges.a),
    X join_of_ring_hom_ranges.teichmuller_product - modified_energy_functional r]
def index_to_variable (r : ℕ) : ℕ → join_of_ring_hom_ranges r
  | 0 => join_of_ring_hom_ranges.teichmuller_product
  | _ + 1 => join_of_ring_hom_ranges.c

def spectral_decomposition_core (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def exists_renaming_subgroup (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def degree_sequence (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => spectral_decomposition_core m * (l - (2 * s + 1))
  | j + 1 => exists_renaming_subgroup d κ (j + 1)
def norm_tuple (d r s l m κ : ℕ) (τ : join_of_ring_hom_ranges r → ℝ) : ℕ → ℝ
  | 0 => d * spectral_decomposition_core m * ((τ join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J + τ join_of_ring_hom_ranges.index_three) * (l + s) + (τ join_of_ring_hom_ranges.index_zero_index_type_convenience + τ join_of_ring_hom_ranges.weight_of_pair) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ join_of_ring_hom_ranges.a) (max (τ join_of_ring_hom_ranges.b) (τ join_of_ring_hom_ranges.c)) +
      ((d - 1) * τ join_of_ring_hom_ranges.c + τ join_of_ring_hom_ranges.m) * ∑ i ∈ Finset.range (j + 1), (exists_renaming_subgroup d κ (i + 1) : ℝ)
def threshold_k (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1))

def existence_property_height_bound_monomial_system (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      map_stab p _ K h ∈ span_product_submodule p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def null_submodule_family (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : join_of_ring_hom_ranges r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (computable_with_exp_bound K fun _ : join_of_ring_hom_ranges r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => teichm_ller_lift p (fun _ : join_of_ring_hom_ranges r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, map_stab p _ K (X (index_to_variable r j, i))) ^ g j

def main_theorem_statement_height_bound_monomial_system_2 : Prop :=
  ∀ s l m κ d r k : ℕ, existence_property_height_bound_monomial_system s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → threshold_k d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : join_of_ring_hom_ranges r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      map_stab p _ (probabilistic_independence_bounds.alg_closure p) (∏ i, X (join_of_ring_hom_ranges.c, i) ^ e i * X (join_of_ring_hom_ranges.m, i) ^ e' i) ∈
        null_submodule_family p (probabilistic_independence_bounds.alg_closure p) d r m k τ (norm_tuple d r s l m κ τ) (degree_sequence d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def log_house (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def discr_log_bound_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure solution_constraints (d r : ℕ) (δ h o : ℝ) (z : join_of_ring_hom_ranges r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z join_of_ring_hom_ranges.c ≠ 0 ∧ z join_of_ring_hom_ranges.m ≠ 0
  all : ∀ x, log_house (z x) ≤ 10 * d * h
  sigma_tendsto_at_top : ∀ x ∈ ({join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J, join_of_ring_hom_ranges.index_three, join_of_ring_hom_ranges.a, join_of_ring_hom_ranges.b, join_of_ring_hom_ranges.c} : Set (join_of_ring_hom_ranges r)), log_house (z x) ≤ h + o
  unit : log_house (z join_of_ring_hom_ranges.index_zero_index_type_convenience) ≤ h / r + o ∧ log_house (z join_of_ring_hom_ranges.weight_of_pair) ≤ h / r + o
  small : log_house (z join_of_ring_hom_ranges.m) ≤ o
  implies_E : d * (h - o) ≤ iterate_F_R (Algebra.norm ℤ (z join_of_ring_hom_ranges.c))
  lo : d * (log_house (z join_of_ring_hom_ranges.opaque_zero_le_t_minus_invR_times_J) + log_house (z join_of_ring_hom_ranges.index_three) + h * (δ - 6 / r) - o) ≤ iterate_F_R (Algebra.norm ℤ (z join_of_ring_hom_ranges.teichmuller_product))
  hi : iterate_F_R (Algebra.norm ℤ (z join_of_ring_hom_ranges.teichmuller_product)) ≤ 10 * d * h
end Field

def height_bound_property_height_bound_monomial_system (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - δ) * diophantine_approximation_height_bounds.ht x →
      cF d r * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht x →
      ∃ (h : ℝ) (z : join_of_ring_hom_ranges r → 𝓞 F), diophantine_approximation_height_bounds.ht x ≤ h ∧ solution_constraints d r (δ / 2 ^ (d + 2)) h (cF d r * discr_log_bound_height_bound_monomial_system F) z

def rank_bound_height_bound_monomial_system (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def s_eq_lam (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def linear_factor_bound_expression_positivity (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := rank_bound_height_bound_monomial_system d t * cF d (rank_bound_height_bound_monomial_system d t) + J₀ + Q + 1

def field_structure_main_convergence : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), height_bound_property_height_bound_monomial_system cF → main_theorem_statement_height_bound_monomial_system_2 → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → existence_property_height_bound_monomial_system s (s_eq_lam s d t) m κ →
    number_field_smoothness d (join_of_ring_hom_ranges (rank_bound_height_bound_monomial_system d t)) (Fin 7) (m + 1) (d + 1) (threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ) J₀ Q →
    diophantine_approximation_height_bounds.cone_small_valuation d (1 / (t + 1)) (linear_factor_bound_expression_positivity cF d t J₀ Q)

end bounded_height_framework.number_field_data
