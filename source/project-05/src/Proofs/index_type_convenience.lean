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

abbrev lt_2 (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace lt_2
variable {r : ℕ}
abbrev index_zero_index_type_convenience : lt_2 r := .inl 0
abbrev index_one_index_type_convenience : lt_2 r := .inl 1
abbrev opaque_zero_le_t_minus_invR_times_J : lt_2 r := .inl 2
abbrev index_three : lt_2 r := .inl 3
abbrev a : lt_2 r := .inl 4
abbrev b : lt_2 r := .inl 5
abbrev c : lt_2 r := .inl 6
abbrev m : lt_2 r := .inl 7
abbrev s : lt_2 r := .inl 8
abbrev t : lt_2 r := .inl 9
abbrev constant_1 : lt_2 r := .inl 10
abbrev q (i : Fin 3) : lt_2 r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : lt_2 r := .inr (.inr (v, j))
end lt_2

def power_2 (r : ℕ) (v : Fin 3) : MvPolynomial (lt_2 r) ℤ := ∏ j, X (lt_2.u v j) ^ ex r j
def power_param (r : ℕ) : MvPolynomial (lt_2 r) ℤ := ∏ v, ∏ j, X (lt_2.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (lt_2 r) ℤ :=
  ![X lt_2.opaque_zero_le_t_minus_invR_times_J - power_2 r 0 * (power_2 r 2 * X (lt_2.q 1) + X lt_2.index_one_index_type_convenience ^ r * power_2 r 1 * X (lt_2.q 2)),
    X lt_2.index_three - power_2 r 1 * (power_2 r 2 * X (lt_2.q 0) - X lt_2.index_zero_index_type_convenience ^ r * power_2 r 0 * X (lt_2.q 2)),
    X lt_2.a - X lt_2.index_zero_index_type_convenience ^ r * X lt_2.opaque_zero_le_t_minus_invR_times_J,
    X lt_2.b - X lt_2.index_one_index_type_convenience ^ r * X lt_2.index_three,
    X lt_2.c - (X lt_2.a + X lt_2.b),
    X lt_2.m - (X lt_2.s * X lt_2.b + X lt_2.t * X lt_2.a),
    X lt_2.constant_1 - power_param r]
def index_to_variable (r : ℕ) : ℕ → lt_2 r
  | 0 => lt_2.constant_1
  | _ + 1 => lt_2.c

def spectral_decomposition_core (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def exists_renaming_subgroup (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def degree_sequence (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => spectral_decomposition_core m * (l - (2 * s + 1))
  | j + 1 => exists_renaming_subgroup d κ (j + 1)
def indicator_nnreal_module_map_teichmuller (d r s l m κ : ℕ) (τ : lt_2 r → ℝ) : ℕ → ℝ
  | 0 => d * spectral_decomposition_core m * ((τ lt_2.opaque_zero_le_t_minus_invR_times_J + τ lt_2.index_three) * (l + s) + (τ lt_2.index_zero_index_type_convenience + τ lt_2.index_one_index_type_convenience) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ lt_2.a) (max (τ lt_2.b) (τ lt_2.c)) +
      ((d - 1) * τ lt_2.c + τ lt_2.m) * ∑ i ∈ Finset.range (j + 1), (exists_renaming_subgroup d κ (i + 1) : ℝ)
def threshold_k (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1))

def local_solvability_property (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      map_stab p _ K h ∈ span_product_submodule p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def null_submodule_family (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : lt_2 r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (computable_with_exp_bound K fun _ : lt_2 r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => teichm_ller_lift p (fun _ : lt_2 r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, map_stab p _ K (X (index_to_variable r j, i))) ^ g j

def main_theorem_statement_height_bound_monomial_system_2 : Prop :=
  ∀ s l m κ d r k : ℕ, local_solvability_property s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → threshold_k d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : lt_2 r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i, X (lt_2.c, i) ^ e i * X (lt_2.m, i) ^ e' i) ∈
        null_submodule_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ (indicator_nnreal_module_map_teichmuller d r s l m κ τ) (degree_sequence d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def log_house (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def discr_log_bound_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure solution_constraints (d r : ℕ) (δ h o : ℝ) (z : lt_2 r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z lt_2.c ≠ 0 ∧ z lt_2.m ≠ 0
  all : ∀ x, log_house (z x) ≤ 10 * d * h
  sigma_tendsto_at_top : ∀ x ∈ ({lt_2.opaque_zero_le_t_minus_invR_times_J, lt_2.index_three, lt_2.a, lt_2.b, lt_2.c} : Set (lt_2 r)), log_house (z x) ≤ h + o
  unit : log_house (z lt_2.index_zero_index_type_convenience) ≤ h / r + o ∧ log_house (z lt_2.index_one_index_type_convenience) ≤ h / r + o
  small : log_house (z lt_2.m) ≤ o
  implies_E : d * (h - o) ≤ negation_vector (Algebra.norm ℤ (z lt_2.c))
  lo : d * (log_house (z lt_2.opaque_zero_le_t_minus_invR_times_J) + log_house (z lt_2.index_three) + h * (δ - 6 / r) - o) ≤ negation_vector (Algebra.norm ℤ (z lt_2.constant_1))
  hi : negation_vector (Algebra.norm ℤ (z lt_2.constant_1)) ≤ 10 * d * h
end Field

def number_field_generator_property (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - δ) * diophantine_approximation_height_bounds.ht x →
      cF d r * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht x →
      ∃ (h : ℝ) (z : lt_2 r → 𝓞 F), diophantine_approximation_height_bounds.ht x ≤ h ∧ solution_constraints d r (δ / 2 ^ (d + 2)) h (cF d r * discr_log_bound_height_bound_monomial_system F) z

def rank_bound_height_bound_monomial_system (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def s_eq_lam (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def linear_factor_bound_expression_positivity (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := rank_bound_height_bound_monomial_system d t * cF d (rank_bound_height_bound_monomial_system d t) + J₀ + Q + 1

def field_structure_main_convergence : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), number_field_generator_property cF → main_theorem_statement_height_bound_monomial_system_2 → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → local_solvability_property s (s_eq_lam s d t) m κ →
    number_field_smoothness d (lt_2 (rank_bound_height_bound_monomial_system d t)) (Fin 7) (m + 1) (d + 1) (threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ) J₀ Q →
    diophantine_approximation_height_bounds.extended_graph_type d (1 / (t + 1)) (linear_factor_bound_expression_positivity cF d t J₀ Q)

end bounded_height_framework.height_bound_monomial_system
