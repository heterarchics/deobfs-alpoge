module

public import Proofs.field_approximation_sieve
public import Proofs.weighted_integral_cone
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def sieve_parameter_context.depth (sc : sieve_parameter_context) (m : ℕ) : sieve_parameter_context where
  ω := sc.ω
  n := max 1 (min m sc.n)
  T := sc.T
  e := sc.e
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := le_max_left _ _
  log_bound_34 := by
    rcases le_or_gt 0 (Real.log sc.Y) with h | h
    · calc ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ (sc.n : ℝ) * Real.log sc.Y := by
            apply mul_le_mul_of_nonneg_right _ h
            exact_mod_cast max_le sc.n_at_least_one (min_le_right _ _)
        _ ≤ sc.T := sc.log_bound_34
    · have h0 : ((max 1 (min m sc.n) : ℕ) : ℝ) * Real.log sc.Y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le
      linarith [sc.sc_T_lower_bound]
  sc_T_lower_bound := sc.sc_T_lower_bound
  t_upper_bound := sc.t_upper_bound
  chain_edge_lengths_positive := sc.chain_edge_lengths_positive
  linear_log_cubic_bound := sc.linear_log_cubic_bound
  tau_positive_2 := sc.tau_positive_2
  tau_le_bound_2 := sc.tau_le_bound_2
  scale_bound := sc.scale_bound

theorem sieve_parameter_context.depth_n_equals_m {sc : sieve_parameter_context} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ sc.n) : (sieve_parameter_context.depth sc m).n = m := by
  show max 1 (min m sc.n) = m
  rw [min_eq_left h2, max_eq_right h1]

theorem sieve_parameter_context.depth_preserves_fields (sc : sieve_parameter_context) (m : ℕ) :
    (sieve_parameter_context.depth sc m).ω = sc.ω ∧ (sieve_parameter_context.depth sc m).T = sc.T ∧ (sieve_parameter_context.depth sc m).e = sc.e ∧
      (sieve_parameter_context.depth sc m).τ = sc.τ ∧ (sieve_parameter_context.depth sc m).G = sc.G ∧ (sieve_parameter_context.depth sc m).lo = sc.lo ∧
      (sieve_parameter_context.depth sc m).Y = sc.Y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev bounded_measurable_function (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0

def bounded_measurable_function.is_pull_family (g : Parameters) (m : ℕ) (a : bounded_measurable_function L) : Prop :=
  ∀ τ, decreasing_truncated_sequence_prop m (a τ) ∧ g.consistent_weighting (a τ) ∧ ∀ k μ, a τ k μ ≤ 1

def automorphism_family_distance (m : ℕ) (a a' : bounded_measurable_function L) : ℝ := ∑ τ, weighted_integral_sum_additive_combinatorics_sieve m (a τ) (a' τ)

def automorphism_family_weight (m : ℕ) (a : bounded_measurable_function L) : ℝ := ∑ τ, single_weight_integral_sum m (a τ)

def energy_form (m : ℕ) (a a' : bounded_measurable_function L) : ℝ := automorphism_family_distance m a a + automorphism_family_distance m a' a' - 2 * automorphism_family_distance m a a'

def chain_and_tails_property (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (c : ℕ) (B : ℝ) (m : ℕ) (a : bounded_measurable_function L) : Prop :=
  1 ≤ m ∧ m ≤ sc.n ∧ ∃ g : Parameters, w.full_approximation_property_field_sieve_construction c sc g ∧ g.β * sc.T ≤ B ∧ bounded_measurable_function.is_pull_family g m a

def is_admissible_packing (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (m q : ℕ) : Prop :=
  sc.Y ^ m * sc.lo ≤ q ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

structure sieve_data_structure_spectral_character_approximation (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (c : ℕ) (B : ℝ) where
  sieve_map_definition : bounded_measurable_function L → (q : ℕ) → [NeZero q] → (product_finite_type → vec_mod_q w.D q) → w.W.M.F
  eqv : ∀ {m q : ℕ} [NeZero q] {a : bounded_measurable_function L}, chain_and_tails_property w sc c B m a → is_admissible_packing w sc m q → Eqv (sieve_map_definition a q)
  apply_satisfies : ∀ {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (X : product_finite_type → vec_mod_q w.D q), chain_and_tails_property w sc c B m a → is_admissible_packing w sc m q →
    uniform_random_variable X → is_nonpositive_on_special_set (sieve_map_definition a q X)
  fix : ∀ {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (X : product_finite_type → vec_mod_q w.D q), chain_and_tails_property w sc c B m a → is_admissible_packing w sc m q →
    uniform_random_variable X → stabilizer_of_coloring X (sieve_map_definition a q X)
  approx : ∀ {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (X : product_finite_type → vec_mod_q w.D q), chain_and_tails_property w sc c B m a → is_admissible_packing w sc m q →
    uniform_random_variable X → w.approximation_sequence (sieve_map_definition a q X) sc.G sc.G (sc.e / sc.T ^ 2)
  zero : ∀ (q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q w.D q), sieve_map_definition 0 q X = 0
  h_main_bound_8 : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, product_finite_type → vec_mod_q w.D (q i)) (κ : ν → ℝ≥0), (Fintype.card ν : ℝ) ≤ sc.T →
    (∀ i, chain_and_tails_property w sc c B m (a i)) → (∀ i, is_admissible_packing w sc m (q i)) → (∀ i, uniform_random_variable (X i)) → (∀ i, κ i ≤ 1) →
    w.good_reduction_element (sieve_parameter_context.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.twisted_module_map 1 (X i))
      (span_of_finset_pairwise Finset.univ fun i => κ i • sieve_map_definition (a i) (q i) (X i))

end spectral_character_approximation
