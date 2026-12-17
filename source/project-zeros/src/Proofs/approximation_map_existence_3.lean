module

public import Proofs.automorphism_energy
public import Proofs.galois_valuation_combining
public import Proofs.weighted_integral_sum_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.approximation_map_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}

theorem norm_unit_sum_eq_value {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u : Unit → X) :
    span_of_finset_pairwise Finset.univ u = u () := by
  simp only [span_of_finset_pairwise, Finset.univ_unique, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, op_zero_right]

theorem std_consequences {m : ℕ} {a : bounded_measurable_function L} (ha : chain_and_tails_property w sc c B m a) :
    w.supported_by_K_only ≤ sc.T ∧ w.tendsto_to_zero_transverse_tendsto sc.ω ∧ (sieve_parameter_context.depth sc m).n = m := by
  obtain ⟨h1, h2, g, hR, -, -⟩ := ha
  obtain ⟨-, -, h_height_bound_lin, supported_by_k_3⟩ := hR
  refine ⟨?_, h_height_bound_lin.omega_is_valid, sieve_parameter_context.depth_n_equals_m h1 h2⟩
  rcases le_or_gt w.supported_by_K_only 1 with h | h
  · linarith [sc.sc_T_lower_bound]
  · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans supported_by_k_3

theorem main_approximation_existence_approximation_map_existence_2 (R : sieve_data_structure_spectral_character_approximation w sc c B) {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (ha : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) :
    w.good_reduction_element (sieve_parameter_context.depth sc m) (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (fun _ => w.twisted_module_map 1 X) (R.sieve_map_definition a q X) := by
  have h := R.h_main_bound_8 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.sc_T_lower_bound]) (fun _ => ha) (fun _ => hq)
    (fun _ => hX) (fun _ => le_rfl)
  rw [norm_unit_sum_eq_value] at h
  simpa only [one_smul] using h

theorem exists_error_correction {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ m), w.evasion_condition_field_sieve_construction_2 P m (sc.τ / 4) E (fun _ => w.twisted_module_map 1 X) := by
  obtain ⟨h_case, hIn, -⟩ := std_consequences ha
  obtain ⟨-, -, g, ⟨⟨⟨-, term_dkpmwk⟩, ⟨-, -, h_bound_122, hlo, -⟩⟩, -, -, supported_by_k_3⟩, -, -⟩ := ha
  have hPs : P ∈ w.multiplicative_submultiplicative := hIn hP
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.sc_T_lower_bound
  have hτ := sc.tau_positive_2
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_beta_t_le_lo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ beta_in_t (by omega)).trans hlo
  have h_lo_nonneg_2 : 0 < sc.lo := by linarith
  have log_height_nonneg : 0 ≤ sc.Y := hP0.trans h_diag
  have p_eq_maximal_ideal : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_diag m
  have h_pow_bound_8 : ((P : ℕ) ^ m : ℕ) ≤ q := by
    have h1 : (P : ℝ) ^ m ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have h_lo_le_one : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg log_height_nonneg m]
      linarith [hq.1]
    exact_mod_cast h1
  have hUX : uniform_random_variable fun o (_ : Unit) => X o := by
    let e : vec_mod_q w.D q ≃ (Unit → vec_mod_q w.D q) :=
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hX e
  obtain ⟨E, trunc_error_bound, h_trunc_error_bound⟩ := w.existence_of_modular_bound (ν := Unit) hPs m (q := fun _ => q) q h_pow_bound_8 (fun _ => le_rfl)
    (fun _ => X) hUX
  refine ⟨E, trunc_error_bound, fun α τ' => (h_trunc_error_bound α τ').trans ?_⟩
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have four_le_pow_d : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.supported_by_K_only 25 with h | h
    · linarith
    · have h2 : w.supported_by_K_only ^ 2 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_interp_bound : sc.Y ^ m * sc.lo ≤ q := hq.1
  push_cast
  rw [div_le_iff₀ zero_character_bounded_denominator]
  have h_witt_vector : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right term_dkpmwk (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have v_le_bound_expr : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have pow_nonneg_y : 0 ≤ sc.Y ^ m := pow_nonneg log_height_nonneg m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left p_eq_maximal_ideal (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * q := mul_le_mul_of_nonneg_left h_interp_bound (by linarith)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.approximation_map_existence
