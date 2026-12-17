module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.sieve_difference_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem multilinear_component_sum (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i f : ℕ) (X : product_finite_type → vec_mod_q E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁)) → i + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup → f ≤ r →
      is_admissible_packing E.w E.sc m q → E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
      E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ i f)) q X) (E.S.base_point (E.weighted_sum_motive σ r X)) -
          (Real.sqrt E.N₁)⁻¹ * norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ i f)) q X) * norm_from_origin (E.weighted_sum_motive σ r X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ i f)) q X)
          (E.S.base_point (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.single_pair_truncation σ r (E.galois_action_shift (τ, i)))) q X)) := by
  intro k
  obtain ⟨c, hc⟩ := sieve_lower_bound_main_term hH k
  refine ⟨c, ?_⟩
  intro E hE m r q _ σ τ i f X h1 hr witt_map_eq hmn hσ h_sigma_2 h_sigma_exists hst h_intro_cond hi hf hadm depth_bound_hypothesis hq hX
  have lo_sq_bound : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have upsilon_le_q : E.Υ ≤ q :=
    calc E.Υ ≤ E.Υ ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ E.P ^ (2 * r) * E.Υ ^ 4 := Nat.le_mul_of_pos_left _ (pow_pos E.p.1.P.prop.pos _)
      _ ≤ q := depth_bound_hypothesis.2.1
  haveI : NeZero (q / E.Υ) := ⟨(Nat.div_pos upsilon_le_q lo_sq_bound).ne'⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  set x : ℝ := E.Z ^ (2 * k + 20) with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by linarith)
  obtain ⟨is_bounded_element_bounded_integer_matrix_constructions, hXs⟩ := exists_independent_extension_diophantine_approximation_main_10 (q₁ := q / E.Υ) X hX ⌈x⌉₊
  have hM1 : 1 ≤ ⌈x⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have place_log_norm_bound : (⌈x⌉₊ : ℝ) ≤ E.Z ^ (2 * k + 21) := by
    have h_coeff_eq_5 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    have h2 : E.Z ^ (2 * k + 21) = x * E.Z := by rw [hx, pow_succ]
    rw [h2]
    nlinarith
  let F : E.construction_parameters_structure :=
    { m := m, r := r, q := q, q₁ := q / E.Υ, M := ⌈x⌉₊, σ := σ, τ := τ, i := i, f := f, X := X, is_bounded_element_bounded_integer_matrix_constructions := is_bounded_element_bounded_integer_matrix_constructions,
      q₁_eq := rfl, one_le_m_plus_one := hM1, m_ge_one := h1, r_le := hr, m_le_z := witt_map_eq, m_le_n := hmn,
      sigma_antitone := hσ, filtration_bound := h_sigma_2, flow_inv_invariant := h_sigma_exists, sigma_gap_bound := hst, sigma_decay_bound := h_intro_cond, relfinrank_bounded_by_prime := hi, f_eval_valuation_le_one := hf,
      adm := hadm, side := depth_bound_hypothesis, q_satisfies_weight_condition := hq, unit_interval_measure := hXs }
  exact hc E hE F (Nat.le_ceil x) place_log_norm_bound

end spectral_character_approximation.main_structure_spectral_character_approximation

end
