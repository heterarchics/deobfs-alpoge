module
public import Proofs.sieve_construction
public import Proofs.diophantine_approximation_stability
public import Proofs.modular_measure_approximation
public import Proofs.row_operation_congruence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exceptional_set_measure_bound : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ (F : E.construction_parameters_structure) (j : Fin F.M),
    probability_x (fun o => E.w.twisted_module_map 1 (reindex_2 F j) o ≠ E.w.twisted_module_map 1 F.X o + (1 : 𝓞 L) * E.w.twisted_module_map 1 (F.is_bounded_element_bounded_integer_matrix_constructions j) o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE F j => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have one_le_upsilon_2 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have zero_character_bounded_denominator : 0 < F.q := Nat.pos_of_ne_zero (NeZero.ne _)
  have q1_le_q_2 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have q_one_times_upsilon_le_q : F.q₁ * E.Υ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_mul_le_self _ _
  have himp : ∀ o, E.w.twisted_module_map 1 (reindex_2 F j) o ≠ E.w.twisted_module_map 1 F.X o + (1 : 𝓞 L) * E.w.twisted_module_map 1 (F.is_bounded_element_bounded_integer_matrix_constructions j) o →
      ∃ d ∈ (Finset.univ : Finset E.w.D), F.q - F.q₁ ≤ (F.X o d).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have boolean_component_weight : ∀ d, (reindex_2 F j o d).val = (F.X o d).val + (F.is_bounded_element_bounded_integer_matrix_constructions j o d).val := by
      intro d
      have h1 := hno d (Finset.mem_univ _)
      have h2 := ZMod.val_lt (F.is_bounded_element_bounded_integer_matrix_constructions j o d)
      simp only [reindex_2, main_structure_spectral_character_approximation.add_mod_q]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (F.is_bounded_element_bounded_integer_matrix_constructions j o d).val < F.q),
        Nat.mod_eq_of_lt (by omega)]
    simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O, boolean_component_weight, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds himp).trans ?_
  refine (additive_combinatorics_sieve.Field.row_op_cone_bound.outer_measure_subadditivity_2 _ _).trans ?_
  have hUX : uniform_random_variable F.X := indep_fst (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) F.unit_interval_measure
  have hd : ∀ d, probability_x (fun o => F.q - F.q₁ ≤ (F.X o d).val) ≤ ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) := by
    intro d
    have h_deriv_continuous : uniform_random_variable (fun o => F.X o d) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod F.q) d) :=
        fun y => ⟨fun _ => y, rfl⟩
      exact uniform_random_variable.comp hUX (surjective_add_hom_is_measurable _ hs)
    have := additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.val_lower_bound_measure h_deriv_continuous (F.q - F.q₁)
    rwa [Nat.sub_sub_self q1_le_q_2] at this
  refine (Finset.sum_le_sum fun d _ => hd d).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.beta_T_bounds.1
  obtain ⟨-, -, h_bound_122, term_rcuemq, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hcR
  have h_ball_bound_3 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_bound_122
  have corollary_Q : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) term_rcuemq
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    simp only [main_structure_spectral_character_approximation.Υ, Nat.cast_pow]
    exact this
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.lower_bound_on_M
    have house_pow_le_pow_house := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have one_point_weighted_sum_probabilistic_independence_bounds : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have q_ne_zero_4 : (0 : ℝ) < (F.q : ℝ) := by exact_mod_cast zero_character_bounded_denominator
  have h_sq_le_fourth_2 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast one_le_upsilon_2
  have h_b_in_t1 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_bound_plus_kappa : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hlo 2).trans hY
  have h_ratio_in_oval : ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) ≤ 1 / (E.g.β * E.sc.T) ^ 2 := by
    rw [div_le_div_iff₀ q_ne_zero_4 (by positivity)]
    have h1 : ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) ≤ (F.q : ℝ) := by exact_mod_cast q_one_times_upsilon_le_q
    have h2 : ((F.q₁ : ℕ) : ℝ) * (E.g.β * E.sc.T) ^ 2 ≤ ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) :=
      mul_le_mul_of_nonneg_left h_bound_plus_kappa (Nat.cast_nonneg _)
    linarith
  have alg_indep_result : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ corollary_Q.le
    rwa [inv_mul_cancel₀ corollary_Q.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ))
      ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 2) :=
        mul_le_mul hD h_ratio_in_oval (by positivity) (by linarith)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have g_nonzero_tau : 0 < E.sc.τ := by nlinarith
        have h3 : E.sc.τ * (E.g.β * E.sc.T) ^ 2 = (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by ring
        rw [h3]
        have h4 : E.g.β * E.sc.T * E.sc.T ≤ (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by
          have := mul_le_mul_of_nonneg_right alg_indep_result (by positivity : (0 : ℝ) ≤ E.g.β * E.sc.T * E.sc.T)
          nlinarith
        nlinarith

end spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve

end
