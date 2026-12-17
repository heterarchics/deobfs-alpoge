module

public import Proofs.sieve_construction
public import Proofs.index_restriction_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.approximation_log_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_section_20

private theorem sum_eval_eq_sum_of_evals (E : main_structure_spectral_character_approximation L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (span_of_finset_pairwise s u).step_mean = ∑ i ∈ s, (u i).step_mean := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).step_mean = (l.map step_function_structure_entropy_decomposition_determinant.step_mean).sum := by
    intro l
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih]
  unfold span_of_finset_pairwise
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

private theorem ramified_vanishing (E : main_structure_spectral_character_approximation L) {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} {X : product_finite_type → vec_mod_q E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : bounded_measurable_function.is_pull_family E.g m a) (hq : is_admissible_packing E.w E.sc m q) (hX : uniform_random_variable X) :
    (E.ℛ.sieve_map_definition a q X).step_mean = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

private theorem sc_Y_nonneg_ramified_vanishing_bounds (E : main_structure_spectral_character_approximation L) : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (Nat.cast_nonneg _).trans (E.sc.scaled_component_has P hP).2

private theorem field_extension_ramified_vanishing_bounds (E : main_structure_spectral_character_approximation L) (F : E.construction_parameters_structure) : is_admissible_packing E.w E.sc F.m F.q₁ := by
  obtain ⟨hA1, hA2⟩ := F.adm
  obtain ⟨hS1, -, -⟩ := F.side
  have h_q1_ge_one : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_q1_le_q_2 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  refine ⟨?_, ?_⟩
  · have one_le_upsilon_2 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    rcases Nat.lt_or_ge E.Υ 2 with lo_sq_bound | lo_sq_bound
    · have h1 : E.Υ = 1 := by omega
      rw [F.q₁_eq, h1, Nat.div_one]
      exact hA1
    · have upsilon_sq_pos : (2 : ℝ) ≤ E.Υ := by exact_mod_cast lo_sq_bound
      have ht : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (sc_Y_nonneg_ramified_vanishing_bounds E) _
      have hlo : E.sc.lo ≤ (E.Υ : ℝ) :=   by
        rcases le_or_gt E.sc.lo 1 with    h | h
        · exact h.trans (by linarith)
        · have h2 : E.sc.lo ≤ E.sc.lo     ^ 2 := by nlinarith
          refine h2.trans (le_of_eq_of_le rfl ?_)
          have h3 := E.sc_lo_sq_bound
          have h4 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) :     ℝ) ^ E.υ := by
            simp only [main_structure_spectral_character_approximation.Υ, main_structure_spectral_character_approximation.P,         Nat.cast_pow]
          rw [h4]
          exact h3
      have log_height_division_bound : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        have h1 := Nat.lt_div_mul_add     (a := F.q) (b := E.Υ) (by omega)
        rw [← F.q₁_eq] at h1
        have h2 : ((F.q : ℕ) : ℝ) < ((F.q₁ * E.Υ + E.Υ : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have log_bound_8 : E.sc.Y ^ F.m * (E.Υ  : ℝ) ≤ F.q₁ := by
        rcases le_or_gt (E.sc.Y ^ F.m     * (E.Υ : ℝ)) 1 with h | h
        · exact h.trans h_q1_ge_one
        · have h4 : E.sc.Y ^ F.m * (E.Υ   : ℝ) ^ 4 =
              (E.sc.Y ^ F.m * (E.Υ : ℝ))  * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) := by ring
          have h5 : (E.sc.Y ^ F.m * (E.Υ  : ℝ)) * (E.Υ : ℝ) ^ 2 < (F.q₁ : ℝ) + 1 := by
            have reduction_coordinate_height_dichotomy : (E.sc.Y ^ F.m * (E.Υ : ℝ)) * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
              rw [← h4]
              exact lt_of_le_of_lt hS1    log_height_division_bound
            exact lt_of_mul_lt_mul_right  reduction_coordinate_height_dichotomy (by linarith)
          nlinarith
      calc E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) := mul_le_mul_of_nonneg_left hlo ht
        _ ≤ F.q₁ := log_bound_8
  · refine le_trans ?_ hA2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast h_q1_le_q_2)) (Nat.cast_nonneg _)

end h_section_20

theorem exists_uniform_vanishing_bound : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, F.Y_sum_component.step_mean = 0 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hon : bounded_measurable_function.is_pull_family E.g F.m F.y := by
    refine approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E fun τ j => ?_
    unfold single_embedding_indicator
    split_ifs
    · exact F.f_eval_valuation_le_one.trans F.r_le
    · exact Nat.zero_le _
  have hXs : ∀ k, uniform_random_variable (F.is_bounded_element_bounded_integer_matrix_constructions k) :=
    (indep_pi_iff.1 (independent_family_measure.pair_independent_snd F.unit_interval_measure)).1
  show (span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)).step_mean = 0
  rw [sum_eval_eq_sum_of_evals E]
  exact Finset.sum_eq_zero fun k _ => ramified_vanishing E F.m_ge_one F.m_le_n hon (field_extension_ramified_vanishing_bounds E F) (hXs k)

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.approximation_log_bound

end
