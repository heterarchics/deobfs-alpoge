module
public import Proofs.sequence_bounds_monotone
public import Proofs.matrix_sieve_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.error_bound_vanishing_sequences
open additive_combinatorics_sieve.langlands_T_sequence_bounds

variable {e : ℝ} {n : ℕ}

section h_section_78

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}

theorem measurable_T_component (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.T e (A μ) (P μ) (W μ) i := by
  induction i with
  | zero =>
    simp only [langlands_T_sequence_bounds.T, langlands_T_sequence_bounds.min_half_one_minus_al_plus_w]
    exact (measurable_const.min ((measurable_const.sub hA).add hP)).min
      (((hW 0).add_const _).sub_const _)
  | succ i ih =>
    simp only [langlands_T_sequence_bounds.T]
    exact measurable_const.max ((ih.min (((hW _).add_const _).sub_const _)).min
      (((ih.add (hW i)).add (hW _)).sub_const _))

theorem measurable_component_error_bound_vanishing_sequences_2 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.entropy_bound_function e (A μ) (P μ) (W μ) i := by
  have hT : Measurable fun μ => langlands_T_sequence_bounds.T e (A μ) (P μ) (W μ) i := measurable_T_component hA hP hW i
  unfold langlands_T_sequence_bounds.entropy_bound_function
  exact Measurable.ite (measurableSet_lt (hA.sub hP) hT) hT (hT.min hP)

theorem measurable_q_component (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.q e (A μ) (P μ) (W μ) n i := by
  unfold langlands_T_sequence_bounds.q
  exact (measurable_component_error_bound_vanishing_sequences_2 hA hP hW i).add
    (Finset.measurable_sum _ fun l _ => (measurable_T_component hA hP hW l).add (measurable_component_error_bound_vanishing_sequences_2 hA hP hW l))

theorem measurable_p_component (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.p e (A μ) (P μ) (W μ) n i := by
  unfold langlands_T_sequence_bounds.p langlands_T_sequence_bounds.delta_i
  exact (measurable_q_component hA hP hW i).add ((measurable_T_component hA hP hW i).sub (measurable_component_error_bound_vanishing_sequences_2 hA hP hW i))

theorem measurable_a_prime_component (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.a' e (A μ) (P μ) (W μ) n i := by
  unfold langlands_T_sequence_bounds.a'
  exact ((hW i).add_const 1).add (measurable_q_component hA hP hW i)

theorem measurable_c_prime_component (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.c' e (A μ) (P μ) (W μ) n i := by
  unfold langlands_T_sequence_bounds.c'
  exact (hW i).add (measurable_p_component hA hP hW i)

theorem measurable_component_error_bound_vanishing_sequences_3 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.left_endpoint e (A μ) (P μ) (W μ) n i := by
  cases i with
  | zero =>
    simp only [langlands_T_sequence_bounds.left_endpoint]
    exact measurable_a_prime_component hA hP hW 0
  | succ i =>
    simp only [langlands_T_sequence_bounds.left_endpoint, langlands_T_sequence_bounds.step_mean]
    exact (measurable_a_prime_component hA hP hW _).min (((measurable_a_prime_component hA hP hW _).add (measurable_c_prime_component hA hP hW i)).div_const 2)

theorem measurable_component_error_bound_vanishing_sequences_4 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.max_of_equivariance_maps e (A μ) (P μ) (W μ) n i := by
  unfold langlands_T_sequence_bounds.max_of_equivariance_maps langlands_T_sequence_bounds.step_mean
  exact (measurable_c_prime_component hA hP hW i).max (((measurable_a_prime_component hA hP hW _).add (measurable_c_prime_component hA hP hW i)).div_const 2)

theorem measurable_component_error_bound_vanishing_sequences_5 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (A μ) (P μ) (W μ) i := by
  unfold langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.scaled_error_bound_gamma iterate_step_gap_bounds.fin_pred langlands_T_sequence_bounds.indicator_nnreal_module_map_teichmuller
  exact (((((Measurable.ite (MeasurableSet.const (i = 0))
    ((hW 0).add ((((hA.const_mul 2).sub_const 1).sub (hP.const_mul 2)).max measurable_const))
    (hW (i - 1))).add (hW i)).div_const 2).sub_const e).max measurable_const)

theorem measurable_component_error_bound_vanishing_sequences_6 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.combined_left_adjustment e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (A μ) (P μ) (W μ) i := measurable_component_error_bound_vanishing_sequences_5 hA hP hW i
  unfold langlands_T_sequence_bounds.combined_left_adjustment
  exact ((measurable_p_component hA hP hW i).add hb).add (measurable_component_error_bound_vanishing_sequences_2 hA hP hW i)

theorem measurable_component_error_bound_vanishing_sequences_7 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => langlands_T_sequence_bounds.combined_right_adjustment e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e (W μ) i := by
    unfold langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.error_bound_no_gamma
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const
  unfold langlands_T_sequence_bounds.combined_right_adjustment
  exact ((measurable_q_component hA hP hW i).add hb).sub (measurable_component_error_bound_vanishing_sequences_2 hA hP hW i)

end h_section_78

end additive_combinatorics_sieve.error_bound_vanishing_sequences
