module

public import Proofs.weighted_sum_truncation
public import Proofs.norm_recurrence_modular_split

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_implies_exp_bound {x B : ℝ} (h : Real.log x ≤ B) : |x| ≤ Real.exp B := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (Real.exp_pos B).le
  · rw [← Real.exp_log_eq_abs hx]
    exact Real.exp_le_exp.mpr h

theorem div_rounding_bounds (q d : ℕ) (hd : 0 < d) : q ≤ d * (q / d + 1) ∧ d * (q / d + 1) ≤ q + d := by
  have h1 := Nat.div_add_mod q d
  have h2 := Nat.mod_lt q hd
  rw [mul_add, mul_one]
  generalize d * (q / d) = t at h1 ⊢
  generalize q % d = s at h1 h2
  omega

theorem exists_power_between (u Ω P : ℕ) (hP : 1 < P) (sym_implies : 1 ≤ Ω) (h_preimage_mem_2 : Ω ≤ u) :
    ∃ a : ℕ, u ≤ Ω * P ^ a ∧ Ω * P ^ a ≤ P * u := by
  have hex : ∃ a : ℕ, u ≤ Ω * P ^ a :=
    ⟨u, (Nat.lt_pow_self hP : u < P ^ u).le.trans (le_mul_of_one_le_left (Nat.zero_le _) sym_implies)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    exact h_preimage_mem_2.trans (le_mul_of_one_le_left (Nat.zero_le _) hP.le)
  · have exists_orthogonal_nilpotent_element : ¬ u ≤ Ω * P ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    have hs : Nat.find hex = Nat.find hex - 1 + 1 := by omega
    rw [hs, pow_succ, ← mul_assoc, mul_comm P u]
    exact Nat.mul_le_mul_right P (not_le.mp exists_orthogonal_nilpotent_element).le

set_option maxHeartbeats 800000 in
theorem main_sieve_construction_sieve_construction : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m m' r q : ℕ), 1 ≤ m → m ≤ m' → 1 ≤ r → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n →
      is_admissible_packing E.w E.sc m q → E.good_norm_condition m r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) →
      ∃ S : parameter_structure_modular_frame_parameters, S.P = E.P ∧ S.υ = E.υ ∧ S.r = r ∧ q ≤ S.Ω ∧ (S.Ω : ℝ) - q ≤ (E.P : ℝ) ^ r ∧
        is_admissible_packing E.w E.sc m (S.N 0) ∧ is_admissible_packing E.w E.sc m S.Ω ∧ (∀ j ≤ r, is_admissible_packing E.w E.sc m' (S.N j)) ∧
        is_admissible_packing E.w E.sc m' S.frame_determinant_bounded ∧ (∀ j ≤ r, E.good_norm_condition m r (S.N j)) ∧ E.good_norm_condition m r S.Ω ∧ E.Υ * S.frame_determinant_bounded ≤ S.N r ∧
        E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.frame_determinant_bounded ∧ E.Υ * S.Ω ≤ S.frame_determinant_bounded ∧ S.N 0 * E.Υ ≤ E.top ∧
        (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2) := by
  refine ⟨7, ?_⟩
  intro E hE m m' r q hm hmm' hr h_intro_32 witt_map_eq hmn h_sieve_bound_4 h_domain hqX
  obtain ⟨hS1, hS2, -⟩ := h_domain
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have hq_inv : 0 < E.P := by omega
  have hP1 : 1 < E.P := by omega
  have h_five_le_e_p : (5 : ℝ) ≤ E.P := by exact_mod_cast lam_pow_bound
  have e_p_gt_one : (1 : ℝ) < E.P := by linarith
  have pow_pos_e : (0 : ℝ) < E.P := by linarith
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith
  have h_transform_inv_cancel : 2 * E.Z ≤ E.Z ^ 2 := by nlinarith
  have h_upsilon_pos : 0 < E.Υ := pow_pos hq_inv _
  have one_le_upsilon_2 : 1 ≤ E.Υ := h_upsilon_pos
  have h_sc_lo_sq : (E.Υ : ℝ) = (E.P : ℝ) ^ E.υ := by simp [main_structure_spectral_character_approximation.Υ]
  have one_le_upsilon : (1 : ℝ) ≤ E.Υ := by exact_mod_cast one_le_upsilon_2
  have h_one_le_annihilator : 1 ≤ E.P ^ r := Nat.one_le_pow _ _ hq_inv
  have prime_pow_le_q : E.P ^ r ≤ q := le_trans (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ h_upsilon_pos)) hS2
  have integral_valued_implies_bounded_denominator : 1 ≤ q := h_one_le_annihilator.trans prime_pow_le_q
  set K : ℕ := ⌈E.Z ^ 2⌉₊ with h_k_def_2
  have proper_subgroup_bound : E.Z ^ 2 ≤ K := Nat.le_ceil _
  have hKr : (K : ℝ) ≤ E.Z ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have evaluation_property : Real.sqrt E.Z ≤ E.Z := by
    calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = E.Z := Real.sqrt_sq h_z_nonneg
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hB : Real.exp (E.Z ^ 2) ≤ (E.P : ℝ) ^ K := by
    calc Real.exp (E.Z ^ 2) ≤ Real.exp (K : ℝ) := Real.exp_le_exp.mpr proper_subgroup_bound
      _ = Real.exp 1 ^ K := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (E.P : ℝ) ^ K :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) K
  have h_choose_property : (q : ℝ) ≤ Real.exp (E.Z ^ 2) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg q) one_le_upsilon).trans hqX
  have h_q_eval_y_in_k : q ≤ E.P ^ K := by
    have h : (q : ℝ) ≤ (E.P : ℝ) ^ K := h_choose_property.trans hB
    exact_mod_cast h
  have h_y_b : |E.sc.Y| ^ m' ≤ Real.exp (E.Z ^ 2) := by
    calc |E.sc.Y| ^ m' ≤ Real.exp (Real.sqrt E.Z) ^ m' :=
          pow_le_pow_left₀ (abs_nonneg _) (log_le_implies_exp_bound E.h_log_bound_2) _
      _ = Real.exp (m' * Real.sqrt E.Z) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by
          rw [sq]; exact mul_le_mul witt_map_eq evaluation_property hs0 h_z_nonneg)
  have hlo : |E.sc.lo| ≤ Real.exp (Real.sqrt E.Z) := log_le_implies_exp_bound E.log_bound_sqrt
  have ratio_eq_first_third : E.υ ≤ K + 1 := by
    have h_beta_sq_le_lo : E.sc.lo ^ 2 ≤ Real.exp (E.Z ^ 2) := by
      calc E.sc.lo ^ 2 = |E.sc.lo| * |E.sc.lo| := by rw [← sq_abs, sq]
        _ ≤ Real.exp (Real.sqrt E.Z) * Real.exp (Real.sqrt E.Z) :=
          mul_le_mul hlo hlo (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (Real.sqrt E.Z + Real.sqrt E.Z) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h1 : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) ^ (K + 1) := by
      calc (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.h_pow_le_mul_lo_sq
        _ ≤ E.P * (E.P : ℝ) ^ K := by gcongr; exact h_beta_sq_le_lo.trans hB
        _ = (E.P : ℝ) ^ (K + 1) := by ring
    exact (pow_le_pow_iff_right₀ e_p_gt_one).mp h1
  have h_all_in_k1 : r ≤ K := by
    have h : (r : ℝ) ≤ K := by
      have : (r : ℝ) ≤ m' := by exact_mod_cast h_intro_32
      linarith
    exact_mod_cast h
  have lo_le_upsilon : |E.sc.lo| ≤ E.Υ := by
    have h2 : E.sc.lo ^ 2 ≤ E.Υ := by rw [h_sc_lo_sq]; exact E.sc_lo_sq_bound
    rcases le_or_gt |E.sc.lo| 1 with h | h
    · linarith
    · calc |E.sc.lo| ≤ |E.sc.lo| ^ 2 := le_self_pow₀ h.le two_ne_zero
        _ = E.sc.lo ^ 2 := sq_abs _
        _ ≤ E.Υ := h2
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = q / E.P ^ r + 1 := ⟨_, rfl⟩
  have h_ne_zero_3 : 0 < w := by rw [hw]; exact Nat.succ_pos _
  obtain ⟨h_mem_omega_2, h_aeval_zero_3⟩ := div_rounding_bounds q (E.P ^ r) (by omega)
  rw [← hw] at h_mem_omega_2 h_aeval_zero_3
  obtain ⟨Ω, sym_implies⟩ : ∃ Ω : ℕ, Ω = E.P ^ r * w := ⟨_, rfl⟩
  rw [← sym_implies] at h_mem_omega_2 h_aeval_zero_3
  have omega_le_two_q : Ω ≤ 2 * q := by omega
  have witt_map_in_graded_ideal : 1 ≤ Ω := integral_valued_implies_bounded_denominator.trans h_mem_omega_2
  have h_omega_bound : Ω ≤ E.P ^ (K + 1) := by
    calc Ω ≤ 2 * q := omega_le_two_q
      _ ≤ E.P * E.P ^ K := Nat.mul_le_mul (by omega) h_q_eval_y_in_k
      _ = E.P ^ (K + 1) := by ring
  have power_upper_bound : E.Υ ≤ E.P ^ (K + 1) := Nat.pow_le_pow_right hq_inv ratio_eq_first_third
  obtain ⟨frame_determinant_bounded, h_param_bound_7⟩ : ∃ frame_determinant_bounded : ℕ,
      frame_determinant_bounded = ⌈max (|E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) ((E.Υ : ℝ) * Ω)⌉₊ := ⟨_, rfl⟩
  have frame_determinant_bound : |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ frame_determinant_bounded :=
    h_param_bound_7 ▸ (le_max_left _ _).trans (Nat.le_ceil _)
  have upsilon_omega_bound : (E.Υ : ℝ) * Ω ≤ frame_determinant_bounded := h_param_bound_7 ▸ (le_max_right _ _).trans (Nat.le_ceil _)
  have h_determinant_bound : E.Υ * Ω ≤ frame_determinant_bounded := by exact_mod_cast upsilon_omega_bound
  have abs_norm_ge_one : 1 ≤ frame_determinant_bounded := le_trans (Nat.mul_le_mul one_le_upsilon_2 witt_map_in_graded_ideal) h_determinant_bound
  have h_frame_det_bound : frame_determinant_bounded ≤ E.P ^ (4 * K + 2) := by
    rw [h_param_bound_7, Nat.ceil_le]
    have h_pow_le_pow_32 : (E.P : ℝ) ^ r ≤ (E.P : ℝ) ^ K := pow_le_pow_right₀ e_p_gt_one.le h_all_in_k1
    have h_upper_bound_3 : (E.Υ : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast power_upper_bound
    have omega_le_e_pow : (Ω : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast h_omega_bound
    push_cast
    apply max_le
    · calc |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
          ≤ (E.P : ℝ) ^ K * (E.P : ℝ) ^ K * ((E.P : ℝ) ^ (K + 1)) ^ 2 := by
            gcongr
            exact h_y_b.trans hB
        _ = (E.P : ℝ) ^ (4 * K + 2) := by ring
    · calc (E.Υ : ℝ) * Ω ≤ (E.P : ℝ) ^ (K + 1) * (E.P : ℝ) ^ (K + 1) := by gcongr
        _ = (E.P : ℝ) ^ (2 * K + 2) := by ring
        _ ≤ (E.P : ℝ) ^ (4 * K + 2) := pow_le_pow_right₀ e_p_gt_one.le (by omega)
  obtain ⟨a, h_power_in_interval_2, h_power_in_interval⟩ := exists_power_between (E.Υ * frame_determinant_bounded) Ω E.P hP1 witt_map_in_graded_ideal
    ((le_mul_of_one_le_left (Nat.zero_le _) one_le_upsilon_2).trans (h_determinant_bound.trans (le_mul_of_one_le_left (Nat.zero_le _) one_le_upsilon_2)))
  let S : parameter_structure_modular_frame_parameters := ⟨E.P, w, E.υ, a, r, frame_determinant_bounded, by omega, h_ne_zero_3, hr, abs_norm_ge_one⟩
  have h_mem_omega : S.Ω = Ω := by rw [sym_implies]; rfl
  have h_witness_52 : ∀ j, S.N j = Ω * E.P ^ (a + (r - j) * (E.υ + 1)) := fun j => by rw [← h_mem_omega]; rfl
  have h_frame_det_eq : S.frame_determinant_bounded = frame_determinant_bounded := rfl
  have main_result_component : K ^ 2 + 8 * K + 5 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : ((K ^ 2 + 8 * K + 5 : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      have h1 : (K : ℝ) ^ 2 ≤ (E.Z ^ 2 + 1) ^ 2 := pow_le_pow_left₀ hK0 hKr 2
      have hy : (1 : ℝ) ≤ E.Z ^ 2 := by linarith
      have h_eval_pair : E.Z ^ 2 ≤ (E.Z ^ 2) ^ 2 := le_self_pow₀ hy two_ne_zero
      have h5 : (E.Z ^ 2) ^ 2 * 100 ≤ E.Z ^ 5 := by
        have : E.Z ^ 5 = (E.Z ^ 2) ^ 2 * E.Z := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds (by positivity)
      linarith
    exact_mod_cast h.trans (Nat.le_ceil _)
  have h_ideal_bound : S.N 0 * E.Υ ≤ E.top := by
    have exp_nilpotent_intertiner : r * (E.υ + 1) ≤ K * (K + 2) := Nat.mul_le_mul h_all_in_k1 (by omega)
    rw [h_witness_52]
    calc Ω * E.P ^ (a + (r - 0) * (E.υ + 1)) * E.Υ
        = Ω * E.P ^ a * E.P ^ (r * (E.υ + 1)) * E.Υ := by rw [Nat.sub_zero, pow_add]; ring
      _ ≤ E.P * (E.Υ * frame_determinant_bounded) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h_power_in_interval (Nat.pow_le_pow_right hq_inv exp_nilpotent_intertiner)) power_upper_bound
      _ ≤ E.P * (E.P ^ (K + 1) * E.P ^ (4 * K + 2)) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) := by
          gcongr
      _ = E.P ^ (K ^ 2 + 8 * K + 5) := by ring
      _ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := Nat.pow_le_pow_right hq_inv main_result_component
  have level_bound : ∀ j, S.N j ≤ S.N 0 := fun j => by
    rw [h_witness_52, h_witness_52]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right hq_inv
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have s_n_minimal : ∀ j, S.N r ≤ S.N j := fun j => by
    rw [h_witness_52, h_witness_52]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right hq_inv
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have h_omega_le_sn : ∀ j, Ω ≤ S.N j := fun j => by
    rw [h_witness_52]; exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hq_inv)
  have h_card_le_top : S.N 0 ≤ E.top := (le_mul_of_one_le_right (Nat.zero_le _) one_le_upsilon_2).trans h_ideal_bound
  have term_cyqaoq : E.Υ * frame_determinant_bounded ≤ S.N r := by
    rw [h_witness_52, Nat.sub_self, zero_mul, add_zero]; exact h_power_in_interval_2
  have nonvanishing_log_representation : ∀ N : ℕ, 1 ≤ N → N ≤ E.top → (Fintype.card E.w.D : ℝ) * Real.log N ≤ E.sc.T := by
    intro N hN1 aeval_cone_gen_resultant
    have h_one_le_n_2 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have n_le_p_pow_z : (N : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
      have : N ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := aeval_cone_gen_resultant
      exact_mod_cast this
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have log_witness_bound : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos pow_pos_e _) E.pow_le
    have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h_root_in_subfield : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log E.P :=
      mul_nonneg moller_character_formula (Real.log_nonneg e_p_gt_one.le)
    have hu : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
    calc (Fintype.card E.w.D : ℝ) * Real.log N
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) n_le_p_pow_z) moller_character_formula
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by
          rw [Real.log_pow]; ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le (log_witness_bound.trans h_log_bound_166) h_root_in_subfield (by positivity)
      _ ≤ E.Z ^ 7 := by
          linarith [mul_nonneg (mul_nonneg h_z_nonneg (by linarith : (0 : ℝ) ≤ E.Z ^ 5)) (by linarith : (0 : ℝ) ≤ E.Z - 2),
            le_mul_of_one_le_right h_z_nonneg hu]
      _ ≤ E.sc.T := hE.2.1
  have h_frame_bound : frame_determinant_bounded ≤ E.top :=
    (le_mul_of_one_le_left (Nat.zero_le _) one_le_upsilon_2).trans (term_cyqaoq.trans ((s_n_minimal 0).trans h_card_le_top))
  have of_target_result : E.sc.Y ^ m' * E.sc.lo ≤ frame_determinant_bounded := by
    have log_height_nonneg : 0 ≤ |E.sc.Y| ^ m' := pow_nonneg (abs_nonneg _) _
    have h_one_le_prod_3 : (1 : ℝ) ≤ (E.P : ℝ) ^ r * E.Υ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ e_p_gt_one.le) one_le_upsilon
    calc E.sc.Y ^ m' * E.sc.lo ≤ |E.sc.Y ^ m' * E.sc.lo| := le_abs_self _
      _ = |E.sc.Y| ^ m' * |E.sc.lo| := by rw [abs_mul, abs_pow]
      _ ≤ |E.sc.Y| ^ m' * E.Υ := mul_le_mul_of_nonneg_left lo_le_upsilon log_height_nonneg
      _ ≤ |E.sc.Y| ^ m' * E.Υ * ((E.P : ℝ) ^ r * E.Υ) :=
          le_mul_of_one_le_right (mul_nonneg log_height_nonneg (by positivity)) h_one_le_prod_3
      _ = |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ frame_determinant_bounded := frame_determinant_bound
  have h_aux_height_3 : ∀ N : ℕ, q ≤ N → N ≤ S.N 0 → E.good_norm_condition m r N := fun N h1 h2 =>
    And.intro (hS1.trans (by exact_mod_cast h1)) (And.intro (hS2.trans h1)
      (Or.inl ((Nat.mul_le_mul_right _ h2).trans h_ideal_bound)))
  refine ⟨S, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h_ideal_bound, ?_⟩
  · rw [h_mem_omega]; exact h_mem_omega_2
  · rw [h_mem_omega]
    have : (Ω : ℝ) ≤ q + (E.P ^ r : ℕ) := by exact_mod_cast h_aeval_zero_3
    push_cast at this
    linarith
  · exact And.intro (h_sieve_bound_4.1.trans (by exact_mod_cast h_mem_omega_2.trans (h_omega_le_sn 0)))
      (nonvanishing_log_representation _ (integral_valued_implies_bounded_denominator.trans (h_mem_omega_2.trans (h_omega_le_sn 0))) h_card_le_top)
  · rw [h_mem_omega]
    exact And.intro (h_sieve_bound_4.1.trans (by exact_mod_cast h_mem_omega_2))
      (nonvanishing_log_representation _ witt_map_in_graded_ideal ((h_omega_le_sn 0).trans h_card_le_top))
  · intro j _
    have h_det_bound_2 : frame_determinant_bounded ≤ S.N j :=
      (le_mul_of_one_le_left (Nat.zero_le _) one_le_upsilon_2).trans (term_cyqaoq.trans (s_n_minimal j))
    exact And.intro (of_target_result.trans (by exact_mod_cast h_det_bound_2))
      (nonvanishing_log_representation _ (witt_map_in_graded_ideal.trans (h_omega_le_sn j)) ((level_bound j).trans h_card_le_top))
  · rw [h_frame_det_eq]
    exact And.intro of_target_result (nonvanishing_log_representation _ abs_norm_ge_one h_frame_bound)
  · intro j _
    exact h_aux_height_3 _ (h_mem_omega_2.trans (h_omega_le_sn j)) (level_bound j)
  · rw [h_mem_omega]
    exact h_aux_height_3 _ h_mem_omega_2 (h_omega_le_sn 0)
  · rw [h_frame_det_eq]; exact term_cyqaoq
  · rw [h_frame_det_eq]
    have hY : E.sc.Y ^ m' ≤ |E.sc.Y| ^ m' := (le_abs_self _).trans (abs_pow _ _).le
    calc E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
        ≤ |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity)
      _ ≤ (frame_determinant_bounded : ℝ) := frame_determinant_bound
  · rw [h_frame_det_eq, h_mem_omega]; exact h_determinant_bound
  · rw [h_mem_omega]
    have h2 : (Ω : ℝ) ≤ 2 * q := by exact_mod_cast omega_le_two_q
    calc (Ω : ℝ) * E.Υ ≤ 2 * q * E.Υ := by gcongr
      _ = 2 * ((q : ℝ) * E.Υ) := by ring
      _ ≤ 2 * Real.exp (E.Z ^ 2) := by linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_2

end
