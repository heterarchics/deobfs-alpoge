module

public import Proofs.weighted_sum_construction
public import Proofs.bounded_approximant_exists
public import Proofs.convex_sum_pairing_bounds
public import Proofs.galois_sum_bounds
public import Proofs.continuous_lub_embedding_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace crt_reconstruction_and_entropy

theorem CRT_reconstruction_unique {D : Type} [Fintype D] [DecidableEq D] {P M N : ℕ} [NeZero N] (hN : N = P * M)
    {x y : vec_mod_q D N} (h1 : modular_action_structure.modular_frame_parameters.reduce_mod_q P x = modular_action_structure.modular_frame_parameters.reduce_mod_q P y)
    (h2 : modular_action_structure.modular_frame_parameters.reduce_div_mod_m P M x = modular_action_structure.modular_frame_parameters.reduce_div_mod_m P M y) : x = y := by
  funext c
  have e1 := congrFun h1 c
  have e2 := congrFun h2 c
  simp only [modular_action_structure.modular_frame_parameters.reduce_mod_q, modular_action_structure.modular_frame_parameters.reduce_div_mod_m] at e1 e2
  rw [ZMod.natCast_eq_natCast_iff'] at e1 e2
  have valuation_bound_submodule_2 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h, zero_mul] at hN; omega
    · exact h
  have hx : (x c).val < M * P := by rw [mul_comm, ← hN]; exact (x c).val_lt
  have hy : (y c).val < M * P := by rw [mul_comm, ← hN]; exact (y c).val_lt
  have qx : (x c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hx
  have h_eq_2 : (y c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hy
  rw [Nat.mod_eq_of_lt qx, Nat.mod_eq_of_lt h_eq_2] at e2
  apply ZMod.val_injective
  rw [← Nat.div_add_mod (x c).val P, ← Nat.div_add_mod (y c).val P, e1, e2]

theorem partition_eq_of_equiv (E : main_structure_spectral_character_approximation L) {Γ Δ : Type} (Z : product_finite_type → Γ) (Z' : product_finite_type → Δ)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : kernel_quotient_path_construction E.w.W Z = kernel_quotient_path_construction E.w.W Z' := by
  unfold kernel_quotient_path_construction
  congr 2
  exact Setoid.ext fun ω ω' => h ω ω'

theorem product_metric_dist_bound_crt_reconstruction_and_entropy {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem approximation_distance_bound_crt_reconstruction_and_entropy (E : main_structure_spectral_character_approximation L) {S : modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters}
    (X : modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters S E.w.D) {j : ℕ} (hj : j < S.r) {τ T : ℝ}
    (hτ : 2 * (Fintype.card E.w.D : ℝ) * S.Ω / S.N (j + 1) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log (Fintype.card (vec_mod_q E.w.D S.P × vec_mod_q E.w.D (S.scaled_N_def j))) ≤ T) :
    dist (kernel_quotient_path_construction E.w.W (X.X' j)) (kernel_quotient_path_construction E.w.W fun ω => (X.δ j ω, X.H j ω)) ≤ 2 * additive_combinatorics_sieve.entropy_growth_bound τ T := by
  have hsplit : kernel_quotient_path_construction E.w.W (X.X' j) =
      kernel_quotient_path_construction E.w.W fun ω => (X.δ j ω, modular_action_structure.modular_frame_parameters.reduce_div_mod_m S.P (S.scaled_N_def j) (X.X' j ω)) := by
    apply partition_eq_of_equiv E
    intro ω ω'
    beta_reduce
    rw [← X.delta_equals_remainder_of_x_prime j ω, ← X.delta_equals_remainder_of_x_prime j ω']
    constructor
    · intro e
      rw [e]
    · intro e
      exact CRT_reconstruction_unique (S.norm_recurrence j) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have all_loc : Loc (X.X' j) := by
    refine (X.measurable_split_coordinates (j + 1) (by omega)).1.pair_relation_base ?_
    intro ω ω' e
    have h := congrArg (fun t => t.1 ⟨j, by omega⟩) e
    simpa using h
  have h_intro_11 : Loc fun ω => (X.δ j ω, modular_action_structure.modular_frame_parameters.reduce_div_mod_m S.P (S.scaled_N_def j) (X.X' j ω)) := by
    refine all_loc.pair_relation_base ?_
    intro ω ω' e
    beta_reduce
    rw [← X.delta_equals_remainder_of_x_prime j ω, ← X.delta_equals_remainder_of_x_prime j ω', e]
  have loc_pair : Loc fun ω => (X.V ω, X.A ω) := by
    refine X.unit_interval_measure.1.pair_relation_base ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.2.1, e.2.2.1⟩
  have l_le_l_plus_kq : Loc (X.H j) := by
    refine (loc_pair.pair_relation_base X.h_measurable_wrt_va).pair_relation_base ?_
    intro ω ω' e
    exact congrFun e ⟨j, hj⟩
  have nonneg_product_7 : Loc (X.δ j) := by
    refine all_loc.pair_relation_base ?_
    intro ω ω' e
    rw [← X.delta_equals_remainder_of_x_prime j ω, ← X.delta_equals_remainder_of_x_prime j ω', e]
  have iterated_bound : Loc fun ω => (X.δ j ω, X.H j ω) := nonneg_product_7.shifted_pair l_le_l_plus_kq
  have hpr : probability_x (fun ω => (X.δ j ω, modular_action_structure.modular_frame_parameters.reduce_div_mod_m S.P (S.scaled_N_def j) (X.X' j ω)) ≠
      (X.δ j ω, X.H j ω)) ≤ τ := by
    have he : (fun ω => (X.δ j ω, modular_action_structure.modular_frame_parameters.reduce_div_mod_m S.P (S.scaled_N_def j) (X.X' j ω)) ≠
        (X.δ j ω, X.H j ω)) = fun ω => modular_action_structure.modular_frame_parameters.reduce_div_mod_m S.P (S.scaled_N_def j) (X.X' j ω) ≠ X.H j ω := by
      funext ω
      simp only [ne_eq, Prod.mk.injEq, true_and]
    rw [he]
    exact (X.x_prime_ne_h_bound j hj).trans hτ
  rw [hsplit]
  exact local_zeta_distance_bound E.w.W h_intro_11 iterated_bound hpr hτ2 hT

end crt_reconstruction_and_entropy

open crt_reconstruction_and_entropy in
theorem entropy_growth_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point F.sigma_weighted_sum) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point (weighted_sum_from_structure F)) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := approximation_error_and_height_bounds.bounded_approximant_coordinate_decomposition.existence_of_bounded_approximant_bounded_approximant_coordinate_decomposition (L := L)
  refine ⟨0, c₀ + 10 * k + 51, ?_⟩
  intro E hE F _
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hB : norm_from_origin F.B ≤ E.Z := (hc₀ E (hE.mono (by omega)) F).2.1
  have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hcR : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have beta_in_t : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
  have h_beta_bound_2 : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := E.beta_T_bounds.1.2.2.2.2.1
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) beta_in_t
  have h_bound_122 : E.sc.T ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.lo :=
    calc E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.T := hE.2.1
      _ ≤ E.g.β * E.sc.T := h_bound_122
      _ ≤ (E.g.β * E.sc.T) ^ E.nat_matrix_to_real := le_self_pow₀ (by nlinarith) (by omega)
      _ ≤ E.sc.lo := h_beta_bound_2
  have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    unfold main_structure_spectral_character_approximation.Υ main_structure_spectral_character_approximation.P
    push_cast
    exact E.sc_lo_sq_bound
  have upsilon_sq_pos : 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ (E.Υ : ℝ) ^ 2 :=
    calc 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ E.Z * E.Z * (E.Z ^ (k + 5)) ^ 40 := by
          gcongr; linarith
      _ = E.Z ^ (40 * k + 202) := by ring
      _ ≤ E.Z ^ (4 * (c₀ + 10 * k + 51)) := pow_le_pow_right₀ jac_det_field (by omega)
      _ = ((E.Z ^ (c₀ + 10 * k + 51)) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := by gcongr
      _ ≤ (E.Υ : ℝ) ^ 2 := by gcongr
  have lam_pow_bound : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact le_trans (h2.le.trans h3) E.pow_le
  have h_divisor : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_z_nonneg).trans (by linarith)
  have h_log_nonneg_31 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have h_t_upper : (100 : ℝ) ≤ E.Z ^ (k + 5) := one_point_weighted_sum_probabilistic_independence_bounds.trans (le_self_pow₀ jac_det_field (by omega))
  have hτ2 : ((E.Z ^ (k + 5)) ^ 40)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (h_t_upper.trans (le_self_pow₀ (by linarith) (by norm_num))))
  have third_component_4 : additive_combinatorics_sieve.entropy_growth_bound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) ≤ 2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ :=
    additive_combinatorics_sieve.Field.field_galois_approximation.galois_sum_bounds.log_bound_for_small_x_at_T20 h_t_upper (by positivity) le_rfl
  have hd : ∀ j : Fin F.S.r, dist (kernel_quotient_path_construction E.w.W (F.X.X' j)) (kernel_quotient_path_construction E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)) ≤
      2 * additive_combinatorics_sieve.entropy_growth_bound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) := by
    intro j
    have iterated_ratio_eq_g : (j : ℕ) < F.r := F.r_eq ▸ j.2
    refine approximation_distance_bound_crt_reconstruction_and_entropy E F.X j.2 ?_ hτ2 ?_
    · have hN : F.S.Ω * E.Υ ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by
        have a3 : F.S.N F.r ≤ F.S.N ((j : ℕ) + 1) := by
          rw [← F.r_eq]
          unfold modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.N
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _))
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
        calc F.S.Ω * E.Υ ^ 2 = E.Υ * (E.Υ * F.S.Ω) := by ring
          _ ≤ E.Υ * F.S.frame_determinant_bounded := Nat.mul_le_mul_left _ F.frame_det_bounded
          _ ≤ F.S.N F.r := F.upper_monotone_in_level
          _ ≤ F.S.N ((j : ℕ) + 1) := a3
      have hN' : (F.S.Ω : ℝ) * (E.Υ : ℝ) ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by exact_mod_cast hN
      have h_pos_n : (0 : ℝ) < F.S.N ((j : ℕ) + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have valuation_subring_integral : ((E.Z ^ (k + 5)) ^ 40) ≠ 0 := by positivity
      rw [div_le_iff₀ h_pos_n]
      calc 2 * (Fintype.card E.w.D : ℝ) * F.S.Ω ≤ 2 * E.Z * F.S.Ω := by gcongr
        _ = ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (2 * E.Z * (E.Z ^ (k + 5)) ^ 40)) := by
          field_simp
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (E.Υ : ℝ) ^ 2) := by gcongr
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * F.S.N ((j : ℕ) + 1) := by gcongr
    · have hcard : Fintype.card (vec_mod_q E.w.D F.S.P × vec_mod_q E.w.D (F.S.scaled_N_def j)) =
          F.S.N j ^ Fintype.card E.w.D := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card,
          F.S.norm_recurrence j, mul_pow]
      have norm_tendsto_at_top : F.S.N j ≤ E.top := by
        rcases (F.side j iterated_ratio_eq_g.le).2.2 with h | h
        · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
        · exact h.le
      have h_pos_n : (0 : ℝ) < F.S.N j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have h_mem_cast : Real.log (F.S.N j : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
        calc Real.log (F.S.N j : ℝ) ≤ Real.log (E.top : ℝ) :=
              Real.log_le_log h_pos_n (by exact_mod_cast norm_tendsto_at_top)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
              unfold main_structure_spectral_character_approximation.top
              push_cast
              rw [Real.log_pow]
      have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      rw [hcard]
      push_cast
      rw [Real.log_pow]
      calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j : ℝ)
          ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ)) :=
            mul_le_mul_of_nonneg_left h_mem_cast (Nat.cast_nonneg _)
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
        _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
            mul_le_mul hceil h_divisor (mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_31) (by positivity)
        _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul_of_nonneg_left h_log_bound_166 (by positivity)
        _ ≤ (E.Z ^ 5 + E.Z ^ 5) * E.Z := by gcongr; exact one_le_pow₀ jac_det_field
        _ = 2 * E.Z ^ 6 := by ring
        _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
        _ = E.Z ^ 7 := by ring
        _ ≤ E.Z ^ ((k + 5) * 20) := pow_le_pow_right₀ jac_det_field (by omega)
        _ = (E.Z ^ (k + 5)) ^ 20 := pow_mul _ _ _
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (F.filtration_bound j) (mul_pos hβ h_z_nonneg).le
  have rational_in_zmultiples_implies_zero : 0 ≤ 2 * additive_combinatorics_sieve.entropy_growth_bound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hD1 : dist F.sigma_weighted_sum (weighted_sum_from_structure F) ≤ ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * additive_combinatorics_sieve.entropy_growth_bound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) := by
    unfold filtration_data_diophantine_approximation_main_10.sigma_weighted_sum weighted_sum_from_structure
    refine (product_metric_dist_bound_crt_reconstruction_and_entropy _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left (hd j) (NNReal.coe_nonneg _)
  have local_cont_diff_congruence_2 : ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * additive_combinatorics_sieve.entropy_growth_bound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) ≤
      ∑ _j : Fin F.S.r, E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul (hσ j) (by linarith) rational_in_zmultiples_implies_zero (mul_pos hβ h_z_nonneg).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at local_cont_diff_congruence_2
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.m_le_z_2
  have hx0 : 0 ≤ E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) := by
    have : 0 ≤ ((E.Z ^ (k + 5)) ^ 10)⁻¹ := by positivity
    have := (mul_pos hβ h_z_nonneg).le
    positivity
  have hD : dist F.sigma_weighted_sum (weighted_sum_from_structure F) ≤ E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹))) :=
    hD1.trans (local_cont_diff_congruence_2.trans (mul_le_mul_of_nonneg_right hr hx0))
  have scale_selection_diff_bound : E.S.b F.B (E.S.base_point F.sigma_weighted_sum) - E.S.b F.B (E.S.base_point (weighted_sum_from_structure F)) ≤
      dist F.B F.B * norm_from_origin F.sigma_weighted_sum + norm_from_origin F.B * dist F.sigma_weighted_sum (weighted_sum_from_structure F) :=
    E.S.pair_equiv_fin_mul.b_triangle_inequality F.B F.B F.sigma_weighted_sum (weighted_sum_from_structure F)
  rw [dist_self, zero_mul, zero_add] at scale_selection_diff_bound
  have v_le_bound_expr : 4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hpos : (0 : ℝ) < (E.Z ^ (k + 5)) ^ 10 := by positivity
    have h_set_eq_2 : (0 : ℝ) < E.Z ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ h_set_eq_2]
    calc 4 * E.Z ^ 3 * E.Z ^ k ≤ E.Z * E.Z ^ 3 * E.Z ^ k := by gcongr; linarith
      _ = E.Z ^ (k + 4) := by ring
      _ ≤ E.Z ^ ((k + 5) * 10) := pow_le_pow_right₀ jac_det_field (by omega)
      _ = (E.Z ^ (k + 5)) ^ 10 := pow_mul _ _ _
  have homogeneous_component_preserved_under_move : norm_from_origin F.B * dist F.sigma_weighted_sum (weighted_sum_from_structure F) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    calc norm_from_origin F.B * dist F.sigma_weighted_sum (weighted_sum_from_structure F)
        ≤ E.Z * (E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)))) :=
          mul_le_mul hB hD dist_nonneg h_z_nonneg.le
      _ = E.g.β * (4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left v_le_bound_expr hβ.le
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums

end
