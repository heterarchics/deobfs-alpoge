module
public import Proofs.galois_field_decomposition
public import Proofs.field_sieve_construction
public import Proofs.lipschitz_approximation_predicate
public import Proofs.projection_module_properties
public import Proofs.extend_tau_object
public import Proofs.galois_nonempty_solution
public import Proofs.telescoping_sum_decomposition_2
public import Proofs.field_parameter_inequality_chain
public import Proofs.combined_jacobian_sieve

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.field_parameter_inequality_chain

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nonempty_under_growth {C : ℕ} (hC : ∀ (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.supported_by_K_only ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : prime_weight_structure) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.bounded_support_step (lam ^ C) Y → w.field_approximation_condition_field_sieve_construction ω Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ → Y ^ n * lam ^ C ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.approximation_structure_field_sieve_construction ω β q n (extract_fin_option j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (sc : sieve_parameter_context) (g : Parameters)
    (hW : w.scaled_approximation_condition_field_sieve_construction c sc g sc.T) (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q)
    (h_q_exists_4 : (q : ℝ) ≤ Real.exp sc.T) (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.approximation_structure_field_sieve_construction sc.ω β q sc.n (extract_fin_option (j + 1) (g.scaled_indicator i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨⟨hK, k_eta_bound, hβ, hlo, hΛ, -, -, -⟩, h_decomp_9, h_support_bound_6⟩ := hW
  obtain ⟨h7, h_extra_bound, norm_eq_self_2⟩ := field_parameter_lower_bounds sc
  have hT := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have beta_ne_zero := g.beta_pos_x
  have hη := g.h_eta_pos_3
  have h_witness_76 : C ≤ c := by nlinarith
  have h_det_ne_zero_6 : k * C ≤ c := by omega
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) hβ
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_supported_by_k_2 : (1 : ℝ) ≤ w.supported_by_K_only := le_trans (by norm_num) w.entropy_admissible.hundred
  have c_lt_length : w.supported_by_K_only ≤ sc.T := le_trans (le_self_pow₀ h_supported_by_k_2 (by norm_num)) h_support_bound_6
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with is_homogeneous_2
  have sigmoid_lt_one_x : g.β ≤ lam := le_mul_of_one_le_right beta_ne_zero.le (Real.one_le_exp (by positivity))
  have h_lam_bound_3 : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) k_eta_bound) beta_ne_zero.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have iterated_tower_bounds_3 : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ analytic_approx_3 (by omega))
  have h_pow_le_lam : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ analytic_approx_3 h_det_ne_zero_6) (le_trans hβ sigmoid_lt_one_x)
  have h_norm_ne_zero_3 : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) h_lam_bound_3 C) (pow_le_pow_right₀ beta_in_t h_witness_76)
  have exp_nilpotent_intertiner : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.eta_bound_5])
    have h2 := g.eta_bound_5
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [is_homogeneous_2, mul_assoc, ← Real.exp_add]; ring_nf
  have h_lam_nonneg : 0 < lam := by positivity
  have h_log_abs_norm : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
    nlinarith [sc.log_bound_13]
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 h_det_ne_zero_6)
  have J := hC w β (sc.T ^ k) iterated_tower_bounds_3 (le_trans c_lt_length (le_self_pow₀ analytic_approx_3 (by omega))) sc.n (j + 1) lam lam
    (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans norm_eq_self_2 (le_self_pow₀ analytic_approx_3 (by omega))) j.2 h_pow_le_lam (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right h_lam_nonneg (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans h_norm_ne_zero_3 hlo) (sc.scaled_component_has P hP).1, (sc.scaled_component_has P hP).2⟩)
    (main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w hinv h_decomp_9)
    (le_trans h_log_abs_norm (le_self_pow₀ analytic_approx_3 (by omega)))
    (le_trans h_norm_ne_zero_3 hΛ)
    (le_trans (mul_le_mul_of_nonneg_left h_norm_ne_zero_3 (by positivity)) hq)
    (le_trans h_q_exists_4 (Real.exp_le_exp.2 (le_self_pow₀ analytic_approx_3 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w J le_rfl (mul_le_mul_of_nonneg_right h_lam_bound_3 (by positivity)) le_rfl le_rfl
    le_rfl
  exact ⟨J'⟩

theorem h_implies_main_hypothesis (h : galois_field_nonempty_condition L) : uniform_nonempty_property L := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w β sc g hW a q _ ha hg imaginary_part_inequality hq h_q_exists_4
  have orthogonality_condition : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, h_extra_bound, norm_eq_self_2⟩ := field_parameter_lower_bounds sc
  have hω : w.monotone_predicate_le sc.ω := hW.2.1.2.1
  have h_supported_by_k_2 : (1 : ℝ) ≤ w.supported_by_K_only := le_trans (by norm_num) w.entropy_admissible.hundred
  have c_lt_length : w.supported_by_K_only ≤ sc.T := le_trans (le_self_pow₀ h_supported_by_k_2 (by norm_num)) hW.2.2
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans (w.card_D_le_bound) c_lt_length
  have J : ∀ p : Fin g.K × Fin sc.n, w.approximation_structure_field_sieve_construction sc.ω β q sc.n (extract_fin_option (p.2 + 1) (g.scaled_indicator p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (nonempty_under_growth hC (c₁ + 3) _ (by omega) orthogonality_condition w β sc g hW q hq h_q_exists_4 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with h_ratio_quantity_eq
  set R₀ := X ^ C with h_r0_def
  set tau_condition := sc.T ^ c₁ with set_theta_shifted
  have hX : tau_condition * sc.T ^ 3 = X := by rw [set_theta_shifted, h_ratio_quantity_eq, pow_add]
  have h_continuous_4 : 1 ≤ tau_condition := one_le_pow₀ analytic_approx_3
  have hX1 : 1 ≤ X := one_le_pow₀ analytic_approx_3
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨⟨hK, -, hβ, -, hΛ, -, -, -⟩, -, -⟩ := hW
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := main_inequality_chain_field_parameter_inequality_chain (K₀ := w.supported_by_K_only) hT hX h_continuous_4 hR one_le_exp_beta hK0 hK quadratic_form_real_part_nonnegativity norm_eq_self_2 (by linarith) c_lt_length
  have t_pow_le_truncation : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [h_r0_def, h_ratio_quantity_eq, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have beta_in_t : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) one_le_exp_beta) _
  have h_beta_bound_3 : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by omega)) (by positivity)
  have power_le_rfl : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have h_n_ne_zero_2 : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 quadratic_form_real_part_nonnegativity)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have c6_norm_bound : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have h_log_height_nonneg_3 : 0 < X := by positivity
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have spec_map_comp_eq : (0 : ℝ) ≤ w.supported_by_K_only := by linarith
  have h_lambda_nonneg_3 : (Fintype.card w.D : ℝ) * (8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + w.supported_by_K_only * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (tau_condition⁻¹ / 10) ^ 3) ≤ sc.ω.Λ := by
    rw [h_n_ne_zero_2]
    have hB0 : (0 : ℝ) ≤ ((g.K : ℝ) * sc.n + 1) * (g.β * sc.T * R₀) + w.supported_by_K_only * ((g.K : ℝ) * sc.n + 1) *
        (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) * Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) :=
      add_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg spec_map_comp_eq (by positivity)) (by positivity)) h_log_nonneg_29)
    have hM := product_bound_field_parameter_inequality_chain hT hX h_continuous_4 hR one_le_exp_beta hN1 hN2 (by positivity) c6_norm_bound hB0 s2
    refine le_trans (mul_le_mul h_moller_2 hM (by positivity) (by linarith)) ?_
    refine le_trans ?_ (le_trans h_beta_bound_3 (le_trans power_le_rfl hΛ))
    rw [t_pow_le_truncation]
    have a1 : sc.T ^ 22 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
    have : sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
      calc sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
        _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
    calc sc.T * (g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4) = g.β * (sc.T ^ 22 * R₀ ^ 3 * X ^ 4) := by ring
      _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := main_construction_data_additive_combinatorics_sieve.sum_of_structures_existence w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => extract_fin_option ((p.2 : ℕ) + 1) (g.scaled_indicator p.1)) cf J hω (inv_pos.2 h_log_height_nonneg_3).le
    (fun p _ => cone_ball p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (imaginary_part_inequality _ _)) hR
    (by positivity) (inv_pos.2 h_log_height_nonneg_3) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl ((mul_div_assoc _ _ _).trans_le h_lambda_nonneg_3)
  have h_sum_elim_eq : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * extract_fin_option ((p.2 : ℕ) + 1) (g.scaled_indicator p.1) m μ) = a := by
    funext m μ
    rw [hg.telescoped_sum_decomposition ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := h_sum_elim_eq ▸ J₁
  have four_a_sq_bound : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ beta_in_t
    rw [t_pow_le_truncation]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have h_tendsto_12 : (sc.T ^ (4 * c₁ + 4))⁻¹ = (tau_condition ^ 4 * sc.T ^ 4)⁻¹ := by rw [set_theta_shifted, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ zero_character_bounded_denominator, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_diag : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.scaled_component_has P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul h_diag four_a_sq_bound (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_card_bound_6 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.scaled_component_has P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl quadratic_form_real_part_nonnegativity) sc.log_bound_13
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [h_ratio_quantity_eq, ← pow_mul]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ analytic_approx_3 (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨linear_combination_problem_instance_parameters, -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.shift_error_bound w hω J₂ ha imaginary_part_inequality hτ1 hτ2 hq' hh
  have hk := counting_bound_field_parameter_inequality_chain hT h_continuous_4
  rw [← h_tendsto_12] at hk
  rw [h_n_ne_zero_2] at linear_combination_problem_instance_parameters
  refine Exists.elim (main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w linear_combination_problem_instance_parameters (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun h_witness_83 _ => ⟨h_witness_83⟩
  · refine le_trans s1 ?_
    rw [t_pow_le_truncation]
    have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg valuation_subring_integral _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [t_pow_le_truncation]
    have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.beta_pos_x.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have valuation_compat : 0 ≤ R₀ ^ 2 := by positivity
    have h_log_height_nonneg_3 : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg valuation_subring_integral _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 valuation_compat hA) h3 h_log_height_nonneg_3 hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem existence_of_bound_c_for (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : uniform_nonempty_property L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) (sc : sieve_parameter_context) (g : Parameters) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.scaled_approximation_condition_field_sieve_construction c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.field_sieve_data sc β q a) :=
  nonempty_solution_under_galois L h

end additive_combinatorics_sieve.Field.field_galois_approximation
