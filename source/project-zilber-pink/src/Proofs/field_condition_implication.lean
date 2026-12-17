module
public import Proofs.galois_diophantine_approximation
public import Proofs.galois_field_approximation_2
public import Proofs.field_galois_approximation
public import Proofs.galois_approximation_regularity
public import Proofs.theta_field_galois_iteration
public import Proofs.truncation_preservation
public import Proofs.field_galois_approximation_transfer
public import Proofs.weighted_analytic_order_sum_2
public import Proofs.truncation_defect_lipschitz
public import Proofs.density_concentration_iteration
public import Proofs.log_polynomial_inequality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem field_condition_implies_another (h : galois_field_diophantine_approximation_property L) : main_prop_existence L := by
  obtain ⟨c₀, hc₀⟩ := h
  refine ⟨c₀ + 45, ?_⟩
  intro w ω β S G AuxiliaryDataStructure z lam Y n B N k q _ hreg supported_by_k_3 volume_real_thin_eq hL2 h_finrank_le_s gamma_reduced_eq subfield_gen_canonical_le etale_lifting_3 h_polarization hnS h_contradiction h_intro_var_68 exists_compatible_beta h_extra_bound rat_smul_apply h_good_regime coordinate_satisfies_H hqz
    h_witness_4
  have h_upper_tail_sup_2 := hreg.1
  have h_height_bound_10 : (100 : ℝ) ≤ S := h_upper_tail_sup_2.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have he0 : (0 : ℝ) ≤ 1 / (2 * (B : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · intro X hX
    have h0 : (fun (_ : Nat.Primes) (_ : Unit) => fold_list (decay_rate_function k lam) (1 / (2 * (B : ℝ))) 0) = 0 := by
      funext P u
      exact density_concentration_iteration.zero_base_density_concentration_iteration _ _
    rw [h0]
    exact (w.trivial_field_galois_approximation ω hS0.le n _).mono (by simp) (by simp)
  have one_le_pow_8 : (1 : ℝ) ≤ S ^ (c₀ + 45) := one_le_pow₀ hS1
  have from_membership : (1 : ℝ) ≤ k := one_le_pow_8.trans h_intro_var_68
  have transition_matrix_existence : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have h_local_property : S ^ (c₀ + 45) ≤ ((k : ℝ) * S) ^ (c₀ + 45) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left hS0.le from_membership) _
  have ht : S ^ (c₀ + 45) ≤ lam / k := h_local_property.trans exists_compatible_beta
  have h_lam_nonneg : 0 < lam := by
    by_contra hneg
    push Not at hneg
    have : lam / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith [pow_pos hS0 (c₀ + 45)]
  have h_forall_k : lam / k ≤ lam := div_le_self h_lam_nonneg.le from_membership
  have h_bound_34 : S ^ (c₀ + 45) ≤ lam := ht.trans h_forall_k
  have sigmoid_lt_one_x : (1 : ℝ) ≤ lam := one_le_pow_8.trans h_bound_34
  have h_lam_le_y : lam ≤ Y := (le_self_pow₀ sigmoid_lt_one_x (by omega)).trans h_extra_bound
  have quadratic_form_decomp : S ^ (c₀ + 45) ≤ Y := h_bound_34.trans h_lam_le_y
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := sigmoid_lt_one_x.trans h_lam_le_y
  have log_height_nonneg_2 : (0 : ℝ) < Y := by linarith
  have theorem_implies : (k : ℝ) * (lam / k) = lam := mul_div_cancel₀ lam (by linarith)
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra kernel_nonzero
    rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero
    have := ω.gaussian_sum_one_dim_bound
    rw [kernel_nonzero, Finset.sum_empty] at this
    norm_num at this
  have hfq : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (h_good_regime ()).2
  have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have h_find_spec_3 : ∀ P ∈ ω.S, (P : ℝ) ^ n ≤ q := by
    intro P hP
    have h1 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * S ^ 20 by linarith) h1
    linarith [hfq P hP]
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.prime_lower_bound_2 P₀ hP₀
    exact (one_le_pow₀ (by linarith)).trans (h_find_spec_3 P₀ hP₀)
  have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith
  have h_bilinear_bound_2 : S ^ 20 ≤ (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ 4 * (P₀ : ℝ) ^ n := by
      have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.prime_lower_bound_2 P₀ hP₀
      linarith [one_le_pow₀ (show (1 : ℝ) ≤ (P₀ : ℕ) by linarith) (n := n)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ S ^ 20)
    linarith [hfq P₀ hP₀]
  have h_log_product_bound_2 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ z := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast (P.2.pos)
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) (h_find_spec_3 P hP)).trans hqz
  have h_pow_le_pow_30 : 20 * Real.log S ≤ z := by
    rw [show (20 : ℝ) * Real.log S = Real.log (S ^ 20) by rw [Real.log_pow]; norm_num]
    exact (Real.log_le_log (by positivity) h_bilinear_bound_2).trans hqz
  have p0_ge_seven : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.prime_lower_bound_2 P₀ hP₀
  have h_log_ge_one : 1 ≤ Real.log (P₀ : ℕ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_log_le_4 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le hS0]
    linarith [Real.exp_one_lt_d9]
  have evals_vanish : (Y : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast (main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.uniform_entry_bound w volume_real_thin_eq P₀ hP₀).1.le
  have h_log_y_eq : Real.log Y ≤ Real.log (P₀ : ℕ) := Real.log_le_log log_height_nonneg_2 evals_vanish
  have h_sep : (n : ℝ) * Real.log Y ≤ z :=
    (mul_le_mul_of_nonneg_left h_log_y_eq (Nat.cast_nonneg _)).trans (h_log_product_bound_2 P₀ hP₀)
  have hnz : (n : ℝ) ≤ z := by
    have h1 := h_log_product_bound_2 P₀ hP₀
    have h2 := mul_le_mul_of_nonneg_left h_log_ge_one (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h_n_ge_nine : 9 ≤ n := by omega
  have n_ge_nine : (9 : ℝ) ≤ n := by exact_mod_cast h_n_ge_nine
  have h_log_bound_53 : ((c₀ + 45 : ℕ) : ℝ) * Real.log S ≤ Real.log Y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) quadratic_form_decomp
  have z_lower_bound_360 : (360 : ℝ) ≤ z := by
    have h_bound_78 : (40 : ℝ) ≤ ((c₀ + 45 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) c₀]
    have h1 := mul_le_mul h_bound_78 h_log_le_4 (by norm_num) (by positivity)
    have h2 : (40 : ℝ) ≤ Real.log Y := by linarith
    have h3 := mul_le_mul n_ge_nine h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hsq : (360 : ℝ) ≤ Real.sqrt S := by linarith
  have sum_subset_bound : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have c_le_sq : Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.sqrt S by linarith) (Real.sqrt_nonneg S)
    linarith
  have h_sqrt_bound_2 : 360 * Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg S)
    linarith
  have log_y_le_z : Real.log Y ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (Real.log_nonneg h_r_bound_le_qy)
    linarith
  have h_bound_plus_kappa : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := le_trans (le_trans (by linarith) (le_self_pow₀ hS1 (show c₀ + 45 ≠ 0 by omega))) quadratic_form_decomp
    exact_mod_cast this
  set exists_le_A_k_R : ℕ := max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊ with h_n_inl
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hmax : (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := le_max_right _ _
  have hpow2 : 2 ≤ (2 * Y) ^ (n + 6) := by
    calc 2 ≤ 2 * Y := by omega
      _ ≤ (2 * Y) ^ (n + 6) := Nat.le_self_pow (by omega) _
  have ceiling_ge_two : 2 ≤ exists_le_A_k_R := by
    calc 2 ≤ max q ((2 * Y) ^ (n + 6)) := hpow2.trans hmax
      _ ≤ exists_le_A_k_R := Nat.le_mul_of_pos_right _ hceil
  have : NeZero (Y * exists_le_A_k_R) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have h_pow_bound_19 : (2 * Y) ^ (n + 6) ≤ Y * exists_le_A_k_R := by
    calc (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := hmax
      _ ≤ exists_le_A_k_R := Nat.le_mul_of_pos_right _ hceil
      _ ≤ Y * exists_le_A_k_R := Nat.le_mul_of_pos_left _ (by omega)
  have h_eigenvec : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * exists_le_A_k_R : ℕ) : ℝ) := by exact_mod_cast h_pow_bound_19
  have log_bound_4 : Real.log ((Y * exists_le_A_k_R : ℕ) : ℝ) ≤ 7 * z :=
    density_concentration_iteration.scaled_count_log_upper_bound hS1 (by omega) (by exact_mod_cast integral_valued_implies_bounded_denominator) (by omega) hnz h_sep hqz h_pow_le_pow_30
  have h_one_le_y_n : (1 : ℝ) ≤ ((Y * exists_le_A_k_R : ℕ) : ℝ) := by
    have : 1 ≤ Y * exists_le_A_k_R := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact_mod_cast this
  have h_log_nonneg_31 : 0 ≤ Real.log ((Y * exists_le_A_k_R : ℕ) : ℝ) := Real.log_nonneg h_one_le_y_n
  have h_unit_decomposition : (Fintype.card w.D : ℝ) * Real.log ((Y * exists_le_A_k_R : ℕ) : ℝ) ≤ S / 2 :=
    log_polynomial_inequalities.log_linear_bound_log_polynomial_inequalities (Nat.cast_nonneg _) w.entropy_admissible.norm_le_total_norm w.entropy_admissible.hundred hreg.2.2 h_log_nonneg_31 log_bound_4 h_witness_4
  have h_eq_q : (q : ℝ) * S ^ 20 ≤ ((Y * exists_le_A_k_R : ℕ) : ℝ) := by
    have h1 : (q : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h2 : S ^ 20 ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (1 : ℝ) ≤ Y := h_r_bound_le_qy
    rw [h_n_inl]
    push_cast
    have h4 : (0 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (q : ℝ) * S ^ 20 ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (by positivity) h4
      _ ≤ (Y : ℝ) * (((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h3
      _ = _ := by push_cast; ring
  have h_complexity_bound_3 : w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => Y * exists_le_A_k_R) := by
    intro _
    refine ⟨by linarith, fun P hP => ?_⟩
    calc 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := hfq P hP
      _ ≤ q * S ^ 20 := le_mul_of_one_le_right zero_character_bounded_denominator.le s_pow_20_pos
      _ ≤ _ := h_eq_q
  have hinv : (S ^ (c₀ + 45))⁻¹ ≤ (S ^ c₀)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
  have h_approximation_5 : w.field_approximation_condition_field_sieve_construction ω Y (S ^ c₀)⁻¹ := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w hinv volume_real_thin_eq
  have h_pow_le_pow_27 : S ^ c₀ ≤ S ^ (c₀ + 45) := pow_le_pow_right₀ hS1 (by omega)
  have b_le_n : (B : ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
  have hBS : (B : ℝ) ≤ S := by linarith
  have h_pow_le_y : ((k : ℝ) * (lam / k)) ^ c₀ ≤ Y := by
    rw [theorem_implies]; exact (pow_le_pow_right₀ sigmoid_lt_one_x (by omega)).trans h_extra_bound
  have s_pow_c_le_y : S ^ c₀ ≤ (Y : ℝ) := h_pow_le_pow_27.trans quadratic_form_decomp
  obtain ⟨V, hR, h_remaining_10⟩ := hc₀ w β ω S G hreg Y n exists_le_A_k_R h_approximation_5 h_eigenvec h_unit_decomposition s_pow_c_le_y
  have matrix_reduction := h_remaining_10 (lam / k) k B B (h_pow_le_pow_27.trans ht) (h_pow_le_pow_27.trans h_intro_var_68) h_pow_le_y etale_lifting_3 hBS (by omega)
  have h_kt_pos : (0 : ℝ) < lam / k := lt_of_lt_of_le (by positivity) ht
  have h_card_sum_2 : Measurable (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) := density_concentration_iteration.density_measurable _ _
  have h_gamma_bound_6 : ∀ μ, adjusted_difference (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 1 := fun μ =>
    density_concentration_iteration.density_upper_bound_density_concentration_iteration (by rw [theorem_implies]; exact h_lam_nonneg) μ
  have he1 : 1 / (2 * (B : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ B := by exact_mod_cast etale_lifting_3
    linarith
  have hB1 : 1 ≤ B := by omega
  have h_remaining_assumption : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => (h_log_product_bound_2 P hP).trans (h_witness_4.trans c_le_sq)
  have hswap := regularity_implies_field_galois_approximation_2 w (G := G) hreg hR h_remaining_assumption
  have h_last_component_13 := regularity_implies_field_galois_approximation_3 w (G := G) hreg hR h_remaining_assumption
  have term_hjesdr : (N : ℝ) ≤ Real.sqrt S := h_contradiction
  have h_one_le_n : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have ideal_power_membership : 4 * (N : ℝ) + 2 ≤ S := by linarith
  have hz : ∀ r < N, ∀ i, B ≤ i → ∀ μ, fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ = 0 := by
    intro r _ i hi μ
    show (iterate_step_gap_bounds.fold_list _ _ r i).toNNReal = 0
    rw [iterate_step_gap_bounds.vanishes_explicit (h_gamma_bound_6 μ) hB1 r hi]
    simp
  have om_le_s_minus_one : ∀ r < N, ∀ i μ,
      (fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) ≤ S - 1 := by
    intro r hr i μ
    have h1 := density_concentration_iteration.quarter_r_bound h_gamma_bound_6 he0 r i μ
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    linarith
  have hlip : ∀ r < N, ∀ i μ μ', 0 < μ → 0 < μ' →
      |(fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) -
        fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ'| ≤
        S * |Real.log μ - Real.log μ'| := by
    intro r hr i μ μ' hμ hμ'
    have h1 := density_concentration_iteration.log_lipschitz (lam := (k : ℝ) * (lam / k)) h_kt_pos (by rw [theorem_implies]; exact h_forall_k) he0 r i hμ hμ'
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    have h3 : (r : ℝ) / 2 ≤ S := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have h_cong_lift : ∀ r < N, w.chain_and_tails_property ω S n
      (fun _ => ![fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V := by
    intro r hr
    refine ⟨?_, ?_, fun P hP => ⟨?_, ?_, h_remaining_assumption P hP, ?_⟩⟩
    · exact fun α => hR.1 α
    · simp; linarith
    · intro α
      fin_cases α <;> exact density_concentration_iteration.summable_recursive_vanishing h_card_sum_2 h_gamma_bound_6 hB1 r (by omega)
    · intro α m μ
      fin_cases α <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [om_le_s_minus_one r hr m μ])
    · obtain ⟨E, hE, -⟩ := hR.2.2.2 P hP
      exact ⟨E, hE⟩
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_is_unit_2 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((Y * exists_le_A_k_R : ℕ) : ℝ) := mul_nonneg moller_character_formula h_log_nonneg_31
  obtain ⟨hc, h_c_def⟩ : ∃ x : ℝ, x = S ^ 30 + 4 * w.supported_by_K_only * lam * (40 * Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * exists_le_A_k_R : ℕ) : ℝ) + 2) * (1 + Real.log (Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * exists_le_A_k_R : ℕ) : ℝ) + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (Y : ℝ) ^ 2) := ⟨_, rfl⟩
  have hσ1 : 1 ≤ Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * exists_le_A_k_R : ℕ) : ℝ) + 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_sigma_in_s : Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * exists_le_A_k_R : ℕ) : ℝ) + 2) ≤ S := by
    rw [Real.sqrt_le_iff]
    have := mul_le_mul_of_nonneg_right h_height_bound_10 hS0.le
    exact ⟨hS0.le, by rw [sq]; linarith⟩
  have h_support_ge_100 : (100 : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have spec_map_comp_eq : (0 : ℝ) ≤ w.supported_by_K_only := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ hc := by
    rw [h_c_def]
    have w_sq_le_one : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := one_le_pow₀ h_r_bound_le_qy
    have : 0 ≤ Real.log (2 * (Y : ℝ) ^ 2) := Real.log_nonneg (by linarith)
    positivity
  have norm_pos_2 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_upper_tail_sup_2.2.1
  have h_s_pow_le_lam : S ^ 40 ≤ lam := (pow_le_pow_right₀ hS1 (by omega)).trans h_bound_34
  have imag_lower_bound : w.supported_by_K_only ≤ S := by
    have : w.supported_by_K_only ≤ w.supported_by_K_only ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [hreg.2.2]
  have h_diff_implies_strict : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * S ^ 5 := by
    rw [h_c_def]
    exact log_polynomial_inequalities.log_bound_by_G_seventh h_one_le_n h_height_bound_10 norm_pos_2 (by linarith) (by linarith [Real.log_le_sub_one_of_pos hS0])
      h_upper_tail_sup_2.2.2.1 (by linarith) h_r_bound_le_qy coordinate_satisfies_H h_witness_4 h_one_le_y_n log_bound_4 h_s_pow_le_lam moller_character_formula w.entropy_admissible.norm_le_total_norm (by linarith) imag_lower_bound
  have hHL : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * AuxiliaryDataStructure ^ 5 := by
    rw [h_c_def]
    exact log_polynomial_inequalities.log_bound_by_G_seventh h_one_le_n h_height_bound_10 norm_pos_2 hL2 h_finrank_le_s gamma_reduced_eq subfield_gen_canonical_le h_r_bound_le_qy coordinate_satisfies_H h_witness_4 h_one_le_y_n log_bound_4 h_s_pow_le_lam moller_character_formula
      w.entropy_admissible.norm_le_total_norm (by linarith) supported_by_k_3
  have poly_eval_zero_2 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ G := by
    refine h_diff_implies_strict.trans (le_trans ?_ rat_smul_apply)
    have theta_nonvanishing : (N : ℝ) * z ≤ S := by
      have := mul_le_mul term_hjesdr h_witness_4 (by linarith) (Real.sqrt_nonneg _)
      linarith
    have linear_le_tower : 10 ^ 7 * S ^ 6 ≤ lam ^ 2 := by
      have h1 : S ^ 80 ≤ lam ^ 2 := by
        calc S ^ 80 = (S ^ 40) ^ 2 := by ring
          _ ≤ lam ^ 2 := pow_le_pow_left₀ (by positivity) h_s_pow_le_lam 2
      have h3 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
        calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
          _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) h_height_bound_10 4
      have h4 : S ^ 4 * S ^ 6 ≤ S ^ 80 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos hS0 6).le
      have reduction_coordinate_height_dichotomy := pow_pos hS0 6
      linarith
    calc 10 ^ 7 * (N : ℝ) * lam * z * S ^ 5 = 10 ^ 7 * ((N : ℝ) * z) * lam * S ^ 5 := by ring
      _ ≤ 10 ^ 7 * S * lam * S ^ 5 := by gcongr
      _ = (10 ^ 7 * S ^ 6) * lam := by ring
      _ ≤ lam ^ 2 * lam := by gcongr
      _ = lam ^ 3 := by ring
  have wronskian_valuation_bounds : (N : ℝ) * (hc + S ^ 30) ≤ G := by linarith [pow_pos hS0 30]
  have k_mul_lam_div_le_g : (k : ℝ) * (lam / k) ≤ G := by
    rw [theorem_implies]; linarith [le_self_pow₀ sigmoid_lt_one_x (show 3 ≠ 0 by norm_num)]
  have term_cwfroh : Real.log (((Y ^ 2 : ℕ) : ℝ)) ≤ S := by
    push_cast
    rw [Real.log_pow]
    push_cast
    linarith [Real.sqrt_nonneg S]
  have h_s4_le_lam : S ^ 4 ≤ lam / k := (pow_le_pow_right₀ hS1 (by omega)).trans ht
  have h_bound_87 : ∀ r < N, ∀ B' e', 0 ≤ B' → B' ≤ G → e' ≤ 4 * r / S →
      w.approximation_with_fixed_radius ω S n (fun _ => ![fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V B' e' →
      w.approximation_with_fixed_radius ω S n (fun _ => ![scaled_error_bound_gamma (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ)))
          (fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r),
        error_bound_no_gamma (1 / (2 * (B : ℝ))) (fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r)])
        V (B' + hc) (e' + 2 / S) := by
    intro r hr B' e' hB0 h_bound_ge coroot_commutes_with_other_e hH
    have e_prime_bound : e' ≤ 3 / 2 := by
      have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
      have : 4 * (r : ℝ) / S ≤ 3 / 2 := by rw [div_le_iff₀ hS0]; linarith
      linarith
    have hst := w.main_iteration_step_field_galois_approximation_3 hreg matrix_reduction le_rfl h_s4_le_lam (by rw [theorem_implies]; exact h_forall_k) k_mul_lam_div_le_g hσ1 h_sigma_in_s term_cwfroh h_card_sum_2 h_gamma_bound_6 he0
      he1 (by omega) (density_concentration_iteration.summable_recursive_vanishing h_card_sum_2 h_gamma_bound_6 hB1 r le_rfl) (om_le_s_minus_one r hr)
      (fun i μ => density_concentration_iteration.incremental_bound _ he0 r i μ) (hlip r hr) (h_cong_lift r hr) hB0 h_bound_ge e_prime_bound hH
    refine hst.mono (le_of_eq ?_) le_rfl
    rw [h_c_def, theorem_implies]
    push_cast
    ring
  have h_inductive_step_2 := w.inductive_step_field_galois_approximation_3 hreg h_card_sum_2 h_gamma_bound_6 he0 he1 (by omega) hz ideal_power_membership height_bound_with_discriminant_height_and_lattice_definitions wronskian_valuation_bounds hswap h_last_component_13 h_bound_87
  have bounded_coeff_sum : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) N) := by
    refine ⟨fun P _ => ⟨fun _ => density_concentration_iteration.summable_recursive_vanishing h_card_sum_2 h_gamma_bound_6 hB1 N (by omega), fun _ m μ => ?_⟩, by simp; linarith, h_remaining_assumption⟩
    have h1 := density_concentration_iteration.quarter_r_bound h_gamma_bound_6 he0 N m μ
    linarith
  have h_approx_cond_3 := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.special_vector_sum_or_zero hreg bounded_coeff_sum (by simp; linarith) h_complexity_bound_3 h_good_regime (fun _ => h_eq_q)
    (by linarith) (by rw [div_le_one hS0]; linarith) h_inductive_step_2
  rw [density_concentration_iteration.equals_density transition_matrix_existence h_lam_nonneg he0 N]
  intro X hX
  refine (h_approx_cond_3 X hX).mono ?_ ?_
  · have hLc : (10 : ℝ) ^ 7 ≤ AuxiliaryDataStructure ^ (c₀ + 40) := by
      calc (10 : ℝ) ^ 7 ≤ 2 ^ 24 := by norm_num
        _ ≤ 2 ^ (c₀ + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ AuxiliaryDataStructure ^ (c₀ + 40) := pow_le_pow_left₀ (by norm_num) hL2 _
    have house_pow_le_pow_house : AuxiliaryDataStructure ^ (c₀ + 45) = AuxiliaryDataStructure ^ 5 * AuxiliaryDataStructure ^ (c₀ + 40) := by rw [← pow_add]; ring_nf
    have hpos : 0 ≤ (N : ℝ) * lam * z * AuxiliaryDataStructure ^ 5 := by positivity
    calc (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * AuxiliaryDataStructure ^ 5 := hHL
      _ = (N * lam * z * AuxiliaryDataStructure ^ 5) * 10 ^ 7 := by ring
      _ ≤ (N * lam * z * AuxiliaryDataStructure ^ 5) * AuxiliaryDataStructure ^ (c₀ + 40) := mul_le_mul_of_nonneg_left hLc hpos
      _ = N * lam * z * AuxiliaryDataStructure ^ (c₀ + 45) := by rw [house_pow_le_pow_house]; ring
  · rw [← add_div, div_le_div_iff_of_pos_right hS0]
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
