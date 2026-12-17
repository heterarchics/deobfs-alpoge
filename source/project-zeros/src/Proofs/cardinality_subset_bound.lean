module

public import Proofs.spec_index_filtration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_Z (E : main_structure_spectral_character_approximation L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.lower_bound_on_M
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

theorem card_subset_exp_bound {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) {k : ℕ} (hk : k < F.r) (z_lower_bound : E.Z ^ 10 ≤ E.sc.T) :
    (Fintype.card (split_module_type F k) : ℝ) ≤ Real.exp E.sc.T := by
  have hr := F.r_eq
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have hd := card_le_Z E
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.m_le_z_2
  have lam_pow_bound : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have h_poly_ineq_5 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (vec_mod_q E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [vec_mod_q, Fintype.card_pi, ZMod.card]
  have h_poly_ineq_3 : ∀ (q : ℕ) [NeZero q], (Fintype.card (vec_mod_q E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [h_poly_ineq_5, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have norm_tendsto_at_top : ∀ j, j ≤ F.r → (F.S.N j : ℝ) ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · have one_le_upsilon_2 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      exact_mod_cast (Nat.le_mul_of_pos_right _ one_le_upsilon_2).trans h
    · exact_mod_cast h.le
  set t : ℝ := (E.top : ℝ) ^ Fintype.card E.w.D with ht
  have h_preimage_top : (1 : ℝ) ≤ E.top := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.top)
  have height_eq_one_when_in_ring : 1 ≤ t := one_le_pow₀ h_preimage_top
  have h_chart_def : (Fintype.card ((i : Fin k) → vec_mod_q E.w.D (F.S.N i)) : ℝ) ≤ t ^ k := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin k, (Fintype.card (vec_mod_q E.w.D (F.S.N i)) : ℝ)) ≤ ∏ _i : Fin k, t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [h_poly_ineq_3]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (norm_tendsto_at_top i (by have := i.isLt; omega)) _)
      _ = t ^ k := by simp
  have hBc : (Fintype.card ((i : Fin (F.S.r - k - 1)) → vec_mod_q E.w.D (F.S.N (k + (i + 2)))) : ℝ) ≤
      t ^ (F.S.r - k - 1) := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin (F.S.r - k - 1), (Fintype.card (vec_mod_q E.w.D (F.S.N (k + (i + 2)))) : ℝ)) ≤
          ∏ _i : Fin (F.S.r - k - 1), t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [h_poly_ineq_3]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (norm_tendsto_at_top _ (by have := i.isLt; omega)) _)
      _ = t ^ (F.S.r - k - 1) := by simp
  have hsum : t ^ k * t ^ (F.S.r - k - 1) ≤ t ^ F.S.r := by
    rw [← pow_add]; exact pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)
  have h_card_bound_44 : (Fintype.card (split_module_type F k) : ℝ) ≤ t ^ F.S.r := by
    simp only [split_module_type, Fintype.card_prod, Nat.cast_mul]
    exact (mul_le_mul h_chart_def hBc (Nat.cast_nonneg _) (by positivity)).trans hsum
  have log_witness_bound : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have card_log_bound_6 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ jac_det_field
    linarith
  have center_top_2 : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [main_structure_spectral_character_approximation.top]
  have v_le_bound_expr : (F.S.r : ℝ) * Real.log t ≤ E.sc.T := by
    rw [ht, Real.log_pow, center_top_2, Real.log_pow]
    have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) log_witness_bound
    have e1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) =
        (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) := by ring
    rw [e1]
    have h_z_pow_le_sc : 2 * E.Z ^ 7 ≤ E.Z ^ 10 := by
      have h7 : 0 < E.Z ^ 7 := pow_pos (by linarith) 7
      have h23 : (2 : ℝ) ≤ E.Z ^ 3 := by linarith [le_self_pow₀ jac_det_field (by norm_num : (3 : ℕ) ≠ 0)]
      calc 2 * E.Z ^ 7 ≤ E.Z ^ 3 * E.Z ^ 7 := mul_le_mul_of_nonneg_right h23 h7.le
        _ = E.Z ^ 10 := by ring
    calc (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)))
        ≤ E.Z * (2 * E.Z ^ 5 * E.Z) := by
          apply mul_le_mul h_lin_indep_3 _ (by positivity) (by linarith)
          exact mul_le_mul hceil (card_log_bound_6.trans h_log_bound_166) h0 (by positivity)
      _ = 2 * E.Z ^ 7 := by ring
      _ ≤ E.sc.T := h_z_pow_le_sc.trans z_lower_bound
  calc (Fintype.card (split_module_type F k) : ℝ) ≤ t ^ F.S.r := h_card_bound_44
    _ = Real.exp (F.S.r * Real.log t) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp E.sc.T := Real.exp_le_exp.2 v_le_bound_expr

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting

end
