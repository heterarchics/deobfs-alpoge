import Proofs.hermite_norm_curve_props
import Proofs.powered_norm_det_bounds

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open scoped ENNReal NNReal

namespace hermite_minimum_norms
variable {n m : ℕ} {N : (Fin n → ℂ) → ℝ≥0∞}

lemma hermite_minimum_infimum_formula : hermite_minimum_norm m N = ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, power_2 m N (γ k) := rfl

lemma hermite_minimum_positive (hm : 0 < m) (hN : norm_structure_extended_scheme_height_properties m N) : 0 < hermite_minimum_norm m N := by
  obtain ⟨κ, hκ, hle⟩ := norm_dominated_by_homogeneous (power_2 m N) (powered_norm_continuous m hN.continuous)
    (fun c hc => ENNReal.rpow_pos (hN.pos c hc) (hN.finite c).ne) (powered_norm_smul m hm N hN.smul)
  have key : κ ^ n / n.factorial ≤ hermite_minimum_norm m N := by
    rw [hermite_minimum_infimum_formula]
    refine le_iInf₂ fun γ hγ => ?_
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ℝ≥0∞) ≤ n.factorial * ∏ k, ‖γ k‖ₑ := by
      have := enorm_det_bound (n := n) γ
      have e : (Matrix.of γ).det = 1 := hγ
      rw [e] at this; simpa using this
    calc κ ^ n = κ ^ n * 1 := (mul_one _).symm
      _ ≤ κ ^ n * (n.factorial * ∏ k, ‖γ k‖ₑ) := by gcongr
      _ = (∏ k, κ * ‖γ k‖ₑ) * n.factorial := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ (∏ k, power_2 m N (γ k)) * n.factorial := by
          gcongr with k
          exact hle _
  exact lt_of_lt_of_le (ENNReal.div_pos (pow_ne_zero _ hκ.ne') (ENNReal.natCast_ne_top _)) key

lemma hermite_minimum_finite (hN : norm_structure_extended_scheme_height_properties m N) : hermite_minimum_norm m N < ⊤ := by
  refine lt_of_le_of_lt (iInf₂_le (1 : Matrix (Fin n) (Fin n) ℂ) Matrix.det_one) ?_
  exact ENNReal.prod_lt_top fun k _ =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne

lemma hermite_minimum_determinant_bound (hm : 0 < m) (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c)
    (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0) :
    hermite_minimum_norm m N * ‖γ.det‖ₑ ≤ ∏ k, power_2 m N (γ k) := by
  obtain _ | n := n
  · have h1 : hermite_minimum_norm m N = 1 := by
      rw [hermite_minimum_infimum_formula]
      apply le_antisymm
      · exact (iInf₂_le (1 : Matrix (Fin 0) (Fin 0) ℂ) (by simp)).trans (by simp)
      · exact le_iInf₂ fun _ _ => by simp
    simp [h1]
  · let γ' := γ.updateRow 0 (γ.det⁻¹ • γ 0)
    have det_bound_divisibility : γ'.det = 1 := by
      simp only [γ', Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, inv_mul_cancel₀ hγ]
    have h1 : hermite_minimum_norm m N ≤ ∏ j, power_2 m N (γ' j) := iInf₂_le γ' det_bound_divisibility
    have h2 : ∏ j, power_2 m N (γ' j) = ‖γ.det⁻¹‖ₑ * ∏ j, power_2 m N (γ j) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun j => power_2 m N (γ j))]
      have e0 : γ' 0 = γ.det⁻¹ • γ 0 := Matrix.updateRow_self
      have e_image_finset : ∀ j : Fin n, γ' j.succ = γ j.succ := fun j => Matrix.updateRow_ne (Fin.succ_ne_zero j)
      simp only [e0, e_image_finset, powered_norm_smul m hm N aeval_scaling_homogeneous_norm_and_integral_dependence, mul_assoc]
    calc hermite_minimum_norm m N * ‖γ.det‖ₑ ≤ (‖γ.det⁻¹‖ₑ * ∏ j, power_2 m N (γ j)) * ‖γ.det‖ₑ := by
          gcongr; rw [← h2]; exact h1
      _ = ∏ j, power_2 m N (γ j) := by
          rw [mul_comm, ← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hγ, enorm_one, one_mul]

lemma hermite_minimum_scaling (a : ℝ≥0) (ha : 0 < a) :
    hermite_minimum_norm m (fun c => (a : ℝ≥0∞) * N c) = (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * hermite_minimum_norm m N := by
  have H_product_rule : ∀ γ : Matrix (Fin n) (Fin n) ℂ, ∏ k, ((a : ℝ≥0∞) * N (γ k)) ^ (m / 2 : ℝ) =
      (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) * ∏ k, N (γ k) ^ (m / 2 : ℝ) := by
    intro γ
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ m / 2)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 2; ring
  have h0 : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (by simpa using ha) ENNReal.coe_ne_top).ne'
  have ht : (a : ℝ≥0∞) ^ (n * m / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  unfold hermite_minimum_norm
  simp_rw [H_product_rule, ENNReal.mul_iInf_of_ne h0 ht]

lemma norm_star_inequality (N' : (Fin n → ℂ) → ℝ≥0∞) : hermite_minimum_norm m N' ≤ hermite_minimum_norm m (fun c => N' (star c)) := by
  refine le_iInf₂ fun γ hγ => ?_
  refine (iInf₂_le (γ.map star) ?_).trans (le_of_eq ?_)
  · have h := RingHom.map_det (starRingEnd ℂ) γ
    rw [hγ, map_one] at h
    exact h.symm
  · rfl

lemma norm_star_equality : hermite_minimum_norm m (fun c => N (star c)) = hermite_minimum_norm m N := by
  apply le_antisymm
  · have h := norm_star_inequality (m := m) (fun c => N (star c))
    simp only [star_star] at h
    exact h
  · exact norm_star_inequality N

lemma det_log_upper_bound (hm : 0 < m) (hN : norm_structure_extended_scheme_height_properties m N) (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det ≠ 0)
    (h1 : ∀ k, N (γ k) ≤ 1) : Real.log ‖γ.det‖ ≤ -Real.log (hermite_minimum_norm m N).toReal := by
  have hI0 := hermite_minimum_positive hm hN
  have h_index_6 := hermite_minimum_finite hN
  have h := (hermite_minimum_determinant_bound hm hN.smul γ hγ).trans
    (Finset.prod_le_one fun k _ => powered_norm_le_one (h1 k))
  have hr : (hermite_minimum_norm m N).toReal * ‖γ.det‖ ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    rwa [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_one] at this
  have h_intro_var_57 : 0 < (hermite_minimum_norm m N).toReal := ENNReal.toReal_pos hI0.ne' h_index_6.ne
  have hd : 0 < ‖γ.det‖ := norm_pos_iff.2 hγ
  have := Real.log_nonpos (by positivity) hr
  rw [Real.log_mul h_intro_var_57.ne' hd.ne'] at this
  linarith

lemma exists_open_covering_element (hm : 0 < m) (hN : norm_structure_extended_scheme_height_properties m N) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Fin n → Fin n → ℂ, (∀ k, N (x k) < 1) ∧
      Real.exp (-Real.log (hermite_minimum_norm m N).toReal - ε) < ‖(Matrix.of x).det‖ := by
  have hI0 := hermite_minimum_positive hm hN
  have h_index_6 := hermite_minimum_finite hN
  have h_intro_var_57 : 0 < (hermite_minimum_norm m N).toReal := ENNReal.toReal_pos hI0.ne' h_index_6.ne
  have hc1 : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (ε / 2)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
  have hc : hermite_minimum_norm m N < hermite_minimum_norm m N * ENNReal.ofReal (Real.exp (ε / 2)) := by
    calc hermite_minimum_norm m N = 1 * hermite_minimum_norm m N := (one_mul _).symm
      _ < ENNReal.ofReal (Real.exp (ε / 2)) * hermite_minimum_norm m N := ENNReal.mul_lt_mul_left hI0.ne' h_index_6.ne hc1
      _ = _ := mul_comm _ _
  obtain ⟨γ₀, bdd_above_cond⟩ := iInf_lt_iff.1
    (show (⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, power_2 m N (γ k)) < _ from hc)
  obtain ⟨det_bound_divisibility, hP⟩ := iInf_lt_iff.1 bdd_above_cond
  set P := ∏ k, power_2 m N (γ₀ k) with h_p_def_4
  have height_bound_bilinear : ∀ k, 0 < power_2 m N (γ₀ k) := by
    intro k
    refine ENNReal.rpow_pos (hN.pos _ ?_) (hN.finite _).ne
    intro h
    have := Matrix.det_eq_zero_of_row_eq_zero (A := γ₀) k (fun j => by rw [show γ₀ k j = (γ₀ k) j from rfl, h]; rfl)
    rw [det_bound_divisibility] at this; exact one_ne_zero this
  have h_power_finite : ∀ k, power_2 m N (γ₀ k) < ⊤ := fun k =>
    ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2) (hN.finite _).ne
  have h_row : ∀ k, 0 < (power_2 m N (γ₀ k)).toReal := fun k => ENNReal.toReal_pos (height_bound_bilinear k).ne' (h_power_finite k).ne
  have h_bound_56 : P < ⊤ := ENNReal.prod_lt_top fun k _ => h_power_finite k
  have h_t_3 : P.toReal = ∏ k, (power_2 m N (γ₀ k)).toReal := ENNReal.toReal_prod _ _
  have hq_inv : 0 < P.toReal := by rw [h_t_3]; exact Finset.prod_pos fun k _ => h_row k
  have h_bound_exp : P.toReal < (hermite_minimum_norm m N).toReal * Real.exp (ε / 2) := by
    have := (ENNReal.toReal_lt_toReal h_bound_56.ne (ENNReal.mul_ne_top h_index_6.ne ENNReal.ofReal_ne_top)).2 hP
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  set θ := Real.exp (-(ε / (2 * (n + 1)))) with hθ
  have h_siegel_exists : 0 < θ := Real.exp_pos _
  have h_theta_le_bound : θ < 1 := by
    have : 0 < ε / (2 * (n + 1)) := by positivity
    calc θ < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have h_bounded_dependence_19 : Real.exp (-(ε / 2)) < θ ^ n := by
    rw [hθ, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.2
    have h2 : (n : ℝ) * (ε / (2 * (n + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  let r : Fin n → ℝ := fun k => θ / (power_2 m N (γ₀ k)).toReal
  have hr0 : ∀ k, 0 < r k := fun k => div_pos h_siegel_exists (h_row k)
  refine ⟨fun k => ((r k : ℝ) : ℂ) • γ₀ k, fun k => ?_, ?_⟩
  · have h_submodule_pow_le : power_2 m N (((r k : ℝ) : ℂ) • γ₀ k) = ENNReal.ofReal θ := by
      rw [powered_norm_smul m hm N hN.smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hr0 k).le,
        ← ENNReal.ofReal_toReal (h_power_finite k).ne, ← ENNReal.ofReal_mul (hr0 k).le]
      congr 1
      exact div_mul_cancel₀ θ (h_row k).ne'
    rw [← powered_norm_pow_recovers m hm N, h_submodule_pow_le]
    exact ENNReal.rpow_lt_one ((ENNReal.ofReal_lt_one).2 h_theta_le_bound) (by positivity)
  · have hdx : (Matrix.of fun k => ((r k : ℝ) : ℂ) • γ₀ k).det = (∏ k, ((r k : ℝ) : ℂ)) * γ₀.det := by
      rw [← Matrix.det_mul_column]
      rfl
    rw [hdx, det_bound_divisibility, mul_one, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (hr0 _).le]
    have H_product_rule : ∏ k, r k = θ ^ n / P.toReal := by
      simp only [r]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h_t_3]
    rw [H_product_rule, lt_div_iff₀ hq_inv, Real.exp_sub, Real.exp_neg, Real.exp_log h_intro_var_57]
    have hA : (Real.exp ε)⁻¹ * Real.exp (ε / 2) = Real.exp (-(ε / 2)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    calc (hermite_minimum_norm m N).toReal⁻¹ / Real.exp ε * P.toReal
        < (hermite_minimum_norm m N).toReal⁻¹ / Real.exp ε * ((hermite_minimum_norm m N).toReal * Real.exp (ε / 2)) := by
          gcongr
      _ = Real.exp (-(ε / 2)) := by
          have := h_intro_var_57.ne'
          have := (Real.exp_pos ε).ne'
          rw [← hA]; field_simp
      _ < θ ^ n := h_bounded_dependence_19

end hermite_minimum_norms

open hermite_minimum_norms in
theorem hermite_minimum_norms : hermitian_invariant_properties_alias := by
  intro m n N hm hN
  refine ⟨hermite_minimum_positive hm hN, hermite_minimum_finite hN, fun a ha => hermite_minimum_scaling a ha, norm_star_equality,
    fun γ hγ h1 => det_log_upper_bound hm hN γ hγ h1, ?_⟩
  intro L _ τ hi ε hε
  obtain ⟨x, h_alpha_coord_eq, hxd⟩ := exists_open_covering_element hm hN ε hε
  have hU : IsOpen ((⋂ k, {x : Fin n → Fin n → ℂ | N (x k) < 1}) ∩
      {x | Real.exp (-Real.log (hermite_minimum_norm m N).toReal - ε) < ‖(Matrix.of x).det‖}) := by
    apply IsOpen.inter
    · exact isOpen_iInter_of_finite fun k =>
        isOpen_lt (hN.continuous.comp (continuous_apply k)) continuous_const
    · exact isOpen_lt continuous_const (continuous_norm.comp
        (Continuous.matrix_det (A := fun x : Fin n → Fin n → ℂ => Matrix.of x) continuous_id))
  obtain ⟨y, hy, hyU⟩ := (matrix_entries_dense τ hi).exists_mem_open hU ⟨x, Set.mem_iInter.2 h_alpha_coord_eq, hxd⟩
  choose g hg using hy
  have det_bound_divisibility : τ (Matrix.of g).det = (Matrix.of y).det := by
    rw [RingHom.map_det]; congr 1; ext k j; simp [hg]
  have hpos : 0 < ‖τ (Matrix.of g).det‖ := by rw [det_bound_divisibility]; exact (Real.exp_pos _).trans hyU.2
  refine ⟨Matrix.of g, ?_, fun k => ?_, ?_⟩
  · intro h; rw [h, map_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  · have e : (fun j => τ (Matrix.of g k j)) = y k := by funext j; simp [hg]
    rw [e]; exact (Set.mem_iInter.1 hyU.1 k).le
  · have := (Real.lt_log_iff_exp_lt hpos).2 (by rw [det_bound_divisibility]; exact hyU.2)
    linarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
