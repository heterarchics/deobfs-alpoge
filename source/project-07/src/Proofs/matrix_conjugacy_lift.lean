module

public import Proofs.matrix_lift_mod_p
public import Proofs.trace_adjugate_vanishing
public import Proofs.matrix_intertwining_existence
public import Proofs.sl2_fixed_point_conjugation
public import Proofs.quadratic_form_composition
public import Proofs.lattice_reduction_mod_p
public import Proofs.sl2z_adjugate_identities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped UpperHalfPlane MatrixGroups

namespace sl2z_matrix_congruence

private lemma positive_D_lt_p_ne_zero_mod_p {p : ℕ} {D : ℤ} (h0 : 0 < D) (hp : D < p) :
    (D : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact h0.ne' (Int.eq_zero_of_dvd_of_nonneg_of_lt h0.le hp h)

private lemma product_bound_three_D {D x y L : ℤ} (hD : 0 < D) (h_factorization_9 : D = x * y)
    (hx : 3 * x ^ 2 ≤ L) (hy : 3 * y ^ 2 ≤ L) : 3 * D ≤ L := by
  have h0 : 0 ≤ L := le_trans (by positivity) hx
  have h : (3 * D) ^ 2 ≤ L ^ 2 := by
    rw [h_factorization_9]
    nlinarith [mul_le_mul hx hy (by positivity) h0]
  nlinarith

theorem lift_conjugacy_mod_p_to_integer_matrix {p : ℕ} (hp : p.Prime) {l : ℕ}
    (ring_equiv_mul_div_identity : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hs₁ : ∀ s : ℤ, A₁ ≠ s • 1) (hs₂ : ∀ s : ℤ, A₂ ≠ s • 1)
    {τ₁ τ₂ : ℍ} (hτ₁ : perm_preserves_agreement_sets A₁ τ₁ τ₁) (hτ₂ : perm_preserves_agreement_sets A₂ τ₂ τ₂)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_psi_eq_phi : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, perm_preserves_agreement_sets X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → bounded_matrix_condition_valuation_height_bounds_5 ψ ((k : ℤ) • X₀) := by
  have := Fact.mk hp
  have hl : 1 ≤ l := by
    have h := hτ₁.1
    rw [hA₁] at h
    exact_mod_cast h
  have l_eq_x : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp_eq : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  have h_pow_lt_p : 81 * l ^ 4 < p := by
    have h := pow_lt_pow_left₀ ring_equiv_mul_div_identity (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    rw [hp_eq] at h
    have e : (3 * (l : ℝ)) ^ 4 = 81 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * l ^ 4 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h'
  have diophantine_approximation_property_holds_integral_extension_auto : ∀ k : ℕ, (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → 81 * k ^ 4 * l ^ 4 ≤ p := by
    intro k hk
    have h1 : (k : ℝ) * (3 * l) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := (le_div_iff₀ (by linarith)).mp hk
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [hp_eq] at h2
    have e : ((k : ℝ) * (3 * l)) ^ 4 = 81 * (k : ℝ) ^ 4 * (l : ℝ) ^ 4 := by ring
    have h' : ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) ≤ p := by push_cast; linarith
    exact_mod_cast h'
  have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
  have h_l_pow_bound : 81 * (l : ℤ) ^ 4 < p := by exact_mod_cast h_pow_lt_p
  have log_4_le_3 : (l : ℤ) ≤ (l : ℤ) ^ 4 := le_self_pow₀ hl' (by norm_num)
  have l_lower_bound : (l : ℤ) ^ 2 ≤ (l : ℤ) ^ 4 := pow_le_pow_right₀ hl' (by norm_num)
  have l_sq_lt_p : 16 * l ^ 2 < 3 * p := by
    have : 16 * (l : ℤ) ^ 2 < 3 * p := by linarith
    exact_mod_cast this
  have hd₁ := (fixed_point_non_scalar_consequences hs₁ hτ₁).2
  have hd₂ := (fixed_point_non_scalar_consequences hs₂ hτ₂).2
  rw [hA₁] at hd₁
  rw [hA₂] at hd₂
  have pred_trace : A₁.trace = A₂.trace := by
    have e1 : (ψ.adjugate * (ψ * A₁.map ((↑) : ℤ → ZMod p))).trace =
        ψ.det * (A₁.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have e2 : (ψ.adjugate * (A₂.map ((↑) : ℤ → ZMod p) * ψ)).trace =
        ψ.det * (A₂.map ((↑) : ℤ → ZMod p)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [h_psi_eq_phi, e2] at e1
    have infimum_related_value : ((A₁.trace : ℤ) : ZMod p) = A₂.trace := by
      have := mul_left_cancel₀ hψ e1
      simpa [Matrix.trace_fin_two] using this.symm
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp infimum_related_value
    have hsq : (A₂.trace - A₁.trace) ^ 2 < (p : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (A₂.trace + A₁.trace),
        le_self_pow₀ (by linarith : (1 : ℤ) ≤ p) (by norm_num : 2 ≠ 0)]
    have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt_of_sq_lt_sq hsq (by positivity))
    linarith
  obtain ⟨g₁, hB₁, hc₁, h_factorial_bound_2⟩ := conjugate_to_lower_left_nonzero hs₁ hτ₁
  obtain ⟨g₂, hB₂, hc₂, h_lower_left_nonzero⟩ := conjugate_to_lower_left_nonzero hs₂ hτ₂
  obtain ⟨B₁, h_b_eq⟩ : ∃ B, B = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * A₁ *
      ((g₁⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨B₂, hb_eq⟩ : ∃ B, B = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * A₂ *
      ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := ⟨_, rfl⟩
  obtain ⟨σ₁, h_growth_2⟩ : ∃ σ : ℍ, σ = g₁ • τ₁ := ⟨_, rfl⟩
  obtain ⟨σ₂, h_sigma_7⟩ : ∃ σ : ℍ, σ = g₂ • τ₂ := ⟨_, rfl⟩
  rw [← h_b_eq, ← h_growth_2] at hB₁
  rw [← h_b_eq] at hc₁ h_factorial_bound_2
  rw [← hb_eq, ← h_sigma_7] at hB₂
  rw [← hb_eq] at hc₂ h_lower_left_nonzero
  rw [hA₁] at h_factorial_bound_2
  rw [hA₂] at h_lower_left_nonzero
  have h_det_eq_4 : B₁.det = l := by
    rw [h_b_eq, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₁]
  have b2_det_eq_l : B₂.det = l := by
    rw [hb_eq, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one, hA₂]
  have trace_eq : B₁.trace = A₁.trace := by
    rw [h_b_eq, Matrix.trace_mul_cycle, sl2z_inverse_mul_self, Matrix.one_mul]
  have h_trace_eq_6 : B₂.trace = A₂.trace := by
    rw [hb_eq, Matrix.trace_mul_cycle, sl2z_inverse_mul_self, Matrix.one_mul]
  have hG₁ : perm_preserves_agreement_sets (g₁ : Matrix (Fin 2) (Fin 2) ℤ) τ₁ σ₁ := by
    rw [h_growth_2]
    exact sl2z_action_satisfies_relation g₁ τ₁
  have hH₂ : perm_preserves_agreement_sets ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) σ₂ τ₂ := by
    rw [h_sigma_7]
    have h := sl2z_action_satisfies_relation g₂⁻¹ (g₂ • τ₂)
    rwa [inv_smul_smul] at h
  have h_witt_eval_exists : ∀ {M Y' : Matrix (Fin 2) (Fin 2) ℤ}, perm_preserves_agreement_sets Y' σ₁ σ₂ →
      Y' * B₁ = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * M *
        ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' →
      ∃ Y : Matrix (Fin 2) (Fin 2) ℤ, perm_preserves_agreement_sets Y τ₁ τ₂ ∧ Y * A₁ = M * Y ∧ Y.det = Y'.det := by
    intro M Y' hC hA
    refine ⟨((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Y' *
      (g₁ : Matrix (Fin 2) (Fin 2) ℤ), ?_,
      sl2z_conjugation_rearrangement g₁ g₂ (by rw [h_b_eq] at hA; exact hA), ?_⟩
    · rw [Matrix.mul_assoc]
      exact perm_preserves_agreement_sets.mul hH₂ (perm_preserves_agreement_sets.mul hC hG₁)
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
  have hq : ∀ {B : Matrix (Fin 2) (Fin 2) ℤ} {σ : ℍ}, perm_preserves_agreement_sets B σ σ →
      ((B 1 0 : ℂ) * σ + B 1 1) ^ 2 - ((B 0 0 : ℂ) + B 1 1) * ((B 1 0 : ℂ) * σ + B 1 1) +
        ((B 0 0 : ℂ) * B 1 1 - B 0 1 * B 1 0) = 0 := by
    intro B σ hB
    linear_combination (-(B 1 0 : ℂ)) * hB.2
  have krull_dim_bound : B₁.trace = B₂.trace := trace_eq.trans (pred_trace.trans h_trace_eq_6.symm)
  have trdeg_bound : (B₁ 0 0 : ℂ) + B₁ 1 1 = B₂ 0 0 + B₂ 1 1 := by
    have h := krull_dim_bound
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at h
    exact_mod_cast h
  have h_det_map : (B₁ 0 0 : ℂ) * B₁ 1 1 - B₁ 0 1 * B₁ 1 0 = B₂ 0 0 * B₂ 1 1 - B₂ 0 1 * B₂ 1 0 := by
    have h := h_det_eq_4.trans b2_det_eq_l.symm
    rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
    exact_mod_cast h
  have H_product_rule : ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 - (B₂ 1 0 * σ₂ + B₂ 1 1)) *
      ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 + (B₂ 1 0 * σ₂ + B₂ 1 1) - (B₂ 0 0 + B₂ 1 1)) = 0 := by
    linear_combination hq hB₁ - hq hB₂ + ((B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1) * trdeg_bound - h_det_map
  rcases mul_eq_zero.mp H_product_rule with h | h
  ·
    have homogeneous_form_eval_diophantine_approximation_main_2 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = B₂ 1 0 * σ₂ + B₂ 1 1 := by linear_combination h
    obtain ⟨Y', h_y_prime, h_obtain_var, h_last⟩ :=
      matrix_intertwining_existence (h_det_eq_4.trans b2_det_eq_l.symm) krull_dim_bound homogeneous_form_eval_diophantine_approximation_main_2 hc₁
    obtain ⟨Y, h_second_3, y_in_z_set, det_is_unit⟩ := h_witt_eval_exists (M := A₂) h_obtain_var (by rw [← hb_eq]; exact h_y_prime)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [det_is_unit]
      exact product_bound_three_D h_obtain_var.1 h_last h_factorial_bound_2 h_lower_left_nonzero
    obtain ⟨X₀, h_x0_prop, ⟨c, -, hc⟩, witness_obtained⟩ :=
      lift_mod_p_intertwiner hp l_sq_lt_p hA₁ hd₁ hτ₁ h_second_3 h3 y_in_z_set hψ h_psi_eq_phi
    exact ⟨X₀, h_x0_prop, fun k from_membership hk =>
      lattice_reduction_mod_p hp hl from_membership (diophantine_approximation_property_holds_integral_extension_auto k hk) h_x0_prop.1 (Or.inr ⟨⟨c, hc⟩, witness_obtained⟩)⟩
  ·
    have homogeneous_form_eval_diophantine_approximation_main_2 : (B₁ 1 0 : ℂ) * σ₁ + B₁ 1 1 = (B₂.adjugate 1 0 : ℂ) * σ₂ + B₂.adjugate 1 1 := by
      rw [Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination h
    have h_adj_det : B₁.det = B₂.adjugate.det := by
      rw [Matrix.det_adjugate, Fintype.card_fin, h_det_eq_4, b2_det_eq_l]
      norm_num
    have h_trace_eq : B₁.trace = B₂.adjugate.trace := by
      rw [krull_dim_bound, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
      simp [add_comm]
    obtain ⟨Y', h_y_prime, h_obtain_var, h_last⟩ := matrix_intertwining_existence h_adj_det h_trace_eq homogeneous_form_eval_diophantine_approximation_main_2 hc₁
    obtain ⟨Y, h_second_3, y_in_z_set, det_is_unit⟩ := h_witt_eval_exists (M := A₂.adjugate) h_obtain_var
      (by rw [← sl2z_adjugate_conjugation, ← hb_eq]; exact h_y_prime)
    have h3 : 3 * Y.det ≤ 4 * l := by
      rw [det_is_unit]
      refine product_bound_three_D h_obtain_var.1 h_last h_factorial_bound_2 ?_
      simpa [Matrix.adjugate_fin_two] using h_lower_left_nonzero
    have h2 : (2 : ZMod p) ≠ 0 := by
      have : ((2 : ℤ) : ZMod p) ≠ 0 := positive_D_lt_p_ne_zero_mod_p (by norm_num) (by linarith)
      exact_mod_cast this
    have h_map_product_eq : Y.map ((↑) : ℤ → ZMod p) * A₁.map ((↑) : ℤ → ZMod p) =
        ((A₂.map ((↑) : ℤ → ZMod p)).trace • 1 - A₂.map ((↑) : ℤ → ZMod p)) *
          Y.map ((↑) : ℤ → ZMod p) := by
      have e := congrArg (Int.castRingHom (ZMod p)).mapMatrix y_in_z_set
      rw [map_mul, map_mul, RingHom.map_adjugate, adjugate_2x2_formula] at e
      simpa using e
    have hB : (2 • A₂.map ((↑) : ℤ → ZMod p) -
        (A₂.map ((↑) : ℤ → ZMod p)).trace • 1).det ≠ 0 := by
      rw [det_2N_minus_trace_identity]
      have det_elim_matrix : (A₂.map ((↑) : ℤ → ZMod p)).det = ((A₂.det : ℤ) : ZMod p) := by
        simp [Matrix.det_fin_two]
      have h_trace_eq_5 : (A₂.map ((↑) : ℤ → ZMod p)).trace = ((A₂.trace : ℤ) : ZMod p) := by
        simp [Matrix.trace_fin_two]
      rw [det_elim_matrix, h_trace_eq_5, hA₂]
      have := positive_D_lt_p_ne_zero_mod_p (p := p)
        (by linarith : 0 < 4 * (l : ℤ) - A₂.trace ^ 2) (by nlinarith [sq_nonneg A₂.trace])
      push_cast at this ⊢
      exact this
    have h_trace_zero := Matrix.matrix_trace_adjugate_zero h2 hψ h_psi_eq_phi h_map_product_eq hB
    exact ⟨Y, h_second_3, fun k from_membership hk =>
      lattice_reduction_mod_p hp hl from_membership (diophantine_approximation_property_holds_integral_extension_auto k hk) h_second_3.1 (Or.inl ⟨h_trace_zero, h3⟩)⟩

end sl2z_matrix_congruence
