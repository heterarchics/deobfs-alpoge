module
public import Proofs.padic_conjugate_relation
import Proofs.sl2z_modular_forms
import Proofs.eisenstein_series_identities

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Topology

variable {p : ℕ} [Fact p.Prime]

def rotation_matrix (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 1]

private lemma matrix_determined_by_action_valuation_height_bounds_5_2 {ι : Type*} [Fintype ι] (hι : Fintype.card ι < p)
    (U : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ a, a ≠ 0 → ∃ i, M *ᵥ a = U i *ᵥ a) : ∃ i, M = U i := by
  choose f hf using fun t : ZMod p => h ![1, t] (fun e => by simpa using congrFun e 0)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rwa [ZMod.card])
  refine ⟨f s, ?_⟩
  have hs := hf s
  have ht := e ▸ hf t
  have row : ∀ i, M i 0 = U (f s) i 0 ∧ M i 1 = U (f s) i 1 := by
    intro i
    have a := congrFun hs i
    have b := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at a b
    have h1 : M i 1 = U (f s) i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination a - b)
    exact ⟨by linear_combination a - s * h1, h1⟩
  ext i j
  fin_cases j
  · exact (row i).1
  · exact (row i).2

theorem exp_two_pi_i_over_three_eq_rho : Complex.exp (2 * π * Complex.I / 3) = (ρ : ℂ) := by
  have h : (2 * π * Complex.I / 3 : ℂ) = ((π - π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num [ρ]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [ρ]

private lemma modular_group_ST_action (τ : ℍ) :
    (((ModularGroup.S * ModularGroup.T) • τ : ℍ) : ℂ) = -((τ : ℂ) + 1)⁻¹ := by
  rw [mul_smul, modular_S_smul, modular_T_smul]
  simp only [coe_vadd, Complex.ofReal_one, inv_neg, add_comm]

private lemma rho_plus_one_ne_zero : (ρ : ℂ) + 1 ≠ 0 := fun h =>
  pow_ne_zero 2 ρ.ne_zero (by linear_combination ρ_sq - h)

private lemma rho_squared_ne_one : (ρ : ℂ) ^ 2 ≠ 1 := fun h => by
  have h1 : (ρ : ℂ) = -2 := by linear_combination ρ_sq - h
  have h2 := ρ_sq
  rw [h1] at h2
  norm_num at h2

private lemma st_product_fixes_rho : (ModularGroup.S * ModularGroup.T) • ρ = ρ := by
  ext
  rw [modular_group_ST_action]
  have := rho_plus_one_ne_zero
  field_simp
  linear_combination -ρ_sq

private lemma st_matrix_reduction_mod_p :
    (ModularGroup.S * ModularGroup.T).1.map ((↑) : ℤ → ZMod p) = rotation_matrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation_matrix, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma adjugate_times_matrix_is_identity (u : Fin 2 → ZMod p) :
    rotation_matrix p *ᵥ (rotation_matrix p).adjugate *ᵥ u = u := by
  rw [mulVec_mulVec, mul_adjugate]
  simp [rotation_matrix, det_fin_two]

private lemma st_j_invariant_shift : sigma_denominator (ModularGroup.S * ModularGroup.T) ρ = ρ + 1 := by
  simp [sigma_denominator, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma j_invariant_zero_at_special_point : eisenstein_g2_scaled ρ = 0 := by
  have h := (eisenstein_series_transformation (ModularGroup.S * ModularGroup.T) ρ).1
  rw [st_product_fixes_rho, st_j_invariant_shift] at h
  refine (mul_eq_zero.1 (?_ : ((ρ : ℂ) ^ 2 - 1) * eisenstein_g2_scaled ρ = 0)).resolve_left
    (sub_ne_zero.2 rho_squared_ne_one)
  linear_combination -h - eisenstein_g2_scaled ρ * ((ρ : ℂ) ^ 2 + 3 * ρ + 1) * ρ_sq

private lemma weight4_eisenstein_nonvanishing : eisenstein_g3_scaled ρ ≠ 0 := fun h =>
  discriminant_nonzero_valuation_height_bounds_5_3 ρ (by simp [discriminant_j_invariant, h, j_invariant_zero_at_special_point])

private lemma theta_negation_symmetry_valuation_height_bounds_5 (u : Fin 2 → ZMod p) (τ : ℍ) : weierstrass_p_at_lattice_point p (-u) τ = weierstrass_p_at_lattice_point p u τ := by
  have h := division_polynomial_transformation p (-1) u τ
  have hM : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, ModularGroup.SL_neg_smul, one_smul, neg_mulVec, one_mulVec] at h
  simpa [sigma_denominator] using h

private lemma theta_adjugate_scaling (u : Fin 2 → ZMod p) :
    weierstrass_p_at_lattice_point p ((rotation_matrix p).adjugate *ᵥ u) ρ = (ρ : ℂ) ^ 2 * weierstrass_p_at_lattice_point p u ρ := by
  have h := division_polynomial_transformation p (ModularGroup.S * ModularGroup.T) ((rotation_matrix p).adjugate *ᵥ u) ρ
  rw [st_matrix_reduction_mod_p, adjugate_times_matrix_is_identity, st_product_fixes_rho, st_j_invariant_shift] at h
  rw [h]
  linear_combination (-weierstrass_p_at_lattice_point p ((rotation_matrix p).adjugate *ᵥ u) ρ * ((ρ : ℂ) ^ 2 + ρ - 1)) * ρ_sq

private lemma theta_equal_implies_up_to_sign (hS : distinct_vectors_ratio_approximation) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : weierstrass_p_at_lattice_point p a ρ = weierstrass_p_at_lattice_point p b ρ) : a = b ∨ a = -b := by
  by_contra kernel_nonzero
  rw [not_or] at kernel_nonzero
  exact (hS p a b ha hb kernel_nonzero.1 kernel_nonzero.2).1 ρ h

private lemma adjugate_preserves_nonzero {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    (rotation_matrix p).adjugate *ᵥ u ≠ 0 := fun h =>
  hu (by rw [← adjugate_times_matrix_is_identity u, h, mulVec_zero])

private lemma theta_nonvanishing_valuation_height_bounds_5 (hS : distinct_vectors_ratio_approximation) (hp : 3 < p) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : weierstrass_p_at_lattice_point p u ρ ≠ 0 := by
  intro h0
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)))
      (by omega)
  have key : u 0 = 0 → u 1 = 0 → False := fun h0 h1 =>
    hu (by ext i; fin_cases i <;> simp [h0, h1])
  have h_rotation_invariant : (rotation_matrix p).adjugate *ᵥ u = ![u 0 + u 1, -u 0] := by
    ext i
    fin_cases i <;> simp [rotation_matrix, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  rcases theta_equal_implies_up_to_sign hS (adjugate_preserves_nonzero hu) hu
    (by rw [theta_adjugate_scaling, h0, mul_zero]) with e | e <;> rw [h_rotation_invariant] at e
  · have e0 : u 0 + u 1 = u 0 := congrFun e 0
    have e1 : -u 0 = u 1 := congrFun e 1
    exact key (by linear_combination -e1 - e0) (by linear_combination e0)
  · have e0 : u 0 + u 1 = -u 0 := congrFun e 0
    have e1 : -u 0 = -u 1 := congrFun e 1
    have h : u 0 = 0 := mul_left_cancel₀ h3 (by linear_combination e0 - e1)
    exact key h (by linear_combination e1 + h)

def powers_of_st_with_sign (p : ℕ) (i : Bool × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  if i.1 then -rotation_matrix p ^ i.2.val else rotation_matrix p ^ i.2.val

private lemma adjugate_negation (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (-M).adjugate = -M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

theorem classification_of_theta_preserving_matrices (hS : distinct_vectors_ratio_approximation) (hp : 6 < p) (h : GL (Fin 2) (ZMod p))
    (hh : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      scaled_weierstrass_triple 2 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = scaled_weierstrass_triple 2 p u ρ) :
    ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = powers_of_st_with_sign p i := by
  have hadj : ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = (powers_of_st_with_sign p i).adjugate := by
    refine matrix_determined_by_action_valuation_height_bounds_5_2 (by simpa using hp) _ _ fun u hu => ?_
    have hu' := adjugate_mul_vec_nonzero h hu
    have h3 := hh u hu
    simp only [scaled_weierstrass_triple, div_left_inj' (discriminant_nonzero_valuation_height_bounds_5_3 ρ),
      mul_right_inj' weight4_eisenstein_nonvanishing] at h3
    have p_j_eq_two_false : ∀ j : Fin 3, (rotation_matrix p ^ j.val).adjugate *ᵥ u ≠ 0 →
        weierstrass_p_at_lattice_point p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ =
          weierstrass_p_at_lattice_point p ((rotation_matrix p ^ j.val).adjugate *ᵥ u) ρ →
        ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u =
          (powers_of_st_with_sign p i).adjugate *ᵥ u := by
      intro j hj e
      rcases theta_equal_implies_up_to_sign hS hu' hj e with e' | e'
      · exact ⟨(false, j), by simpa [powers_of_st_with_sign] using e'⟩
      · exact ⟨(true, j), by rw [e', powers_of_st_with_sign, ite_eq_left rfl, adjugate_negation, neg_mulVec]⟩
    have hsq : (rotation_matrix p ^ 2).adjugate *ᵥ u =
        (rotation_matrix p).adjugate *ᵥ (rotation_matrix p).adjugate *ᵥ u := by
      rw [sq, adjugate_mul_distrib, mulVec_mulVec]
    generalize hx : weierstrass_p_at_lattice_point p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = x at h3 p_j_eq_two_false
    have hfac : (x - weierstrass_p_at_lattice_point p u ρ) * (x - (ρ : ℂ) ^ 2 * weierstrass_p_at_lattice_point p u ρ) *
        (x - (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * weierstrass_p_at_lattice_point p u ρ)) = 0 := by
      generalize weierstrass_p_at_lattice_point p u ρ = y at h3
      have hr : (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * y) = ρ * y := by
        linear_combination y * ((ρ : ℂ) ^ 2 - ρ) * ρ_sq
      rw [hr]
      linear_combination h3 + (x - y) * (-x * y + y ^ 2 * ((ρ : ℂ) - 1)) * ρ_sq
    rcases mul_eq_zero.1 hfac with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact p_j_eq_two_false 0 (by simpa using hu) (by simpa using sub_eq_zero.1 e)
      · exact p_j_eq_two_false 1 (by simpa using adjugate_preserves_nonzero hu)
          (by rw [Fin.val_one, pow_one, theta_adjugate_scaling]; exact sub_eq_zero.1 e)
    · refine p_j_eq_two_false 2 ?_ ?_
      · change (rotation_matrix p ^ 2).adjugate *ᵥ u ≠ 0
        rw [hsq]
        exact adjugate_preserves_nonzero (adjugate_preserves_nonzero hu)
      · change x = weierstrass_p_at_lattice_point p ((rotation_matrix p ^ 2).adjugate *ᵥ u) ρ
        rw [hsq, theta_adjugate_scaling, theta_adjugate_scaling]
        exact sub_eq_zero.1 e
  obtain ⟨i, hi⟩ := hadj
  refine ⟨i, ?_⟩
  simpa [adjugate_adjugate] using congrArg adjugate hi

theorem theta_analytic_at_rho (hE : existence_of_beta_sequence_valuation_height_bounds_5) (i : Fin 3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : AnalyticAt ℂ (fun z => scaled_weierstrass_triple i p u (ofComplex z)) (ρ : ℂ) := by
  obtain ⟨β, -, hβ, -⟩ := hE i p u hu
  have hM : (power_of_twelve_p i p : ℂ) ≠ 0 := by
    simp [power_of_twelve_p, (Fact.out : p.Prime).ne_zero]
  have h := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos)
  have h' := (analyticAt_const (v := (power_of_twelve_p i p : ℂ)⁻¹)).mul h
  convert h' using 1
  funext z
  simp [hM]

omit [Fact p.Prime] in
theorem theta_level_zero_vanishes (u : Fin 2 → ZMod p) : scaled_weierstrass_triple 0 p u ρ = 0 := by
  simp [scaled_weierstrass_triple, j_invariant_zero_at_special_point]

noncomputable def eigenvalue_derivative (u : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => scaled_weierstrass_triple 0 p u (ofComplex z)) (ρ : ℂ)

theorem eigenvalue_derivative_nonzero (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hS : distinct_vectors_ratio_approximation) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    (hR : theta_cubic_identities) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (hp : 3 < p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    eigenvalue_derivative u ≠ 0 := by
  have hj : modular_j_invariant_ratio ρ = 0 := by simp [← left_kernel_of_one_minus_eps ρ, j_invariant_ratio, j_invariant_zero_at_special_point]
  have h3 : analyticOrderAt (fun z => modular_j_invariant_ratio (ofComplex z)) (ρ : ℂ) = 3 := by simpa [hj] using hO ρ
  have h_val_lt_one_3 : AnalyticAt ℂ (fun z => modular_j_invariant_ratio (ofComplex z)) (ρ : ℂ) := by
    by_contra hn
    rw [analyticOrderAt_eq_zero.2 (Or.inl hn)] at h3
    exact absurd h3 (by norm_num)
  have h0 := theta_analytic_at_rho hE 0 hu
  have h2 := theta_analytic_at_rho hE 2 hu
  have h_analytic_at_5 : AnalyticAt ℂ (fun z => modular_j_invariant_ratio (ofComplex z) - 1728) (ρ : ℂ) := h_val_lt_one_3.sub analyticAt_const
  have hrel : (fun z => scaled_weierstrass_triple 0 p u (ofComplex z)) ^ 3 = (fun z => modular_j_invariant_ratio (ofComplex z)) *
      (fun z => modular_j_invariant_ratio (ofComplex z) - 1728) * fun z => scaled_weierstrass_triple 2 p u (ofComplex z) :=
    funext fun z => (hR p u (ofComplex z)).2
  have add_order_eq_n := congrArg (analyticOrderAt · (ρ : ℂ)) hrel
  have e1 : analyticOrderAt (fun z => modular_j_invariant_ratio (ofComplex z) - 1728) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by simp [hj]))
  have e2 : analyticOrderAt (fun z => scaled_weierstrass_triple 2 p u (ofComplex z)) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by
      simp [scaled_weierstrass_triple, weight4_eisenstein_nonvanishing, discriminant_nonzero_valuation_height_bounds_5_3, theta_nonvanishing_valuation_height_bounds_5 hS hp hu]))
  simp only [analyticOrderAt_pow h0, analyticOrderAt_mul (h_val_lt_one_3.mul h_analytic_at_5) h2,
    analyticOrderAt_mul h_val_lt_one_3 h_analytic_at_5, h3, e1, e2, add_zero] at add_order_eq_n
  intro hd
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => scaled_weierstrass_triple 0 p u (ofComplex z)) (ρ : ℂ) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · simp [theta_level_zero_vanishes]
    · rw [iteratedDeriv_one]
      exact hd
  have := nsmul_le_nsmul_right hle 3
  rw [add_order_eq_n] at this
  exact absurd this (by decide)

private lemma eta_function_derivative_negation_symmetry (u : Fin 2 → ZMod p) : eigenvalue_derivative (-u) = eigenvalue_derivative u := by
  simp only [eigenvalue_derivative, scaled_weierstrass_triple, theta_negation_symmetry_valuation_height_bounds_5]

private lemma eta_function_derivative_adjugate_scaling (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : eigenvalue_derivative ((rotation_matrix p).adjugate *ᵥ u) = (ρ : ℂ) ^ 2 * eigenvalue_derivative u := by
  have hfix : -((ρ : ℂ) + 1)⁻¹ = ρ := by rw [← modular_group_ST_action, st_product_fixes_rho]
  have opaque_X_property_from_group_data : HasDerivAt (fun z : ℂ => -(z + 1)⁻¹) ((ρ : ℂ) ^ 2) ρ := by
    refine (((hasDerivAt_id (ρ : ℂ)).add_const 1).inv rho_plus_one_ne_zero).neg.congr_deriv ?_
    conv_rhs => rw [← hfix]
    simp [neg_div]
  have hout : HasDerivAt (fun z => scaled_weierstrass_triple 0 p u (ofComplex z)) (eigenvalue_derivative u)
      (-((ρ : ℂ) + 1)⁻¹) := by
    rw [hfix]
    exact (theta_analytic_at_rho hE 0 hu).differentiableAt.hasDerivAt
  have heq : (fun z => scaled_weierstrass_triple 0 p ((rotation_matrix p).adjugate *ᵥ u) (ofComplex z)) =ᶠ[𝓝 (ρ : ℂ)]
      (fun z => scaled_weierstrass_triple 0 p u (ofComplex z)) ∘ fun z : ℂ => -(z + 1)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos] with z hz
    have h := hW 0 p (ModularGroup.S * ModularGroup.T) ((rotation_matrix p).adjugate *ᵥ u) ⟨z, hz⟩
    rw [st_matrix_reduction_mod_p, adjugate_times_matrix_is_identity] at h
    rw [ofComplex_apply_of_im_pos hz, ← h, Function.comp_apply,
      show -(z + 1)⁻¹ = _ from (modular_group_ST_action ⟨z, hz⟩).symm, ofComplex_apply]
  rw [eigenvalue_derivative, heq.deriv_eq, (hout.comp (ρ : ℂ) opaque_X_property_from_group_data).deriv, mul_comm]

theorem eta_function_derivative_matrix_equivariance (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) {k : ℕ}
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ Y, w (-Y) = w Y)
    (h_rotation_invariant : ∀ Y, w (Y * rotation_matrix p) = (ρ : ℂ) ^ (2 * k) * w Y) (i : Bool × Fin 3)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    w Y * eigenvalue_derivative ((powers_of_st_with_sign p i).adjugate *ᵥ u) ^ k =
      w (Y * powers_of_st_with_sign p i) * eigenvalue_derivative u ^ k := by
  have house_pow_le_pow_house : ∀ j : ℕ, (rotation_matrix p ^ j).adjugate *ᵥ u ≠ 0 ∧
      w Y * eigenvalue_derivative ((rotation_matrix p ^ j).adjugate *ᵥ u) ^ k =
        w (Y * rotation_matrix p ^ j) * eigenvalue_derivative u ^ k := by
    intro j
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [pow_succ, adjugate_mul_distrib, ← mulVec_mulVec, eta_function_derivative_adjugate_scaling hW hE ih.1,
        ← Matrix.mul_assoc, h_rotation_invariant, mul_assoc, ← ih.2]
      exact ⟨adjugate_preserves_nonzero ih.1, by ring⟩
  unfold powers_of_st_with_sign
  split_ifs
  · rw [adjugate_negation, neg_mulVec, eta_function_derivative_negation_symmetry, Matrix.mul_neg, hw]
    exact (house_pow_le_pow_house _).2
  · exact (house_pow_le_pow_house _).2

end valuation_height_bounds_4
