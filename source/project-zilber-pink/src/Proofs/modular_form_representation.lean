import Mathlib
import Proofs.matrix_content_modular_forms
import Proofs.discriminant_cusp_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.J.modular_form_polynomial_j_invariant

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups Pointwise

noncomputable section


theorem e4_pow_n_constant_coefficient_one (n : ℕ) : (PowerSeries.coeff 0) (qExpansion 1 ⇑(E₄.pow n)) = 1 := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_zero_eq_constantCoeff,
    map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩, one_pow]

theorem modular_form_polynomial_representation_modular_form_polynomial_j_invariant : ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ,
    P.natDegree ≤ m ∧ ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) := by
  intro m
  induction m with
  | zero =>
    intro f
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (b := 0) (by simp) f)
    refine ⟨Polynomial.C c, by simp, fun τ => ?_⟩
    have h := congrFun hc τ
    simp only [coe_mcast, Function.const_apply] at h
    simp [h]
  | succ m ih =>
    intro f
    set c := (PowerSeries.coeff 0) (qExpansion 1 ⇑f) with hc
    let E : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (m + 1)))
    have h_special_derivation : ⇑E = ⇑(E₄.pow (3 * (m + 1))) := coe_mcast _ _
    let g : ModularForm 𝒮ℒ ((12 * (m + 1) : ℕ) : ℤ) := f - c • E
    have hg0 : (PowerSeries.coeff 0) (qExpansion 1 ⇑g) = 0 := by
      have h1 : ⇑g = ⇑f - ⇑(c • E) := rfl
      rw [h1, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • E),
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E,
        map_sub, PowerSeries.coeff_smul, h_special_derivation, e4_pow_n_constant_coefficient_one, smul_eq_mul, mul_one, ← hc, sub_self]
    let g' := CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)
    let h' : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) g'
    obtain ⟨P', total_coeff_degree, hP'⟩ := ih h'
    refine ⟨Polynomial.C c * Polynomial.X ^ (m + 1) + P', ?_, fun τ => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (total_coeff_degree.trans (Nat.le_succ m)))
      exact Polynomial.natDegree_C_mul_X_pow_le c (m + 1)
    · have hgt : g τ = discriminant τ * h' τ := by
        rw [show h' τ = g' τ from congrFun (coe_mcast _ _) τ,
          ModularForm.discriminant_mul_discriminantEquiv_apply, ModularForm.toCuspForm_apply]
      have hf : f τ = g τ + c * E τ := by
        show f τ = (f τ - c * E τ) + c * E τ
        ring
      have hE : E τ = (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ * discriminant τ) ^ (m + 1) := by
        rw [h_special_derivation, ModularForm.coe_pow, Pi.pow_apply, abc_analytic_foundation.j_times_discriminant_equals_e4_cubed_abc_analytic_foundation, ← pow_mul]
      rw [hf, hgt, hP' τ, hE]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring


def seq_E4_toM (n : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![((n + 1 : ℕ) : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of]; positivity)

def seq_E6_toM (n : ℕ) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (seq_E4_toM n)

theorem upper_triangular_matrix_real_explicit (n : ℕ) : (seq_E6_toM n : Matrix (Fin 2) (Fin 2) ℝ) = !![((n + 1 : ℕ) : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [seq_E6_toM, seq_E4_toM, Matrix.GeneralLinearGroup.map]

theorem upper_triangular_matrix_determinant (n : ℕ) : ((seq_E6_toM n).det : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, upper_triangular_matrix_real_explicit, Matrix.det_fin_two_of]; ring

theorem central_matrix_det_positive (n : ℕ) : 0 < ((seq_E6_toM n).det : ℝ) := by
  rw [upper_triangular_matrix_determinant]; positivity

instance stabilizer_is_valid (n : ℕ) : (ConjAct.toConjAct (seq_E6_toM n)⁻¹ • 𝒮ℒ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj 𝒮ℒ (seq_E4_toM n)⁻¹
  rwa [map_inv] at h

theorem central_matrix_upper_half_plane_action (n : ℕ) (w : ℍ) : ((seq_E6_toM n • w : ℍ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (w : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (central_matrix_det_positive n)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, upper_triangular_matrix_real_explicit]

theorem central_matrix_sigma_trivial (n : ℕ) (z : ℂ) : UpperHalfPlane.σ (seq_E6_toM n) z = z := by
  have h := central_matrix_det_positive n
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h
  simp [UpperHalfPlane.σ, h]

theorem central_matrix_denom_one (n : ℕ) (w : ℂ) : UpperHalfPlane.denom (seq_E6_toM n) w = 1 := by
  simp [UpperHalfPlane.denom, upper_triangular_matrix_real_explicit]

def cyclotomic_field_class (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ 11 * UpperHalfPlane.denom (γ⁻¹ : SL(2, ℤ)) τ ^ (-12 : ℤ)

theorem quotient_func_translate_eq_slash {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    quotientFunc (ModularForm.translate f (seq_E6_toM n))
        (⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧ :
          𝒮ℒ ⧸ (ConjAct.toConjAct (seq_E6_toM n)⁻¹ • 𝒮ℒ).subgroupOf 𝒮ℒ) τ =
      ((⇑f ∣[(12 : ℤ)] seq_E6_toM n) ∣[(12 : ℤ)] γ⁻¹) τ := by
  rw [quotientFunc_mk, ModularForm.coe_translate]
  show ((⇑f ∣[(12 : ℤ)] seq_E6_toM n) ∣[(12 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ)⁻¹) τ = _
  rw [← map_inv]
  rfl

theorem slash_expand_to_autofactor {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    ((⇑f ∣[(12 : ℤ)] seq_E6_toM n) ∣[(12 : ℤ)] γ⁻¹) τ =
      cyclotomic_field_class n γ τ * f (seq_E6_toM n • (γ⁻¹ • τ)) := by
  rw [ModularForm.SL_slash_apply, ModularForm.slash_apply, central_matrix_sigma_trivial, central_matrix_denom_one, upper_triangular_matrix_determinant, cyclotomic_field_class]
  have h : |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := abs_of_pos (by positivity)
  rw [h]
  norm_num
  ring

theorem slash_factor_nonzero (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : cyclotomic_field_class n γ τ ≠ 0 := by
  unfold cyclotomic_field_class
  refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

abbrev TransferData (n : ℕ) : Subgroup (GL (Fin 2) ℝ) := ConjAct.toConjAct (seq_E6_toM n)⁻¹ • 𝒮ℒ

abbrev good_bound_structure_approximation_hypotheses_valuation_definitions (n : ℕ) : Type := 𝒮ℒ ⧸ (TransferData n).subgroupOf 𝒮ℒ

def lie_adjugation_intertwining : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₄.pow 3)

def discriminant_modular_form_modular_form_polynomial_j_invariant : ModularForm 𝒮ℒ 12 := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

def descent_data_centralizer_adjoin_approximation (y : ℂ) : ModularForm 𝒮ℒ 12 := lie_adjugation_intertwining - y • discriminant_modular_form_modular_form_polynomial_j_invariant

theorem e4_cubed_modular_form_eval (w : ℍ) : lie_adjugation_intertwining w = E₄ w ^ 3 := by
  have h : ⇑lie_adjugation_intertwining = ⇑(E₄.pow 3) := ModularForm.coe_mcast _ _
  rw [h, ModularForm.coe_pow, Pi.pow_apply]

theorem discriminant_modular_form_eval (w : ℍ) : discriminant_modular_form_modular_form_polynomial_j_invariant w = discriminant w := rfl

theorem eisenstein_series_identity_modular_form_polynomial_j_invariant (y : ℂ) (w : ℍ) : descent_data_centralizer_adjoin_approximation y w = discriminant w * (abc_analytic_foundation.j_invariant_abc_analytic_foundation w - y) := by
  have h1 : descent_data_centralizer_adjoin_approximation y w = lie_adjugation_intertwining w - y * discriminant_modular_form_modular_form_polynomial_j_invariant w := rfl
  rw [h1, e4_cubed_modular_form_eval, discriminant_modular_form_eval, ← abc_analytic_foundation.j_times_discriminant_equals_e4_cubed_abc_analytic_foundation]
  ring

def neg_j_times_tau {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ) (q : good_bound_structure_approximation_hypotheses_valuation_definitions n)
    (τ : ℍ) : ℂ :=
  quotientFunc (ModularForm.translate f (seq_E6_toM n)) q τ

def cusp_from_sl2z (n : ℕ) (γ : SL(2, ℤ)) : good_bound_structure_approximation_hypotheses_valuation_definitions n :=
  ⟦⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩⟧

theorem rep (n : ℕ) (q : good_bound_structure_approximation_hypotheses_valuation_definitions n) : ∃ γ : SL(2, ℤ), q = cusp_from_sl2z n γ := by
  induction q using Quotient.inductionOn with
  | h h =>
    obtain ⟨_, ⟨γ, rfl⟩⟩ := h
    exact ⟨γ, rfl⟩

theorem quotient_func_sl2z_action {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F 𝒮ℒ 12] (f : F) (n : ℕ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    neg_j_times_tau f n (cusp_from_sl2z n γ) τ = cyclotomic_field_class n γ τ * f (seq_E6_toM n • (γ⁻¹ • τ)) := by
  unfold neg_j_times_tau cusp_from_sl2z
  rw [quotient_func_translate_eq_slash, slash_expand_to_autofactor]

theorem quotient_func_linear_decomposition (n : ℕ) (y : ℂ) (q : good_bound_structure_approximation_hypotheses_valuation_definitions n) (τ : ℍ) :
    neg_j_times_tau (descent_data_centralizer_adjoin_approximation y) n q τ = neg_j_times_tau lie_adjugation_intertwining n q τ - y * neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n q τ := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [quotient_func_sl2z_action, quotient_func_sl2z_action, quotient_func_sl2z_action, eisenstein_series_identity_modular_form_polynomial_j_invariant, e4_cubed_modular_form_eval, discriminant_modular_form_eval, ← abc_analytic_foundation.j_times_discriminant_equals_e4_cubed_abc_analytic_foundation]
  ring

def cusp_polynomial (n : ℕ) (τ : ℍ) : Polynomial ℂ :=
  letI := Fintype.ofFinite (good_bound_structure_approximation_hypotheses_valuation_definitions n)
  ∏ q : good_bound_structure_approximation_hypotheses_valuation_definitions n, (Polynomial.C (neg_j_times_tau lie_adjugation_intertwining n q τ) - Polynomial.C (neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n q τ) * Polynomial.X)

theorem norm_equals_poly_eval (n : ℕ) (y : ℂ) (τ : ℍ) :
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (descent_data_centralizer_adjoin_approximation y) (seq_E6_toM n))) τ = (cusp_polynomial n τ).eval y := by
  let _ := Fintype.ofFinite (good_bound_structure_approximation_hypotheses_valuation_definitions n)
  rw [ModularForm.coe_norm, Finset.prod_apply, cusp_polynomial, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := quotient_func_linear_decomposition n y q τ
  unfold neg_j_times_tau at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, neg_j_times_tau]
  ring

theorem cusp_poly_degree_bound (n : ℕ) (τ : ℍ) : (cusp_polynomial n τ).natDegree ≤ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) := by
  let _ := Fintype.ofFinite (good_bound_structure_approximation_hypotheses_valuation_definitions n)
  rw [Nat.card_eq_fintype_card, cusp_polynomial]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _q : good_bound_structure_approximation_hypotheses_valuation_definitions n, 1 := Finset.sum_le_sum fun q _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    _ = Fintype.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) := by simp

theorem factor_eval_equals_quotient_func (n : ℕ) (y : ℂ) (q : good_bound_structure_approximation_hypotheses_valuation_definitions n) (τ : ℍ) :
    (Polynomial.C (neg_j_times_tau lie_adjugation_intertwining n q τ) - Polynomial.C (neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n q τ) * Polynomial.X).eval y =
      neg_j_times_tau (descent_data_centralizer_adjoin_approximation y) n q τ := by
  rw [quotient_func_linear_decomposition]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

theorem cusp_poly_roots_characterization (n : ℕ) (τ : ℍ) (y : ℂ) :
    (cusp_polynomial n τ).eval y = 0 ↔ ∃ γ : SL(2, ℤ), abc_analytic_foundation.j_invariant_abc_analytic_foundation (seq_E6_toM n • (γ⁻¹ • τ)) = y := by
  let _ := Fintype.ofFinite (good_bound_structure_approximation_hypotheses_valuation_definitions n)
  rw [cusp_polynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, -, hq⟩
    obtain ⟨γ, rfl⟩ := rep n q
    rw [factor_eval_equals_quotient_func, quotient_func_sl2z_action, eisenstein_series_identity_modular_form_polynomial_j_invariant] at hq
    refine ⟨γ, ?_⟩
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (slash_factor_nonzero n γ τ)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (discriminant_ne_zero _)
      · exact sub_eq_zero.mp h
  · rintro ⟨γ, hγ⟩
    refine ⟨cusp_from_sl2z n γ, Finset.mem_univ _, ?_⟩
    rw [factor_eval_equals_quotient_func, quotient_func_sl2z_action, eisenstein_series_identity_modular_form_polynomial_j_invariant, hγ, sub_self, mul_zero, mul_zero]

theorem cusp_poly_nonzero (n : ℕ) (τ : ℍ) : cusp_polynomial n τ ≠ 0 := by
  let _ := Fintype.ofFinite (good_bound_structure_approximation_hypotheses_valuation_definitions n)
  rw [cusp_polynomial, Finset.prod_ne_zero_iff]
  intro q _ h
  obtain ⟨γ, rfl⟩ := rep n q
  have h1 : (Polynomial.C (neg_j_times_tau lie_adjugation_intertwining n (cusp_from_sl2z n γ) τ) -
      Polynomial.C (neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n (cusp_from_sl2z n γ) τ) * Polynomial.X).coeff 1 =
        -neg_j_times_tau discriminant_modular_form_modular_form_polynomial_j_invariant n (cusp_from_sl2z n γ) τ := by simp
  rw [h, Polynomial.coeff_zero, quotient_func_sl2z_action, discriminant_modular_form_eval] at h1
  exact mul_ne_zero (slash_factor_nonzero n γ τ) (discriminant_ne_zero _) (neg_eq_zero.mp h1.symm)

def height_bound_monomial_system (n : ℕ) (y : ℂ) : ModularForm 𝒮ℒ ((12 * Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring)
    (ModularForm.norm 𝒮ℒ (ModularForm.translate (descent_data_centralizer_adjoin_approximation y) (seq_E6_toM n)))

def minimal_idempotent_structure (n k : ℕ) : Polynomial ℂ := Classical.choose (modular_form_polynomial_representation_modular_form_polynomial_j_invariant _ (height_bound_monomial_system n k))

theorem eval_factorization_formula (n k : ℕ) (τ : ℍ) :
    (cusp_polynomial n τ).eval (k : ℂ) = discriminant τ ^ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) * (minimal_idempotent_structure n k).eval (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) := by
  rw [← norm_equals_poly_eval]
  have h := (Classical.choose_spec (modular_form_polynomial_representation_modular_form_polynomial_j_invariant _ (height_bound_monomial_system n k))).2 τ
  rw [show height_bound_monomial_system n k τ = _ from congrFun (ModularForm.coe_mcast _ _) τ] at h
  exact h

def epsilon_lift (n : ℕ) : Polynomial (Polynomial ℂ) :=
  ∑ k ∈ Finset.range (Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) + 1),
    Polynomial.C (minimal_idempotent_structure n k) *
      (Lagrange.basis (Finset.range (Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) + 1)) (fun i : ℕ => (i : ℂ)) k).map
        Polynomial.C

theorem eval_ratio_discriminant_card (n : ℕ) (τ : ℍ) (y : ℂ) :
    Polynomial.evalEval (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) y (epsilon_lift n) =
      (cusp_polynomial n τ).eval y / discriminant τ ^ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) := by
  have hΔ : discriminant τ ^ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) ≠ 0 := pow_ne_zero _ (discriminant_ne_zero τ)
  set R := cusp_polynomial n τ * Polynomial.C (discriminant τ ^ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n))⁻¹ with hR
  have total_coeff_degree : R.degree < ((Finset.range (Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (Polynomial.degree_le_natDegree)
      Polynomial.degree_C_le) ?_
    rw [add_zero]
    exact_mod_cast Nat.lt_succ_of_le (cusp_poly_degree_bound n τ)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hL := Lagrange.eq_interpolate hinj total_coeff_degree
  have boolean_component_weight : (fun i : ℕ => R.eval (i : ℂ)) = fun i => (minimal_idempotent_structure n i).eval (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) := by
    funext i
    rw [hR, Polynomial.eval_mul, Polynomial.eval_C, eval_factorization_formula]
    field_simp
  rw [boolean_component_weight] at hL
  have h2 : Polynomial.evalEval (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) y (epsilon_lift n) =
      (Lagrange.interpolate (Finset.range (Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) + 1)) (fun i : ℕ => (i : ℂ))
        fun i => (minimal_idempotent_structure n i).eval (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ)).eval y := by
    rw [Lagrange.interpolate_apply, epsilon_lift, Polynomial.eval_finsetSum, Polynomial.evalEval,
      Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval_map]
  rw [h2, ← hL, hR, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]

theorem j_invariant_class_polynomial_property : abc_analytic_foundation.J.class_polynomial_exists := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine ⟨epsilon_lift n, ?_, fun x y => ?_⟩
  · intro h0
    apply cusp_poly_nonzero n UpperHalfPlane.I
    refine Polynomial.funext fun y => ?_
    have h := eval_ratio_discriminant_card n UpperHalfPlane.I y
    rw [h0] at h
    simp only [Polynomial.evalEval, Polynomial.eval_zero] at h
    rw [Polynomial.eval_zero]
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (pow_ne_zero _ (discriminant_ne_zero _))
  · have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (good_bound_structure_approximation_hypotheses_valuation_definitions n) ≠ 0 :=
      fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
    constructor
    · intro h
      obtain ⟨τ, rfl⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 x
      rw [eval_ratio_discriminant_card, div_eq_zero_iff, or_iff_left (hΔ τ), cusp_poly_roots_characterization] at h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ⁻¹ • τ, seq_E6_toM n • (γ⁻¹ • τ), central_matrix_upper_half_plane_action n _, ?_, hγ.symm⟩
      exact ((abc_analytic_foundation.J.cusp_form_discriminant_decay.discriminant_sl2_transformation_cusp_form_discriminant_decay γ⁻¹ τ).1).symm
    · rintro ⟨σ, σ', hσ', rfl, rfl⟩
      rw [eval_ratio_discriminant_card, div_eq_zero_iff, or_iff_left (hΔ σ), cusp_poly_roots_characterization]
      refine ⟨1, ?_⟩
      have h1 : seq_E6_toM n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
        apply UpperHalfPlane.ext
        rw [inv_one, one_smul, central_matrix_upper_half_plane_action, hσ']
      rw [h1]

end

end abc_analytic_foundation.J.modular_form_polynomial_j_invariant

namespace abc_analytic_foundation.J

theorem j_invariant_modular_form_expansion_property : abc_analytic_foundation.J.modular_form_j_invariant_expansion := modular_form_polynomial_j_invariant.modular_form_polynomial_representation_modular_form_polynomial_j_invariant

theorem j_invariant_class_polynomial_property_alt : abc_analytic_foundation.J.class_polynomial_exists := modular_form_polynomial_j_invariant.j_invariant_class_polynomial_property

theorem j_invariant_conjecture_main_property : abc_analytic_foundation.J.conjecture_main := ⟨j_invariant_modular_form_expansion_property, j_invariant_class_polynomial_property_alt⟩

end abc_analytic_foundation.J
