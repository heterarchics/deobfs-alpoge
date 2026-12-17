module

public import Proofs.power_values_separable_poly
import Proofs.algebraic_height_mahler_bound
import Proofs.discriminant_mahler_bound
import Proofs.field_discriminant_bound
import Proofs.height_nonnegativity
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module Polynomial IntermediateField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.diophantine_square_bounded_propositions

private theorem algebraic_height_simple_nonnegativity (z : ℂ) : 0 ≤ algebraic_height_simple z := by
  unfold algebraic_height_simple
  split_ifs with h
  · have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional h.isIntegral
    have : NumberField ℚ⟮z⟯ := ⟨⟩
    exact height_nonnegativity _ _
  · exact le_rfl

private theorem root_norm_le_mahler_measure_algebraic_height_bounds_2 {p : ℂ[X]} {w : ℂ}
    (hw : p.IsRoot w) : ‖p.leadingCoeff‖ * ‖w‖ ≤ p.mahlerMeasure := by
  rw [← mul_divByMonic_eq_iff_isRoot.2 hw, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
    leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, mul_comm]
  exact mul_le_mul (le_max_right _ _) (leadingCoeff_le_mahlerMeasure _) (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _))

private theorem height_bound_from_parameters {r n d h L e a C : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hnr : n ≤ r) (hh : 0 ≤ h) (hL : 0 ≤ L) (h_l_bound_2 : L ≤ (r + 1) * r ^ 2 * h)
    (he : 3 * r * ((r + 1) * r ^ 2) + 1 ≤ e)
    (log_bound_2 : e * h ≤ a + L + (n * (n - 1) * Real.log 2 + (2 * n - 2) * L) +
      (d - 1) * (Real.log 2 + L) + C) :
    L ≤ (r + 1) * r ^ 2 * (a + r ^ 2 * Real.log 2 + C) := by
  have hr : 0 ≤ r := by linarith
  have hK : 0 ≤ (r + 1) * r ^ 2 := by positivity
  have nonvanishing_log_representation : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h₁ : (n * (n - 1) + (d - 1)) * Real.log 2 ≤ r ^ 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) nonvanishing_log_representation
  have h₂ : (2 * n - 2 + d) * L ≤ 3 * r * L := mul_le_mul_of_nonneg_right (by linarith) hL
  have h₃ : 3 * r * L ≤ 3 * r * ((r + 1) * r ^ 2 * h) :=
    mul_le_mul_of_nonneg_left h_l_bound_2 (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he hh
  have hA : h ≤ a + r ^ 2 * Real.log 2 + C := by nlinarith
  exact h_l_bound_2.trans (mul_le_mul_of_nonneg_left hA hK)

private theorem lift_growth_lower_bounds_algebraic_height_bounds_2 {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G' r ∧
      3 ^ ((r + 1) * r ^ 2 * (r.factorial + r ^ 2 +
        G (6 * (r * ((r + 1) * r ^ 2)) + 6 + r))) ≤ G' r := by
  have h := hL.1
  have h_finrank_bound_6 := h.thousand_le_double_iterate r
  have hr : r + 2 ≤ G^[2] r := h.iterate_growth_bound_growing_function_iteration_bounds 2 r
  have norm_inv_two_real_le_one : r ^ 2 ≤ G^[3] r := h.two_pow_q_le_C (by omega) (by omega)
  have hs : (r + 1) * r ^ 2 ≤ G^[4] r := h.entropy_subadditive (h.up (i := 2) (by omega) (by norm_num)) norm_inv_two_real_le_one
  have hA : r * ((r + 1) * r ^ 2) ≤ G^[5] r := h.entropy_subadditive (h.up (i := 2) (by omega) (by norm_num)) hs
  have reduction_coordinate_height_dichotomy : 6 * (r * ((r + 1) * r ^ 2)) ≤ G^[6] r :=
    h.entropy_subadditive (h.up (i := 2) (by omega) (by norm_num)) hA
  have left_kernel_of_one_minus_eps : 6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G^[7] r :=
    h.c_plus_8_le_C reduction_coordinate_height_dichotomy (h.up (i := 2) (by omega) (by norm_num))
  have hg : 6 * (r * ((r + 1) * r ^ 2)) + 6 + r ≤ G^[8] r :=
    h.c_plus_8_le_C left_kernel_of_one_minus_eps (h.up (i := 2) (by omega) (by norm_num))
  have hC := h.iterate_bound_apply_g hg
  have hf : r.factorial + r ^ 2 ≤ G^[4] r :=
    h.c_plus_8_le_C (h.factorial_leq_growth (by omega)) norm_inv_two_real_le_one
  have hS := h.c_plus_8_le_C (h.up hf (by norm_num)) hC
  have hN := h.entropy_subadditive (h.up hs (by norm_num)) hS
  exact ⟨hL.le left_kernel_of_one_minus_eps (by norm_num),
    hL.le (h.two_pow_q_le_C (h.up (i := 2) (by omega) (by norm_num)) hN) (by norm_num)⟩

theorem lift_height_implies_mahler_measure_bound : implication_chain_3_algebraic_height_bounds_2 := by
  intro G G' hL h_poly_identity r f c hf total_coeff_degree hdisc hc h_basis_ext h_defect_zero
  obtain ⟨h_left_kernel_7, three_n_le_gn⟩ := lift_growth_lower_bounds_algebraic_height_bounds_2 hL r
  set J := 6 * (r * ((r + 1) * r ^ 2)) + 6 with left_kernel_of_one_minus_eps
  set N := (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r)) with hN
  have h_one_minus_nonzero : (1 : ℝ) ≤ G' r := by
    exact_mod_cast hL.le (le_trans (by norm_num) (hL.1.thousand_le_double_iterate r)) (by norm_num)
  set p := f.map (Int.castRingHom ℂ) with hp
  have rational_in_zmultiples_implies_zero : f ≠ 0 := hf.ne_zero
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 rational_in_zmultiples_implies_zero
  have omega1_relation : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp0
  have h_mahler_bound := mahler_measure_height_bound_diophantine_square_bounded_propositions_3 f hf rational_in_zmultiples_implies_zero
  rcases p.roots.empty_or_exists_mem with hr0 | ⟨z₀, hz₀⟩
  · rw [← hp, hr0, Multiset.map_zero, Multiset.sum_zero, mul_zero,
      Real.log_nonpos_iff omega1_relation.le] at h_mahler_bound
    exact h_mahler_bound.trans h_one_minus_nonzero
  have bounded_integral_power_and_root (w : ℂ) : w ∈ p.roots ↔ aeval w f = 0 := by
    rw [mem_roots hp0, IsRoot, ← eval_map_algebraMap, algebraMap_int_eq]
  have halg (w : ℂ) (hw : aeval w f = 0) : IsAlgebraic ℚ w :=
    ⟨f.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 rational_in_zmultiples_implies_zero,
      by rwa [aeval_map_algebraMap]⟩
  have minpoly_degree_bound (w : ℂ) (hw : aeval w f = 0) : (minpoly ℚ w).natDegree ≤ f.natDegree := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f]
    refine natDegree_le_of_dvd (minpoly.dvd ℚ w ?_)
      ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 rational_in_zmultiples_implies_zero)
    rwa [aeval_map_algebraMap]
  obtain ⟨β, hβ, hmax⟩ := p.roots.toFinset.exists_max_image algebraic_height_simple
    ⟨z₀, Multiset.mem_toFinset.2 hz₀⟩
  have h_beta_first : aeval β f = 0 := (bounded_integral_power_and_root β).1 (Multiset.mem_toFinset.1 hβ)
  have h_integral_2 : IsIntegral ℚ β := (halg β h_beta_first).isIntegral
  have : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional h_integral_2
  have : NumberField ℚ⟮β⟯ := ⟨⟩
  set x := AdjoinSimple.gen ℚ β with hx
  have h_approx_bound_12 : ht x = algebraic_height_simple β := by simp only [hx, algebraic_height_simple, halg β h_beta_first, ↓reduceDIte]
  have key (φ : ℚ⟮β⟯ →+* ℂ) (y : ℚ⟮β⟯) : aeval (φ y) f = φ (aeval y f) :=
    aeval_algHom_apply φ.toIntAlgHom y f
  have hxf : aeval x f = 0 := by
    apply FaithfulSMul.algebraMap_injective ℚ⟮β⟯ ℂ
    rw [← key, hx, AdjoinSimple.algebraMap_gen ℚ β, h_beta_first, map_zero]
  have moller_column_decomposition : 1 ≤ finrank ℚ ℚ⟮β⟯ := finrank_pos
  have hdn : finrank ℚ ℚ⟮β⟯ ≤ f.natDegree := by
    rw [adjoin.finrank h_integral_2]
    exact minpoly_degree_bound β h_beta_first
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int f
  have h_lead_coeff_norm : ‖p.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have leading_coeff : 1 ≤ |(f.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 rational_in_zmultiples_implies_zero)
  have hM1 : 1 ≤ p.mahlerMeasure :=
    leading_coeff.trans (h_lead_coeff_norm ▸ leadingCoeff_le_mahlerMeasure p)
  have hD0 : c * f.leadingCoeff * f.discr ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero.2 rational_in_zmultiples_implies_zero)) hdisc
  have hH := h_poly_identity (J + r) J ℚ⟮β⟯ (by omega) (by omega) f x (c * f.leadingCoeff * f.discr) hD0
    (Dvd.intro_left c (mul_assoc _ _ _).symm) hxf fun i hi => h_defect_zero i (hi.trans_le h_left_kernel_7)
  have hy_coeff : adjoin ℚ {f.leadingCoeff • x} = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hxy : x ∈ adjoin ℚ {f.leadingCoeff • x} := by
      have hx' : x = ((f.leadingCoeff : ℚ⟮β⟯))⁻¹ * (f.leadingCoeff • x) := by
        rw [zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀
          (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 rational_in_zmultiples_implies_zero)), one_mul]
      have h := mul_mem (inv_mem (intCast_mem (adjoin ℚ {f.leadingCoeff • x}) f.leadingCoeff))
        (mem_adjoin_simple_self ℚ (f.leadingCoeff • x))
      rwa [← hx'] at h
    refine adjoin_simple_le_iff.2 hxy (algebra_adjoin_le_adjoin ℚ _ ?_)
    rw [hx, ← adjoin.powerBasis_gen h_integral_2, (adjoin.powerBasis h_integral_2).adjoin_gen_eq_top]
    trivial
  have hF := field_discriminant_upper_bound_valuation_height_bounds_5_2 ℚ⟮β⟯ (f.leadingCoeff • x) p.mahlerMeasure hM1
    (isIntegral_leadingCoeff_smul f x hxf) hy_coeff fun φ => by
      rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← h_lead_coeff_norm]
      exact root_norm_le_mahler_measure_algebraic_height_bounds_2
        ((mem_roots hp0).1 ((bounded_integral_power_and_root _).2 (by rw [key, hxf, map_zero])))
  have hh : 0 ≤ algebraic_height_simple β := algebraic_height_simple_nonnegativity β
  have hS : ∀ w ∈ p.roots, ((minpoly ℚ w).natDegree : ℝ) * algebraic_height_simple w ≤ r * algebraic_height_simple β :=
    fun w hw => mul_le_mul (by exact_mod_cast (minpoly_degree_bound w ((bounded_integral_power_and_root w).1 hw)).trans total_coeff_degree)
      (hmax w (Multiset.mem_toFinset.2 hw)) (algebraic_height_simple_nonnegativity w) (Nat.cast_nonneg _)
  have hsum := Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 hS)
  have hcard : ((p.roots.map fun z => ((minpoly ℚ z).natDegree : ℝ) * algebraic_height_simple z).card : ℝ) ≤
      r := by
    rw [Multiset.card_map]
    exact_mod_cast (card_roots' p).trans (natDegree_map_le.trans total_coeff_degree)
  have h_l_bound_2 : Real.log p.mahlerMeasure ≤ (r + 1) * r ^ 2 * ht x := by
    rw [h_approx_bound_12]
    calc Real.log p.mahlerMeasure ≤ ((f.natDegree : ℝ) + 1) * (_ • (r * algebraic_height_simple β)) :=
          h_mahler_bound.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ (r + 1) * (r * (r * algebraic_height_simple β)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right total_coeff_degree 1)
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by positivity)
      _ = (r + 1) * r ^ 2 * algebraic_height_simple β := by ring
  have hcle : |(c : ℝ)| ≤ r.factorial := by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast r.factorial_pos) ((abs_dvd c _).2 h_basis_ext)
  have h_log_nonneg_12 : Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| =
      Real.log |(c : ℝ)| + Real.log |(f.leadingCoeff : ℝ)| + Real.log |(f.discr : ℝ)| := by
    push_cast
    rw [abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have log_smooth : Real.log |(c : ℝ)| ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) hcle
  have log_le_mahler : Real.log |(f.leadingCoeff : ℝ)| ≤ Real.log p.mahlerMeasure :=
    Real.log_le_log (by positivity) (h_lead_coeff_norm ▸ leadingCoeff_le_mahlerMeasure p)
  have ball_weighted_finsupp := discriminant_mahler_bound_instance f (moller_column_decomposition.trans hdn)
  have hd : (0 : ℝ) < finrank ℚ ℚ⟮β⟯ := by exact_mod_cast moller_column_decomposition
  rw [Real.log_mul two_ne_zero omega1_relation.ne'] at hF
  have hF' : Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ ≤
      (finrank ℚ ℚ⟮β⟯ - 1) * (Real.log 2 + Real.log p.mahlerMeasure) := by
    rw [div_le_iff₀ hd]
    linarith
  rw [← hp] at ball_weighted_finsupp
  rw [h_log_nonneg_12] at hH
  have h_extend_scalars_2 := height_bound_from_parameters (r := r) (n := f.natDegree) (d := finrank ℚ ℚ⟮β⟯)
    (e := (J : ℝ) / 2 - 2) (a := Real.log r.factorial) (C := (G (J + r) : ℝ))
    (by exact_mod_cast moller_column_decomposition) (by exact_mod_cast hdn) (by exact_mod_cast total_coeff_degree)
    (height_nonnegativity _ x) (Real.log_nonneg hM1) h_l_bound_2
    (le_of_eq (by rw [left_kernel_of_one_minus_eps]; push_cast; ring)) (by linarith)
  have hfac : Real.log r.factorial ≤ r.factorial := Real.log_le_self (by positivity)
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_shift_integrality : Real.log p.mahlerMeasure ≤ N := by
    rw [hN]
    push_cast
    refine h_extend_scalars_2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (r : ℝ)]
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc p.mahlerMeasure = Real.exp (Real.log p.mahlerMeasure) := (Real.exp_log omega1_relation).symm
    _ ≤ Real.exp N := Real.exp_le_exp.2 h_shift_integrality
    _ = Real.exp 1 ^ N := by rw [← Real.exp_one_pow]
    _ ≤ 3 ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le h3 N
    _ ≤ G' r := by exact_mod_cast three_n_le_gn

end valuation_height_bounds_4.algebraic_height_bounds
