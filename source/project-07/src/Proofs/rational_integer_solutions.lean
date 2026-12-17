module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace rational_integer_divisibility
open MvPolynomial
open scoped Polynomial

theorem polynomial_difference_divisibility (p : ℚ[X]) : ∃ L : ℤ, 0 < L ∧ ∀ x y : ℤ, ∃ k : ℤ,
    (L : ℚ) * (p.eval (x : ℚ) - p.eval (y : ℚ)) = ((x : ℚ) - y) * k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨L₁, h₁, hp⟩ := hp
    obtain ⟨L₂, h₂, hq⟩ := hq
    refine ⟨L₁ * L₂, mul_pos h₁ h₂, fun x y => ?_⟩
    obtain ⟨k₁, hk₁⟩ := hp x y
    obtain ⟨k₂, hk₂⟩ := hq x y
    refine ⟨L₂ * k₁ + L₁ * k₂, ?_⟩
    simp only [Polynomial.eval_add]
    push_cast
    linear_combination (L₂ : ℚ) * hk₁ + (L₁ : ℚ) * hk₂
  | monomial n r =>
    refine ⟨r.den, by exact_mod_cast r.den_pos, fun x y => ?_⟩
    obtain ⟨j, hj⟩ := sub_dvd_pow_sub_pow x y n
    refine ⟨r.num * j, ?_⟩
    have hj' : (x : ℚ) ^ n - (y : ℚ) ^ n = ((x : ℚ) - y) * j := by exact_mod_cast hj
    have hr : (r.den : ℚ) * r = r.num := Rat.den_mul_eq_num r
    simp only [Polynomial.eval_monomial]
    push_cast
    linear_combination (r.num : ℚ) * hj' + ((x : ℚ) ^ n - (y : ℚ) ^ n) * hr

theorem polynomial_eventually_positive {a : ℚ[X]} (ha : a ≠ 0) :
    ∃ R : ℚ, ∀ x y : ℚ, R ≤ x → R ≤ y → 0 < a.eval x * a.eval y := by
  rcases le_or_gt a.degree 0 with hd | hd
  · have hC := Polynomial.eq_C_of_degree_le_zero hd
    have hr : a.coeff 0 ≠ 0 := by
      intro h
      exact ha (by rw [hC, h, map_zero])
    refine ⟨0, fun x y _ _ => ?_⟩
    rw [hC, Polynomial.eval_C, Polynomial.eval_C]
    exact mul_self_pos.2 hr
  · rcases le_or_gt 0 a.leadingCoeff with hl | hl
    · obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
        ((a.tendsto_atTop_of_leadingCoeff_nonneg hd hl).eventually_gt_atTop 0)
      exact ⟨R, fun x y hx hy => mul_pos (hR x hx) (hR y hy)⟩
    · obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
        ((a.tendsto_atBot_of_leadingCoeff_nonpos hd hl.le).eventually_lt_atBot 0)
      exact ⟨R, fun x y hx hy => mul_pos_of_neg_of_neg (hR x hx) (hR y hy)⟩

theorem rational_integer_scaling {r : ℚ} (hr : r ≠ 0) : ∃ D m : ℤ, 0 < D ∧ (D : ℚ) = r * m := by
  have hn : r.num ≠ 0 := Rat.num_ne_zero.2 hr
  have hq : r * r.den = r.num := Rat.mul_den_eq_num r
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨-r.num, -(r.den : ℤ), by omega, ?_⟩
    push_cast
    linear_combination hq
  · exact ⟨r.num, r.den, h, by push_cast; linear_combination -hq⟩

theorem rational_unbounded_below {κ : ℚ} (hκ : κ ≠ 0) (e b : ℚ) : ∃ T : ℤ, κ * T + e < b := by
  obtain ⟨n, hn⟩ := exists_int_gt ((|e| + |b|) / |κ|)
  have hk : 0 < |κ| := abs_pos.2 hκ
  have hn' : |e| + |b| < n * |κ| := (div_lt_iff₀ hk).1 hn
  have he := le_abs_self e
  have hb := neg_abs_le b
  rcases lt_or_gt_of_ne hκ with h | h
  · rw [abs_of_neg h] at hn'
    exact ⟨n, by linarith⟩
  · rw [abs_of_pos h] at hn'
    exact ⟨-n, by push_cast; linarith⟩

theorem rational_dominated_by_integer_multiple {M : ℤ} (hM : 0 < M) (q : ℚ) : ∃ n : ℤ, 0 < n ∧ q < (M : ℚ) * n := by
  obtain ⟨n, hn⟩ := exists_int_gt |q|
  have h0 : (0 : ℚ) < n := lt_of_le_of_lt (abs_nonneg q) hn
  have h1 : (1 : ℚ) ≤ M := by exact_mod_cast hM
  refine ⟨n, by exact_mod_cast h0, ?_⟩
  nlinarith [le_abs_self q]


theorem distinct_integer_solutions_exist (a g : ℚ[X]) {M : ℤ} (hM : 0 < M) (c₀ : ℚ) (P : ℚ → ℚ → Prop)
    (hP : ∀ c, c₀ < c → ∃ t₀, ∀ t, t₀ < t → P t c) :
    ∃ T X T' X' : ℤ, (T, X) ≠ (T', X') ∧ P ((M : ℚ) * T) ((M : ℚ) * X) ∧
      P ((M : ℚ) * T') ((M : ℚ) * X') ∧
      (M : ℚ) * T * a.eval ((M : ℚ) * X) + g.eval ((M : ℚ) * X) =
        (M : ℚ) * T' * a.eval ((M : ℚ) * X') + g.eval ((M : ℚ) * X') := by
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  by_cases ha : a = 0
  · obtain ⟨X, -, hX⟩ := rational_dominated_by_integer_multiple hM c₀
    obtain ⟨t₀, ht⟩ := hP _ hX
    obtain ⟨T, -, hT⟩ := rational_dominated_by_integer_multiple hM t₀
    refine ⟨T, X, T + 1, X, by simp, ht _ hT, ht _ (by push_cast; nlinarith), by simp [ha]⟩
  obtain ⟨R, hR⟩ := polynomial_eventually_positive ha
  obtain ⟨alternating_form_structure, h_analytic_on_ball, hda⟩ := polynomial_difference_divisibility a
  obtain ⟨option_bool_fin_pair_type, h_indicator_sum, main_theorem_assembly_3⟩ := polynomial_difference_divisibility g
  obtain ⟨X, -, hX⟩ := rational_dominated_by_integer_multiple hM (max c₀ R)
  have h_analytic_at_2 : c₀ < (M : ℚ) * X := lt_of_le_of_lt (le_max_left _ _) hX
  have hXR : R ≤ (M : ℚ) * X := (le_max_right _ _).trans hX.le
  have hac : a.eval ((M : ℚ) * X) ≠ 0 := (mul_self_pos.1 (hR _ _ hXR hXR))
  obtain ⟨D₀, m, h_eventually_2, h_sum_le_height⟩ := rational_integer_scaling hac
  set X' : ℤ := X + alternating_form_structure * option_bool_fin_pair_type * D₀ with hX'
  have hpos : 0 < alternating_form_structure * option_bool_fin_pair_type * D₀ := by positivity
  have h_product_positive : (0 : ℚ) < (alternating_form_structure : ℚ) * option_bool_fin_pair_type * D₀ := by exact_mod_cast hpos
  have h_idempotent_eq : (M : ℚ) * X ≤ (M : ℚ) * X' := by
    rw [hX']; push_cast; nlinarith
  obtain ⟨k, hk⟩ := hda (M * X') (M * X)
  obtain ⟨k', hk'⟩ := main_theorem_assembly_3 (M * X') (M * X)
  push_cast [hX'] at hk hk'
  have alt_form_ne_zero : (alternating_form_structure : ℚ) ≠ 0 := by exact_mod_cast h_analytic_on_ball.ne'
  have aux_hyp_ne_zero : (option_bool_fin_pair_type : ℚ) ≠ 0 := by exact_mod_cast h_indicator_sum.ne'
  set ρ : ℤ := 1 + M * option_bool_fin_pair_type * m * k with hρ
  have ha' : a.eval ((M : ℚ) * X') = a.eval ((M : ℚ) * X) * ρ := by
    apply mul_left_cancel₀ alt_form_ne_zero
    rw [hρ, hX']; push_cast
    linear_combination hk + ((M : ℚ) * alternating_form_structure * option_bool_fin_pair_type * k) * h_sum_le_height
  have hg' : g.eval ((M : ℚ) * X') =
      g.eval ((M : ℚ) * X) + M * alternating_form_structure * a.eval ((M : ℚ) * X) * m * k' := by
    apply mul_left_cancel₀ aux_hyp_ne_zero
    rw [hX']; push_cast
    linear_combination hk' + ((M : ℚ) * alternating_form_structure * option_bool_fin_pair_type * k') * h_sum_le_height
  have rho_pos : 0 < ρ := by
    have h := hR _ _ hXR (hXR.trans h_idempotent_eq)
    rw [ha'] at h
    have h2 : (0 : ℚ) < (ρ : ℚ) := by
      by_contra hle
      have hle' := not_lt.1 hle
      nlinarith [mul_self_pos.2 hac]
    exact_mod_cast h2
  obtain ⟨t₀, ht⟩ := hP _ h_analytic_at_2
  obtain ⟨t₀', ht'⟩ := hP _ (lt_of_lt_of_le h_analytic_at_2 h_idempotent_eq)
  obtain ⟨n₁, hn₁, h₁⟩ := rational_dominated_by_integer_multiple hM t₀'
  obtain ⟨n₂, hn₂, h₂⟩ := rational_dominated_by_integer_multiple hM t₀
  set s : ℤ := alternating_form_structure * m * k' with hs
  set T' : ℤ := n₁ + n₂ + |s| with hT'
  have h_n_le_t : n₁ ≤ T' := by have := abs_nonneg s; omega
  have nilpotent_approx_bound : n₂ ≤ T' * ρ + s := by
    have h1 : T' ≤ T' * ρ := by nlinarith [abs_nonneg s]
    have h2 := neg_abs_le s
    omega
  refine ⟨T' * ρ + s, X, T', X', ?_, ht _ ?_, ht' _ ?_, ?_⟩
  · intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  · have : (n₂ : ℚ) ≤ ((T' * ρ + s : ℤ) : ℚ) := by exact_mod_cast nilpotent_approx_bound
    nlinarith
  · have : (n₁ : ℚ) ≤ (T' : ℚ) := by exact_mod_cast h_n_le_t
    nlinarith
  · rw [ha', hg', hs]
    push_cast
    ring

theorem mv_eval_single_var_poly (x : Fin 2 → ℚ) (i : Fin 2) (p : ℚ[X]) :
    MvPolynomial.eval x (Polynomial.aeval (X i : lie_adjoint_and_bilinear_forms) p) = p.eval (x i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp [Polynomial.aeval_monomial]

theorem linear_in_first_var_decomposition {F : lie_adjoint_and_bilinear_forms} (hF : F.degreeOf 0 ≤ 1) :
    ∃ a g : ℚ[X], ∀ t c : ℚ, ev F (t, c) = t * a.eval c + g.eval c := by
  classical
  refine ⟨∑ m ∈ F.support.filter (fun m => m 0 = 1), Polynomial.monomial (m 1) (F.coeff m),
    ∑ m ∈ F.support.filter (fun m => ¬ m 0 = 1), Polynomial.monomial (m 1) (F.coeff m),
    fun t c => ?_⟩
  simp only [ev, MvPolynomial.eval_eq', Fin.prod_univ_two, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not F.support (fun m => m 0 = 1)]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.1 hm).2]
    simp
    ring
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h1 := MvPolynomial.monomial_le_degreeOf 0 (Finset.mem_filter.1 hm).1
    have h2 := (Finset.mem_filter.1 hm).2
    have h3 : m 0 = 0 := by omega
    rw [h3]
    simp

theorem closure_system_sublattice (hT : algebraic_equivariance_properties) {σ : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms} (h0 : half_module σ 0 = 0) (f : lie_adjoint_and_bilinear_forms) :
    ∃ M : ℤ, 0 < M ∧ ∃ W : ℤ → ℤ → ℤ × ℤ,
      (∀ T X T' X', W T X = W T' X' → T = T' ∧ X = X') ∧ ∀ T X : ℤ,
      half_module σ ((M : ℚ) * T, (M : ℚ) * X) = (((W T X).1 : ℚ), ((W T X).2 : ℚ)) ∧
      val f (W T X) = ev (σ f) ((M : ℚ) * T, (M : ℚ) * X) := by
  obtain ⟨homogeneous_form_eval_diophantine_approximation_main_2, hbij, h_det_bound, -⟩ := hT σ f ∅ h0
  obtain ⟨M, hM, hM'⟩ := h_det_bound 1 one_pos
  have hw : ∀ T X : ℤ, ∃ w : ℤ × ℤ,
      half_module σ ((M : ℚ) * T, (M : ℚ) * X) = ((w.1 : ℚ), (w.2 : ℚ)) := by
    intro T X
    obtain ⟨w, -, -, hw⟩ := hM' (M * T, M * X) (dvd_mul_right _ _) (dvd_mul_right _ _)
    push_cast at hw
    exact ⟨w, hw⟩
  choose W hW using hw
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨M, hM, W, fun T X T' X' h => ?_, fun T X => ⟨hW T X, ?_⟩⟩
  · have h2 := hbij.1 ((hW T X).trans
      ((congrArg (fun w : ℤ × ℤ => ((w.1 : ℚ), (w.2 : ℚ))) h).trans (hW T' X').symm))
    simp only [Prod.mk.injEq, mul_right_inj' hMq, Int.cast_inj] at h2
    exact h2
  · rw [homogeneous_form_eval_diophantine_approximation_main_2, hW]
    rfl

theorem non_injectivity_valuation_under_equivariance (hT : algebraic_equivariance_properties) : non_injectivity_on_fewpoints_set := by
  rintro f S ⟨σ, c₀, h0, total_coeff_degree, hS⟩ hinj
  obtain ⟨M, hM, W, h_surj_3, hW⟩ := closure_system_sublattice hT h0 f
  obtain ⟨a, g, h_sum_le_tower⟩ := linear_in_first_var_decomposition total_coeff_degree
  obtain ⟨T, X, T', X', kernel_nonzero, h1, h2, heq⟩ :=
    distinct_integer_solutions_exist a g hM c₀ (fun t c => half_module σ (t, c) ∈ S) hS
  apply kernel_nonzero
  have h := h_surj_3 _ _ _ _ (hinj (x₁ := W T X) (x₂ := W T' X') (by
      change _ ∈ S
      rw [← (hW T X).1]
      exact h1) (by
      change _ ∈ S
      rw [← (hW T' X').1]
      exact h2) (by
      rw [(hW T X).2, (hW T' X').2, h_sum_le_tower, h_sum_le_tower]
      exact heq))
  rw [h.1, h.2]

theorem bounded_below_implies_representability_under_equivariance (hT : algebraic_equivariance_properties) : bounded_below_implies_representability := by
  rintro f S ⟨σ, c₀, h0, total_coeff_degree, -⟩ ⟨b, hb⟩
  obtain ⟨M, hM, W, -, hW⟩ := closure_system_sublattice hT h0 f
  obtain ⟨a, g, h_sum_le_tower⟩ := linear_in_first_var_decomposition total_coeff_degree
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have continuous_on_ball : ∀ T X : ℤ, b ≤ (M : ℚ) * T * a.eval ((M : ℚ) * X) + g.eval ((M : ℚ) * X) := by
    intro T X
    rw [← h_sum_le_tower, ← (hW T X).2]
    exact hb ⟨_, rfl⟩
  have ha : a = 0 := by
    by_contra ha
    have hX : ∃ X : ℤ, a.eval ((M : ℚ) * X) ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply ha
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_of_injective_forall_mem (f := fun X : ℤ => (M : ℚ) * X) ?_ h
      intro X Y hXY
      simpa [hMq.ne'] using hXY
    obtain ⟨X, hX⟩ := hX
    obtain ⟨T, hT'⟩ := rational_unbounded_below (mul_ne_zero hMq.ne' hX) (g.eval ((M : ℚ) * X)) b
    have := continuous_on_ball T X
    linarith
  have h_threshold_2 : σ f = Polynomial.aeval (X 1 : lie_adjoint_and_bilinear_forms) g := by
    apply MvPolynomial.funext
    intro x
    have hx : (![x 0, x 1] : Fin 2 → ℚ) = x := by
      ext i
      fin_cases i <;> rfl
    rw [mv_eval_single_var_poly]
    have := h_sum_le_tower (x 0) (x 1)
    simp only [ev, hx, ha, Polynomial.eval_zero, mul_zero, zero_add] at this
    exact this
  have hf : f = Polynomial.aeval (σ.symm (X 1)) g := by
    rw [Polynomial.aeval_algHom_apply, ← h_threshold_2, AlgEquiv.symm_apply_apply]
  rcases le_or_gt 2 g.natDegree with hd | hd
  · exact Or.inl ⟨g, σ.symm (X 1), hd, hf⟩
  have hg := Polynomial.eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hd)
  have h1 : g.coeff 1 = 0 := by
    by_contra h1
    obtain ⟨X, hX⟩ := rational_unbounded_below (mul_ne_zero h1 hMq.ne') (g.coeff 0) b
    have := continuous_on_ball 0 X
    rw [hg] at this
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at this
    linarith
  rw [h1, map_zero, zero_mul, zero_add] at hg
  refine Or.inr ⟨0, 0, -1, 0, g.coeff 0, fun h => ?_, ?_⟩
  · have := h.nonneg
    norm_num at this
  · rw [hf, hg, Polynomial.aeval_C]
    simp [MvPolynomial.algebraMap_eq]

theorem quadratic_form_implies_non_injective_valuation (hT : algebraic_equivariance_properties) : property_implies_non_injective := by
  rintro f ⟨σ, c, b, g, h0, hσ⟩ hinj
  obtain ⟨M, hM, W, h_surj_3, hW⟩ := closure_system_sublattice hT h0 f
  have complex_sign_to_zmod2 : ∀ T X : ℤ, val f (W T X) =
      c * ((M : ℚ) * X) ^ 2 + b * ((M : ℚ) * X) + g.eval ((M : ℚ) * T) := by
    intro T X
    rw [(hW T X).2, hσ]
    simp [ev, mv_eval_single_var_poly]
  by_cases hb : b = 0
  · have h := (h_surj_3 0 1 0 (-1) (hinj (by rw [complex_sign_to_zmod2, complex_sign_to_zmod2, hb]; ring))).2
    norm_num at h
  obtain ⟨L, hL, hd⟩ := polynomial_difference_divisibility g
  obtain ⟨D₀, m, h_eventually_2, h_sum_le_height⟩ := rational_integer_scaling (mul_ne_zero two_ne_zero hb)
  obtain ⟨k, hk⟩ := hd (M * (L * D₀)) 0
  have h_l_exists_2 : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast at hk
  have hg : g.eval ((M : ℚ) * (L * D₀)) = g.eval 0 + 2 * b * M * m * k := by
    apply mul_left_cancel₀ h_l_exists_2
    linear_combination hk + ((M : ℚ) * L * k) * h_sum_le_height
  have h := (h_surj_3 (L * D₀) (-(m * k)) 0 (m * k) (hinj (by
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2]
    push_cast
    rw [hg, mul_zero]
    ring))).1
  have : 0 < L * D₀ := by positivity
  omega

end rational_integer_divisibility

theorem conjunction_of_three_valuation_properties : conjunction_of_three_properties_hilbert_irreducibility_main := fun hT =>
  ⟨rational_integer_divisibility.non_injectivity_valuation_under_equivariance hT, rational_integer_divisibility.bounded_below_implies_representability_under_equivariance hT, rational_integer_divisibility.quadratic_form_implies_non_injective_valuation hT⟩
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
