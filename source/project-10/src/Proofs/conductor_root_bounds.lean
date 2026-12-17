module
public import Proofs.valuation_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4

open Real UpperHalfPlane CongruenceSubgroup

private theorem periodPair_lattice_cyclic (Λ : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  let S : AddSubgroup ℝ := Λ.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hS : ∀ x : ℝ, x ∈ S ↔ (x : ℂ) ∈ Λ.lattice := fun x => Iff.rfl
  have hdisc : DiscreteTopology S := by
    let e : S → Λ.lattice := fun x => ⟨((x : ℝ) : ℂ), (hS x).1 x.2⟩
    have hc : Continuous e :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    have hi : Function.Injective e := by
      intro x y h
      exact Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
    exact DiscreteTopology.of_continuous_injective hc hi
  have hcyc : IsAddCyclic S := AddSubgroup.discrete_iff_addCyclic.mpr hdisc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine ⟨(g : ℝ), fun x => ?_⟩
  rw [← hS]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    refine ⟨n, ?_⟩
    have h := congrArg Subtype.val hn
    simp only [AddSubgroup.coe_zsmul] at h
    rw [← h, zsmul_eq_mul]
  · rintro ⟨n, rfl⟩
    rw [← zsmul_eq_mul]
    exact S.zsmul_mem g.2 n

private theorem analytic_continuation_right_half_plane_valuation_height_bounds_5 {L G : ℂ → ℂ} {σ : ℝ} (hσ : σ < 2)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re}) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, 2 < s.re → L s = G s) : ∀ s : ℂ, σ < s.re → L s = G s := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_analytic_on_ball := hL.analyticOnNhd hU
  have w_analytic_at : AnalyticOnNhd ℂ G {s : ℂ | σ < s.re} := fun s _ => hG.analyticAt s
  have hpre : IsPreconnected {s : ℂ | σ < s.re} := (convex_halfSpace_re_gt σ).isPreconnected
  have h3 : (3 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (3 : ℂ).re
    norm_num
    linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : L =ᶠ[nhds (3 : ℂ)] G := by
    have hmem : {s : ℂ | (2 : ℝ) < s.re} ∈ nhds (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    exact h s hs
  intro s hs
  exact h_analytic_on_ball.eqOn_of_preconnected_of_eventuallyEq w_analytic_at hpre h3 homogeneous_form_eval_diophantine_approximation_main_2 hs

open scoped Classical in
private theorem conductor_formula_weierstrass (W : WeierstrassCurve ℤ) :
    curve_radical_bound W = ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl

private theorem conductor_at_least_one (W : WeierstrassCurve ℤ) : 1 ≤ curve_radical_bound W := by
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  change 0 < _
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs <;> positivity

private theorem log_lt_12 : Real.log 110592 < 12 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (110592 : ℝ) < 2.7182818283 ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 12

private theorem log_ratio_bound_valuation_height_bounds_5 {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (h : (M : ℝ) ≤ 110592 * N) :
    0 ≤ 1 + Real.log M ∧ 1 + Real.log M ≤ 13 + Real.log N := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ Real.log M := Real.log_nonneg hM'
  refine ⟨by linarith, ?_⟩
  have h1 : Real.log M ≤ Real.log (110592 * N) := Real.log_le_log (by linarith) h
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  linarith [log_lt_12]

private theorem fourth_root_ratio_bound {M N : ℕ} (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / 4 : ℝ) ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  calc (M : ℝ) ^ (1 / 4 : ℝ) ≤ (110592 * N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (110592 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / 4 : ℝ) ≤ ((19 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 19 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num

private theorem power_bound_via_divisor {M N : ℕ} (n : ℕ) (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have he0 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have he1 : (1 / (n + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  calc (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 * N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.rpow_le_rpow (by positivity) h he0
    _ = (110592 : ℝ) ^ (1 / (n + 1) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 110592 := Real.rpow_one _

private theorem height_coefficient_inequality_1 {a b x y S : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hx0 : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 19 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S ≤ 10 ^ 15 * b ^ 4 * y * S := by
  have corollary_Q : 0 ≤ b := ha0.trans hab
  have h1 : a ^ 4 * x ≤ b ^ 4 * (19 * y) := by gcongr
  have hP : 0 ≤ b ^ 4 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S = 10 ^ 13 * (a ^ 4 * x) * S := by ring
    _ ≤ 10 ^ 13 * (b ^ 4 * (19 * y)) * S := by gcongr
    _ = 19 / 100 * (10 ^ 15 * b ^ 4 * y * S) := by ring
    _ ≤ 10 ^ 15 * b ^ 4 * y * S := by nlinarith

private theorem height_coefficient_inequality_2 {C a b x y S : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hx0 : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 110592 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 15 * C * b ^ 3 * y * S := by
  have corollary_Q : 0 ≤ b := ha0.trans hab
  have hP : 0 ≤ C * b ^ 3 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 9 * b ^ 3 * (C * (110592 * y)) * S := by gcongr
    _ = 110592 / 10 ^ 6 * (10 ^ 15 * C * b ^ 3 * y * S) := by ring
    _ ≤ 10 ^ 15 * C * b ^ 3 * y * S := by nlinarith

private theorem height_bound_expression_nonneg {ε K : ℝ} (hK : 1 ≤ K) (N : ℕ) : 0 ≤ height_bound_expression_valuation_height_bounds_5 ε K N := by
  unfold height_bound_expression_valuation_height_bounds_5
  have : 0 ≤ K * (36 * (N : ℝ)) ^ (1 + ε) := mul_nonneg (by linarith) (by positivity)
  positivity

private theorem main_result_cusp_form_lfunction (h_root_intro : rational_multiple_bound) (h_extra_hypothesis_2 : nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_2) (frobenius_twist_evaluation : conductor_divides_discriminant_bound_valuation_height_bounds_5_2)
    (mellin_identity : mellin_lfunction_identity) (coeff_substitution : lfunction_is_hasse) {ε K : ℝ} (hε : 0 < ε) (h_frac_lt_five : ε < 1 / 5)
    (hK : 1 ≤ K) (h_abc_inequality : diophantine_approximation_height_bounds.abc_inequality ε K) (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ) (σ : ℝ) (L : ℂ → ℂ) (hΔ : W.Δ ≠ 0)
    (exists_orthogonal_nilpotent_element : ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|)
    (hg₂ : Λ.g₂ = (W.c₄ : ℂ) / 12) (hg₃ : Λ.g₃ = (W.c₆ : ℂ) / 216) (hM : 1 ≤ M)
    (hq : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
      (((W.baseChange ℚ).LFunction n : ℤ) : ℂ))
    (hw : w = 1 ∨ w = -1) (hf : ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ)
    (hσ : σ < 1) (h_theta_3 : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (h_decomposition : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) (complexification_tensor_lift : L 1 ≠ 0) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, σ < s.re → L s = G s) ∧ is_period_function f ∧
      (M : ℝ) ≤ 110592 * curve_radical_bound W ∧ ∀ B : ℝ, derivative_bound_case f G 0 B →
        ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧ ∀ r : ℚ, L 1 = r * Ω →
          |(r.num : ℝ)| ≤ 10 ^ 9 * (1 + Real.log M) ^ 3 * B * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := by
  have hper : period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) Λ :=
    ⟨by rw [hg₂, WeierstrassCurve.map_c₄]; simp, by rw [hg₃, WeierstrassCurve.map_c₆]; simp⟩
  have h_sequence_prop : elliptic_cusp_form_setup W Λ f := ⟨hΔ, exists_orthogonal_nilpotent_element, hper, hM, hq⟩
  have hfr : is_period_function f := by
    rcases hw with rfl | rfl
    · exact ⟨1, by simpa using hf⟩
    · exact ⟨-1, by simpa using hf⟩
  have h_sum_x_mul_pderiv := coeff_substitution W hΔ exists_orthogonal_nilpotent_element
  have h_cover_3 := h_extra_hypothesis_2 M f _ hM hq (by rw [h_sum_x_mul_pderiv.2.1]; norm_num) hfr
  have hdvd := frobenius_twist_evaluation W _ M hΔ h_sum_x_mul_pderiv h_cover_3
  have hN1 := conductor_at_least_one W
  have hMN : M ≤ 110592 * curve_radical_bound W :=
    Nat.le_of_dvd (by positivity) (by simpa using hdvd)
  obtain ⟨G, hG⟩ := (mellin_identity M f _ hM hq).1
  have gamma_reduced_eq : ∀ s : ℂ, σ < s.re → L s = G s := by
    refine analytic_continuation_right_half_plane_valuation_height_bounds_5 (by linarith) h_theta_3 hG.1 fun s hs => ?_
    rw [h_decomposition s (by linarith), hG.2 s hs]
    rfl
  refine ⟨G, gamma_reduced_eq, hfr, by exact_mod_cast hMN, fun B hB => ?_⟩
  obtain ⟨Ω, sym_implies⟩ := periodPair_lattice_cyclic Λ
  refine ⟨Ω, sym_implies, fun r hr => ?_⟩
  have h1 : L 1 = G 1 := gamma_reduced_eq 1 (by simpa using hσ)
  rw [h1] at hr complexification_tensor_lift
  exact h_root_intro ε K hε h_frac_lt_five hK h_abc_inequality W Λ M f G B h_sequence_prop hG hB Ω sym_implies r hr complexification_tensor_lift

theorem main_theorem_export : conjecture_a_valuation_height_bounds_5 := by
  intro h_root_intro h_extra_hypothesis_2 frobenius_twist_evaluation mellin_identity coeff_substitution ε K hε h_frac_lt_five hK h_abc_inequality
  refine ⟨?_, fun n => ?_⟩
  · intro W Λ M f w σ L hΔ exists_orthogonal_nilpotent_element hg₂ hg₃ hM hq hw hf hσ h_theta_3 h_decomposition _ complexification_tensor_lift
    obtain ⟨G, -, hfr, hMN, log_bound⟩ := main_result_cusp_form_lfunction h_root_intro h_extra_hypothesis_2 frobenius_twist_evaluation mellin_identity coeff_substitution hε h_frac_lt_five hK h_abc_inequality
      W Λ M f w σ L hΔ exists_orthogonal_nilpotent_element hg₂ hg₃ hM hq hw hf hσ h_theta_3 h_decomposition complexification_tensor_lift
    obtain ⟨Ω, sym_implies, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := log_bound _ (Or.inl ⟨hfr, rfl⟩)
    refine ⟨Ω, sym_implies, fun r hr => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure r hr).trans ?_⟩
    rw [← conductor_formula_weierstrass]
    obtain ⟨ha0, hab⟩ := log_ratio_bound_valuation_height_bounds_5 hM (conductor_at_least_one W) hMN
    have hx := fourth_root_ratio_bound hMN
    have hS := height_bound_expression_nonneg (ε := ε) hK (curve_radical_bound W)
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one]
    exact height_coefficient_inequality_1 ha0 hab (by positivity) (by positivity) hx hS
  · intro W Λ M f w σ L hΔ exists_orthogonal_nilpotent_element hg₂ hg₃ hM hq hw hf hσ h_theta_3 h_decomposition morphism_evaluation_at_points complexification_tensor_lift
    obtain ⟨G, gamma_reduced_eq, -, hMN, log_bound⟩ := main_result_cusp_form_lfunction h_root_intro h_extra_hypothesis_2 frobenius_twist_evaluation mellin_identity coeff_substitution hε h_frac_lt_five hK h_abc_inequality
      W Λ M f w σ L hΔ exists_orthogonal_nilpotent_element hg₂ hg₃ hM hq hw hf hσ h_theta_3 h_decomposition complexification_tensor_lift
    have h_last_component : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => by
      rw [← gamma_reduced_eq s (by linarith)]
      exact morphism_evaluation_at_points s hs
    obtain ⟨Ω, sym_implies, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := log_bound _ (Or.inr ⟨h_last_component, n, rfl⟩)
    refine ⟨Ω, sym_implies, fun r hr => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure r hr).trans ?_⟩
    rw [← conductor_formula_weierstrass]
    obtain ⟨ha0, hab⟩ := log_ratio_bound_valuation_height_bounds_5 hM (conductor_at_least_one W) hMN
    have hx := power_bound_via_divisor n hMN
    have hS := height_bound_expression_nonneg (ε := ε) hK (curve_radical_bound W)
    exact height_coefficient_inequality_2 (Nat.cast_nonneg _) ha0 hab (by positivity) (by positivity) hx hS

end valuation_height_bounds_4
