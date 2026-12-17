module
public import Proofs.modular_fourier_bounds
public import Proofs.power_series_vanishing
public import Proofs.modular_j_derivative

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p}
  {m : mat2_zmod_p p → Fin r → Fin r → cyclotomic_subring p} {R : mat2_zmod_p p → ℍ → ℍ → ℂ}

theorem analytic_order_at_le_of_isBigO {f : ℂ → ℂ} {z₀ : ℂ} {M : ℕ} (hf : AnalyticAt ℂ f z₀)
    (h : f =O[𝓝[≠] z₀] fun z => (z - z₀) ^ M) : (M : ℕ∞) ≤ analyticOrderAt f z₀ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  have h_degree_bound_18 : k < M := by rw [← hk] at hlt; exact_mod_cast hlt
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hk.symm
  have hO : g =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (M - k) := by
    refine (h.mul (isBigO_refl (fun z => ((z - z₀) ^ k)⁻¹) _)).congr' ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with z hz kernel_nonzero
      have := pow_ne_zero k (sub_ne_zero.mpr kernel_nonzero)
      rw [hz, smul_eq_mul]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with z kernel_nonzero
      exact (pow_sub₀ _ (sub_ne_zero.mpr kernel_nonzero) h_degree_bound_18.le).symm
  have h0 : Tendsto (fun z : ℂ => (z - z₀) ^ (M - k)) (𝓝[≠] z₀) (𝓝 0) := by
    have hc : Continuous fun z : ℂ => (z - z₀) ^ (M - k) := by fun_prop
    simpa [Nat.sub_ne_zero_of_lt h_degree_bound_18] using (hc.tendsto z₀).mono_left nhdsWithin_le_nhds
  exact hg0 (tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hO.trans_tendsto h0))

private theorem petersson_kernel_norm_bounded (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) :
    ∃ Y B : ℝ, ∀ τ₁ τ₂ : ℍ, Y ≤ τ₁.im → Y ≤ τ₂.im → ‖log_series_term c ψ τ₁ τ₂‖ ≤ B := by
  obtain ⟨C, K, hc⟩ := H.fourier_coefficient_subexponential_bound
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlim : Tendsto (fun τ : ℍ => exp |K| * ‖qParam p τ‖) atImInfty (𝓝 0) := by
    simpa using (qParam_tendsto_atImInfty hp).norm.const_mul (exp |K|)
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (hlim.eventually (ge_mem_nhds one_half_pos))
  have g₁ : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => (1 / 2) ^ (j + 1))
      Summable.of_finite g₁ (fun _ => zero_le_one) (fun j => by positivity)
  have g₄ := (Summable.mul_of_nonneg (f := fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left (3 / 2 * |C|)
  refine ⟨Y, _, fun τ₁ τ₂ h₁ h₂ => tsum_of_norm_bounded g₄.hasSum fun ⟨i, x, j⟩ => ?_⟩
  have hE : 1 ≤ exp |K| := Real.one_le_exp (abs_nonneg K)
  have k₁ : exp |K| * ‖qParam p τ₁‖ ≤ 1 / 2 := hY τ₁ h₁
  have k₂ : exp |K| * ‖qParam p τ₂‖ ≤ 1 / 2 := hY τ₂ h₂
  have l₁ : ‖qParam p τ₁‖ ≤ 1 / 2 := (le_mul_of_one_le_left (norm_nonneg _) hE).trans k₁
  have l₂ : ‖qParam p τ₂‖ ≤ 1 := by linarith [le_mul_of_one_le_left (norm_nonneg (qParam p τ₂)) hE]
  set y : ℂ := ZMod.stdAddChar x * qParam p τ₁ ^ (i + 1) * qParam p τ₂ ^ (j + 1) with hy
  have h_y_pow_ne_zero : ‖y‖ = ‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1) := by
    simp [hy, ZMod.stdAddChar_apply]
  have h_j_bound_2 : ‖-y‖ ≤ 1 / 2 := by
    rw [norm_neg, h_y_pow_ne_zero]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) l₂)).trans
      ((pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)).trans l₁)
  have nonvanishing_log_representation := Complex.norm_log_one_add_half_le_self h_j_bound_2
  rw [norm_neg, ← sub_eq_add_neg, h_y_pow_ne_zero] at nonvanishing_log_representation
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      ((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j),
      sq_nonneg ((i : ℝ) + 1), sq_nonneg ((j : ℝ) + 1), Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) j]
  have h_deg : ‖(cocycle_eval c ψ (i + 1 : ℕ) x (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) := by
    rw [Complex.norm_intCast, ← pow_add, ← Real.exp_nat_mul, Nat.cast_add (i + 1), mul_comm _ |K|]
    refine (hc ψ hψ _ _).trans ?_
    gcongr
    · exact le_abs_self C
    · exact le_abs_self K
  rw [norm_mul]
  calc _ ≤ |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) *
          (3 / 2 * (‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1))) := by gcongr
    _ = 3 / 2 * |C| * ((exp |K| * ‖qParam p τ₁‖) ^ (i + 1) *
          (1 * (exp |K| * ‖qParam p τ₂‖) ^ (j + 1))) := by ring
    _ ≤ _ := by gcongr

private theorem j_invariant_separation_and_asymptotics : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y ≤ τ₁.im → Y ≤ τ₂.im →
    modular_j_invariant_ratio τ₁ = modular_j_invariant_ratio τ₂ → (∃ k : ℤ, (τ₂ : ℂ) = τ₁ + k) ∧
      (fun τ : ℍ => (τ : ℂ) - τ₂) =O[𝓝 τ₂] fun τ => modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ := by
  obtain ⟨δ, hδ, kernel_nonzero⟩ := qparam_injective_near_cusp
  have h4 : ∀ᶠ τ : ℍ in atImInfty, ModularForm.E₄ τ ≠ 0 :=
    (EisensteinSeries.tendsto_E_atImInfty).eventually_ne one_ne_zero
  have reduction_coordinate_height_dichotomy : ∀ᶠ τ : ℍ in atImInfty, ModularForm.E₆ τ ≠ 0 :=
    (EisensteinSeries.tendsto_E_atImInfty).eventually_ne one_ne_zero
  have hq : ∀ᶠ τ : ℍ in atImInfty, ‖qParam 1 (τ : ℂ)‖ ≤ δ :=
    (qParam_tendsto_atImInfty one_pos).norm.eventually (ge_mem_nhds (by simpa using hδ))
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (h4.and (reduction_coordinate_height_dichotomy.and hq))
  refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ⟨?_, ?_⟩⟩
  · have h_eq_q : qParam 1 (τ₂ : ℂ) = qParam 1 (τ₁ : ℂ) := by
      by_contra h
      exact kernel_nonzero τ₂ τ₁ (hY τ₂ h₂).2.2 (hY τ₁ h₁).2.2 h hj.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h_eq_q
    refine ⟨k, mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
    push_cast at hk
    linear_combination hk
  · have hd := derivative_of_j_invariant τ₂
    have moller_character_formula : -(2 * π * Complex.I) * ModularForm.E₄ τ₂ ^ 2 * ModularForm.E₆ τ₂ /
        ModularForm.discriminant τ₂ ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.two_pi_I_ne_zero)
        (pow_ne_zero _ (hY τ₂ h₂).1)) (hY τ₂ h₂).2.1) (ModularForm.discriminant_ne_zero τ₂)
    have := ((hd.isTheta_sub moller_character_formula).symm.isBigO.comp_tendsto ((continuous_coe.tendsto τ₂).prodMk
      (tendsto_const_pure (b := (τ₂ : ℂ))))).neg_right
    refine this.congr (fun _ => rfl) fun τ => ?_
    simp [hj]

private theorem cocycle_coefficient_nonneg_and_bounded (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t)
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (x : ZMod p) : 0 ≤ cocycle_eval c ψ a x d ∧
      (cocycle_eval c ψ a x d ≠ 0 → a ≤ m₀ ∧ d ≤ m₀) := by
  obtain ⟨-, -, -, ideal_restriction_norm_bound, hcong, -, every_mv_polynomial_is_bounded, -⟩ := H.2.2 ψ hψ
  unfold cocycle_eval
  rw [show -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) by push_cast; ring]
  by_cases hle : a * d ≤ m₀
  · refine ⟨?_, fun _ => ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hc : ((a * d : ℕ) : ZMod p) = (matrix_entry_valuation_height_bounds_5 (p := p) a x d).det
    · have h := (every_mv_polynomial_is_bounded (a * d) (matrix_entry_valuation_height_bounds_5 a x d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ orbital_integral_weight ψ (matrix_entry_valuation_height_bounds_5 (p := p) (a : ℤ) x (d : ℤ)) (a * d) := by
        unfold orbital_integral_weight; positivity
      exact_mod_cast (le_trans (by positivity) h :
        (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (matrix_entry_valuation_height_bounds_5 a x d) : ℝ))
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [ideal_restriction_norm_bound _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]
    simp

private def index_finset_valuation_height_bounds_5 (p : ℕ) [Fact p.Prime] (m₀ : ℕ) : Finset (ℕ × ℕ × ZMod p) :=
  Finset.Icc 1 m₀ ×ˢ Finset.Icc 1 m₀ ×ˢ Finset.univ

private def equivariance_condition_scaled_gamma_and_measure_construction (x : ℕ × ℕ × ZMod p) : Prop := x.1 = x.2.1 ∧ p ∣ x.1 ∧ x.2.2 = 0

private def exponent_weight_nat (c : cocycle_type p) (ψ : mat2_zmod_p p) (x : ℕ × ℕ × ZMod p) : ℕ :=
  (24 * cocycle_eval c ψ x.1 x.2.2 x.2.1).toNat

private noncomputable def q_series_factor (x : ℕ × ℕ × ZMod p) (τ₁ : ℍ) (z : ℂ) : ℂ :=
  qParam p z ^ x.2.1 - ZMod.stdAddChar x.2.2 * qParam p τ₁ ^ x.1

open Classical in
private noncomputable def normalized_factor (x : ℕ × ℕ × ZMod p) (τ₁ τ₂ : ℍ) : ℂ :=
  q_series_factor x τ₁ τ₂ / if equivariance_condition_scaled_gamma_and_measure_construction x then modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂ else 1

open Classical in
private theorem as_sum_2 (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) :
    correction_exponent_valuation_height_bounds_5 c ψ m₀ = (∑ x ∈ index_finset_valuation_height_bounds_5 p m₀ with equivariance_condition_scaled_gamma_and_measure_construction x, exponent_weight_nat c ψ x : ℕ) := by
  have hp := (Fact.out : p.Prime).pos
  have key : ∀ k : ℕ, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0 =
      cocycle_eval c ψ (p * k : ℕ) 0 (p * k : ℕ) := by
    intro k
    rw [cocycle_eval, sq]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5]
  have hE : ∀ x ∈ (index_finset_valuation_height_bounds_5 p m₀).filter equivariance_condition_scaled_gamma_and_measure_construction,
      ((exponent_weight_nat c ψ x : ℕ) : ℤ) = 24 * cocycle_eval c ψ x.1 x.2.2 x.2.1 := fun x hx => by
    simp only [index_finset_valuation_height_bounds_5, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    have := (cocycle_coefficient_nonneg_and_bounded H hψ hx.1.1.1 hx.1.2.1.1 x.2.2).1
    exact Int.toNat_of_nonneg (by omega)
  rw [Nat.cast_sum, Finset.sum_congr rfl hE, correction_exponent_valuation_height_bounds_5, ← Finset.mul_sum]
  simp only [key]
  congr 1
  refine Finset.sum_bij_ne_zero (fun k _ _ => (p * k, p * k, 0)) (fun k hk h0 => ?_)
    (fun k _ _ k' _ _ h => Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
    (fun ⟨a, d, x⟩ hx h0 => ?_) fun _ _ _ => rfl
  · have h1 : 1 ≤ p * k := Nat.mul_pos hp (Finset.mem_Icc.mp hk).1
    have := ((cocycle_coefficient_nonneg_and_bounded H hψ h1 h1 0).2 h0).1
    simp [index_finset_valuation_height_bounds_5, equivariance_condition_scaled_gamma_and_measure_construction, h1, this]
  · simp only [index_finset_valuation_height_bounds_5, equivariance_condition_scaled_gamma_and_measure_construction, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨h1, h2⟩, -⟩, rfl, ⟨k, rfl⟩, rfl⟩ := hx
    exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1, by nlinarith⟩, h0, rfl⟩

private theorem product_formula_main_identity (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) :
    triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ ^ 24 / (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ correction_exponent_valuation_height_bounds_5 c ψ m₀ =
      ∏ x ∈ index_finset_valuation_height_bounds_5 p m₀, normalized_factor x τ₁ τ₂ ^ exponent_weight_nat c ψ x := by
  classical
  simp only [normalized_factor, div_pow, Finset.prod_div_distrib, ite_pow, one_pow]
  rw [as_sum_2 H hψ, zpow_natCast, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum,
    triple_product_valuation_height_bounds_5, index_finset_valuation_height_bounds_5, Finset.prod_product, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Finset.prod_product, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le
    (cocycle_coefficient_nonneg_and_bounded H hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 x).1
  simp only [exponent_weight_nat, q_series_factor, hk, zpow_natCast, ← pow_mul]
  congr 1
  omega

private theorem q_factor_is_bigO {x : ℕ × ℕ × ZMod p} {τ₁ τ₂ : ℍ} {y : ℤ}
    (hy : (y : ZMod p) = x.2.2) (h : x.1 * (τ₁ : ℂ) + y = x.2.1 * τ₂) :
    (fun τ : ℍ => q_series_factor x τ₁ τ) =O[𝓝 τ₂] fun τ => (τ : ℂ) - τ₂ := by
  have h0 : q_series_factor x τ₁ τ₂ = 0 := by
    rw [q_series_factor, ← hy, ZMod.stdAddChar_coe, qParam, qParam, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add, sub_eq_zero]
    congr 1
    push_cast
    linear_combination (-2 * π * Complex.I / p) * h
  have hd : DifferentiableAt ℂ (q_series_factor x τ₁) τ₂ := by unfold q_series_factor; fun_prop
  simpa [h0, Function.comp_def] using hd.isBigO_sub.comp_tendsto (continuous_coe.tendsto τ₂)

private def nondegenerate_condition_valuation_height_bounds_5 (τ₁ τ₂ : ℍ) (x : ℕ × ℕ × ZMod p) : Prop :=
  ∃ y : ℤ, (y : ZMod p) = x.2.2 ∧ x.1 * (τ₁ : ℂ) + y = x.2.1 * τ₂ ∧ ¬(equivariance_condition_scaled_gamma_and_measure_construction x ∧ (x.1 : ℤ) ∣ y)

private theorem discriminant_continuous : Continuous ModularForm.discriminant :=
  CuspForm.discriminant.holo'.continuous

private theorem j_invariant_continuity : Continuous modular_j_invariant_ratio :=
  ((ModularFormClass.holo ModularForm.E₄).continuous.pow 3).div discriminant_continuous
    ModularForm.discriminant_ne_zero

private theorem discriminant_modular_form_continuity (k : Fin 2) : Continuous (discriminant_modular_form_valuation_height_bounds_5 k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ f : ℍ → ℂ, Continuous f → (∀ τ, 0 < (f τ).im) →
      Continuous fun τ => ModularForm.discriminant (ofComplex (f τ)) := fun f hf h => by
    simp only [fun τ => ofComplex_apply_of_im_pos (h τ)]
    exact discriminant_continuous.comp (hf.upperHalfPlaneMk h)
  unfold discriminant_modular_form_valuation_height_bounds_5
  split_ifs
  · exact key _ (by fun_prop) fun τ => by simpa using mul_pos hp τ.im_pos
  all_goals
    exact key _ (by fun_prop) fun τ => by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos τ.im_pos hp

open Classical in
private theorem big_o_bound_for_coefficient_function {τ₁ τ₂ : ℍ}
    (left_kernel_of_one_minus_eps : modular_j_invariant_ratio τ₁ = modular_j_invariant_ratio τ₂ → (∃ k : ℤ, (τ₂ : ℂ) = τ₁ + k) ∧
      (fun τ : ℍ => (τ : ℂ) - τ₂) =O[𝓝 τ₂] fun τ => modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ)
    (x : ℕ × ℕ × ZMod p) : (fun τ => normalized_factor x τ₁ τ) =O[𝓝 τ₂]
      fun τ => if nondegenerate_condition_valuation_height_bounds_5 τ₁ τ₂ x then (τ : ℂ) - τ₂ else 1 := by
  have hU : (fun τ : ℍ => q_series_factor x τ₁ τ) =O[𝓝 τ₂]
      fun τ => if nondegenerate_condition_valuation_height_bounds_5 τ₁ τ₂ x then (τ : ℂ) - τ₂ else 1 := by
    split_ifs with h
    · obtain ⟨y, hy, h, -⟩ := h
      exact q_factor_is_bigO hy h
    · have : Continuous fun τ : ℍ => q_series_factor x τ₁ τ := by unfold q_series_factor; fun_prop
      exact (this.tendsto τ₂).isBigO_one ℂ
  unfold normalized_factor
  by_cases hd : equivariance_condition_scaled_gamma_and_measure_construction x
  swap
  · simpa [hd] using hU
  simp only [hd, ↓reduceIte]
  by_cases hj : modular_j_invariant_ratio τ₁ = modular_j_invariant_ratio τ₂
  · obtain ⟨⟨k, hk⟩, hO⟩ := left_kernel_of_one_minus_eps hj
    have hnc : ¬nondegenerate_condition_valuation_height_bounds_5 τ₁ τ₂ x := by
      rintro ⟨y, -, h, hn⟩
      refine hn ⟨hd, k, Int.cast_injective (α := ℂ) ?_⟩
      rw [← hd.1, hk] at h
      push_cast
      linear_combination h
    simp only [hnc, ↓reduceIte]
    refine (isBigO_one_iff ℂ).mpr (div_isBoundedUnder_of_isBigO
      ((q_factor_is_bigO (y := x.1 * k) ?_ ?_).trans hO))
    · rw [hd.2.2, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd.2.1,
        zero_mul]
    · rw [← hd.1, hk]
      push_cast
      ring
  · have hc : ContinuousAt (fun τ => (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ)⁻¹) τ₂ :=
      (continuous_const.sub j_invariant_continuity).continuousAt.inv₀ (sub_ne_zero.mpr hj)
    simpa [div_eq_mul_inv] using hU.mul (hc.tendsto.isBigO_one ℂ)

theorem modular_form_approximation_structure.R_expansion_as_double_sum (h : modular_form_approximation_structure c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : R ψ τ₁ τ₂ = ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i τ₁) * b i' τ₂ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  rw [← inv_mul_cancel_left₀ hn (R ψ τ₁ τ₂), h.tensor ψ τ₁ τ₂ hψ, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem modular_form_approximation_structure.basis_function_analytic_on_upper_half_plane (h : modular_form_approximation_structure c m₀ N₀ t A r b β n m R) (i : Fin r) :
    AnalyticOnNhd ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (h.expansion i).1).analyticOnNhd isOpen_upperHalfPlaneSet

theorem modular_form_approximation_structure.R_analytic_on_upper_half_plane (h : modular_form_approximation_structure c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (τ₁ : ℍ) : AnalyticOnNhd ℂ (fun z => R ψ τ₁ (ofComplex z)) {z | 0 < z.im} := by
  simp only [h.R_expansion_as_double_sum hψ]
  exact fun z hz => Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (h.basis_function_analytic_on_upper_half_plane i z hz)

open Classical in
private theorem analytic_order_lower_bound_valuation_height_bounds_5_2 (h : modular_form_approximation_structure c m₀ N₀ t A r b β n m R)
    (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ((∑ x ∈ index_finset_valuation_height_bounds_5 p m₀ with nondegenerate_condition_valuation_height_bounds_5 τ₁ τ₂ x, exponent_weight_nat c ψ x : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y₁, B, hB⟩ := petersson_kernel_norm_bounded H hψ
  obtain ⟨Y₂, left_kernel_of_one_minus_eps⟩ := j_invariant_separation_and_asymptotics
  obtain ⟨C, hC⟩ := h.agree ψ hψ
  refine ⟨max (max Y₁ Y₂) (max C 1), fun τ₁ τ₂ h₁ h₂ => ?_⟩
  simp only [max_lt_iff] at h₁ h₂
  replace left_kernel_of_one_minus_eps := left_kernel_of_one_minus_eps τ₁ τ₂ h₁.1.2.le h₂.1.2.le
  have hasFDeriv_im_of_hasDerivAt : ∀ {Y : ℝ}, Y < τ₂.im → ∀ᶠ τ in 𝓝 τ₂, Y < τ.im := fun hY =>
    continuous_im.continuousAt.eventually (lt_mem_nhds hY)
  have kernel_nonzero : ∀ᶠ τ in 𝓝[≠] τ₂, modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ := by
    by_cases hj : modular_j_invariant_ratio τ₁ = modular_j_invariant_ratio τ₂
    · filter_upwards [nhdsWithin_le_nhds (left_kernel_of_one_minus_eps hj).2.eq_zero_imp, self_mem_nhdsWithin] with τ h1 h2 h3
      exact h2 (UpperHalfPlane.ext (sub_eq_zero.mp (h1 (sub_eq_zero.mpr h3))))
    · exact nhdsWithin_le_nhds (j_invariant_continuity.continuousAt.eventually_ne (Ne.symm hj)
        |>.mono fun _ => Ne.symm)
  have exp_nilpotent_intertiner : (fun τ => Complex.exp (log_series_term c ψ τ₁ τ) ^ 24) =O[𝓝 τ₂] fun _ => (1 : ℂ) := by
    refine IsBigO.of_bound (exp B ^ 24) ((hasFDeriv_im_of_hasDerivAt h₂.1.1).mono fun τ hτ => ?_)
    rw [norm_one, mul_one, norm_pow, Complex.norm_exp]
    gcongr
    exact (Complex.re_le_norm _).trans (hB τ₁ τ h₁.1.1.le hτ.le)
  set G : ℍ → ℂ := fun τ => (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) *
    (qParam p τ₁ ^ (-weighted_cocycle_sum 0 c ψ m₀) * qParam p τ ^ (-weighted_cocycle_sum 1 c ψ m₀)) ^ 24 *
    (discriminant_modular_form_valuation_height_bounds_5 0 ψ τ₁ * discriminant_modular_form_valuation_height_bounds_5 1 ψ τ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ)) ^ N₀ with hG
  have h_continuous_on_2 : Continuous G :=
    (continuous_const.mul ((continuous_const.mul ((continuous_qParam.comp continuous_coe).zpow₀ _
      fun _ => Or.inl (qParam_ne_zero _))).pow _)).mul
      (((continuous_const.mul (discriminant_modular_form_continuity 1)).div
        (continuous_const.mul discriminant_continuous) fun τ => mul_ne_zero
          (ModularForm.discriminant_ne_zero _) (ModularForm.discriminant_ne_zero _)).pow _)
  have hP := IsBigO.finsetProd (s := index_finset_valuation_height_bounds_5 p m₀) fun x _ =>
    (big_o_bound_for_coefficient_function left_kernel_of_one_minus_eps x).pow (exponent_weight_nat c ψ x)
  simp only [ite_pow, one_pow, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum] at hP
  have hR : (fun τ => R ψ τ₁ τ) =O[𝓝[≠] τ₂] fun τ : ℍ =>
      ((τ : ℂ) - τ₂) ^ ∑ x ∈ index_finset_valuation_height_bounds_5 p m₀ with nondegenerate_condition_valuation_height_bounds_5 τ₁ τ₂ x, exponent_weight_nat c ψ x := by
    refine ((((h_continuous_on_2.tendsto τ₂).isBigO_one ℂ).mul exp_nilpotent_intertiner).mul hP).mono nhdsWithin_le_nhds
      |>.congr' ?_ (by simp)
    filter_upwards [kernel_nonzero, nhdsWithin_le_nhds (hasFDeriv_im_of_hasDerivAt h₂.2.2)] with τ h1 h2
    rw [hC τ₁ τ (by nlinarith [h₁.2.1, h₁.2.2]) h1, ← product_formula_main_identity H hψ, main_formula, main_expression_two_var]
    simp only [hG]
    ring
  refine analytic_order_at_le_of_isBigO (h.R_analytic_on_upper_half_plane hψ τ₁ _ τ₂.im_pos) ?_
  rw [← isOpenEmbedding_coe.map_nhdsWithin_preimage_eq, isBigO_map]
  simpa [Function.comp_def, Set.preimage_compl, ← Set.image_singleton,
    Set.preimage_image_eq _ coe_injective] using hR

open Classical in
private theorem matrix_sum_le_coefficient_sum (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) {τ₁ τ₂ : ℍ}
    {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    (hs : ∀ X ∈ s, perm_preserves_agreement_sets X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) :
    ∑ X ∈ s, (24 * modified_coefficient c ψ X).toNat ≤
      ∑ x ∈ index_finset_valuation_height_bounds_5 p m₀ with nondegenerate_condition_valuation_height_bounds_5 τ₁ τ₂ x, exponent_weight_nat c ψ x := by
  set ι : Matrix (Fin 2) (Fin 2) ℤ → ℕ × ℕ × ZMod p := fun X =>
    ((X 0 0).toNat, (X 1 1).toNat, (X 0 1 : ZMod p)) with hι
  have key : ∀ X ∈ s, ∃ (a d : ℕ) (y : ℤ), X = !![(a : ℤ), y; 0, d] ∧ 1 ≤ a ∧ 1 ≤ d ∧
      a * (τ₁ : ℂ) + y = d * τ₂ := fun X hX => by
    obtain ⟨⟨det_bound_divisibility, hc⟩, eval_sum_result, h_val_bound_8⟩ := hs X hX
    rw [Matrix.det_fin_two, eval_sum_result, mul_zero, sub_zero] at det_bound_divisibility
    have hd_one_one : 0 < X 1 1 := (mul_pos_iff_of_pos_left h_val_bound_8).mp det_bound_divisibility
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h_val_bound_8.le
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hd_one_one.le
    refine ⟨a, d, X 0 1, ?_, by omega, by omega, by simpa [ha, hd, eval_sum_result] using hc⟩
    rw [← ha, ← hd, ← eval_sum_result]
    exact Matrix.eta_fin_two X
  have hmem : ∀ X ∈ s, (24 * modified_coefficient c ψ X).toNat ≠ 0 →
      ι X ∈ (index_finset_valuation_height_bounds_5 p m₀).filter (nondegenerate_condition_valuation_height_bounds_5 τ₁ τ₂) ∧
        (24 * modified_coefficient c ψ X).toNat = exponent_weight_nat c ψ (ι X) := fun X hX h0 => by
    obtain ⟨a, d, y, rfl, ha, hd, hc⟩ := key X hX
    have h_root_eq : ι !![(a : ℤ), y; 0, d] = (a, d, (y : ZMod p)) := by simp [hι]
    have hL : c ψ (-(!![(a : ℤ), y; 0, d]).det) ((!![(a : ℤ), y; 0, d]).map ((↑) : ℤ → ZMod p)) =
        cocycle_eval c ψ a y d := by
      rw [cocycle_eval, Matrix.det_fin_two_of, mul_zero, sub_zero]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5]
    rw [h_root_eq]
    unfold modified_coefficient at h0 ⊢
    split_ifs at h0 ⊢ with hm
    · simp at h0
    rw [hL] at h0 ⊢
    obtain ⟨h1, h2⟩ := (cocycle_coefficient_nonneg_and_bounded H hψ ha hd y).2 fun h => by simp [h] at h0
    refine ⟨Finset.mem_filter.mpr ⟨by simp [index_finset_valuation_height_bounds_5, *], y, rfl, hc, ?_⟩, rfl⟩
    rintro ⟨⟨block_sign_matrix, ⟨k, hk⟩, -⟩, u, hu⟩
    dsimp only at block_sign_matrix hk hu
    refine hm ⟨k, ⟨!![1, u; 0, 1], by simp⟩, ?_⟩
    rw [← block_sign_matrix, hu, hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun X hX =>
    (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).2, ← Finset.sum_image]
  · refine Finset.sum_le_sum_of_subset fun x hx => ?_
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
    exact (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).1
  · intro X hX X' hX' h
    obtain ⟨a, d, y, rfl, -, -, hc⟩ := key X (Finset.mem_filter.mp hX).1
    obtain ⟨a', d', y', rfl, -, -, hc'⟩ := key X' (Finset.mem_filter.mp hX').1
    simp only [hι, Prod.mk.injEq] at h
    obtain rfl : a = a' := by simpa using h.1
    obtain rfl : d = d' := by simpa using h.2.1
    rw [Int.cast_injective (α := ℂ) (add_left_cancel (hc.trans hc'.symm))]

theorem modular_form_approximation_structure.analytic_order_bound_via_matrices_valuation_height_bounds_5_2 (h : modular_form_approximation_structure c m₀ N₀ t A r b β n m R)
    (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ∀ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, perm_preserves_agreement_sets X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) →
        ((∑ X ∈ s, (24 * modified_coefficient c ψ X).toNat : ℕ) : ℕ∞) ≤
          analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y, hY⟩ := analytic_order_lower_bound_valuation_height_bounds_5_2 h H hψ
  exact ⟨Y, fun τ₁ τ₂ h₁ h₂ s hs =>
    (Nat.cast_le.mpr (matrix_sum_le_coefficient_sum H hψ hs)).trans (hY τ₁ τ₂ h₁ h₂)⟩

end valuation_height_bounds_4
