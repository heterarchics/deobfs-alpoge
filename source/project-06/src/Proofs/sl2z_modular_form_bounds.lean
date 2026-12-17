module
public import Proofs.fourier_modular_norm
public import Proofs.qparam_coeff_symmetry
public import Proofs.modular_construction_holds
public import Proofs.modular_form_good_limit
public import Proofs.sl2_matrix_action_invariance
public import Proofs.modular_j_function_bounds
import all Proofs.petersson_kernel_asymptotics
import all Proofs.analytic_order_modular_bound
import all Proofs.modular_form_good_limit

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p} {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → teichmuller_ring p}
  {m : subgroup_type p → Fin r → Fin r → teichmuller_ring p} {R : subgroup_type p → ℍ → ℍ → ℂ}

theorem sl2_int_reduction_det_nonzero (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [H.reduction_mod_N_preserves_det, g.2]; simp

theorem structure_pseudo_modular_data.r_equivariance_under_sl2z (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) (ψ : subgroup_type p) (g₁ g₂ : SL(2, ℤ)) (τ₁ τ₂ : ℍ) (hψ : ψ.submodule_predicate_via_naturals t) :
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂ := by
  have e : subgroup_map p (1 : SL(2, ℤ)).1 = 1 := by simp
  have h1 := h.isometry_equivariance_of_bilinear_form ψ g₂ 1 τ₁ τ₂ hψ
  have h2 := h.isometry_equivariance_of_bilinear_form ψ 1 g₁ τ₁ τ₂ hψ
  rw [e, one_smul] at h1 h2
  exact ⟨h1, h2.symm⟩

theorem good_coefficient_system.coefficient_neg_k_bounds (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {k : ℕ} (hk : 0 < k) (X : mat2_zmod_p p) :
    0 ≤ c ψ (-(k : ℤ)) X ∧ c ψ (-(k : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X k := by
  obtain ⟨-, -, -, ideal_restriction_norm_bound, hcong, -, every_mv_polynomial_is_bounded, -⟩ := H.2.2 ψ hψ
  have := wt_nonneg_algebraic_number_theory_minkowski t.1 t.2 ψ X k
  by_cases a : k ≤ m₀ ∧ (k : ZMod p) = X.det
  · exact ⟨Int.cast_nonneg_iff (R := ℝ).1 (le_trans (by positivity) (every_mv_polynomial_is_bounded k X hk a.1 a.2).1), (every_mv_polynomial_is_bounded k X hk a.1 a.2).2⟩
  · rw [show c ψ (-(k : ℤ)) X = 0 from (not_and_or.1 a).elim (fun a => ideal_restriction_norm_bound _ _ (by omega))
      fun a => hcong _ _ (by simpa using a)]
    exact ⟨le_rfl, by push_cast; positivity⟩

theorem coefficient_ad_nonneg_and_bounded (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (x : ZMod p) :
    0 ≤ cocycle_eval c ψ a x d ∧ (cocycle_eval c ψ a x d ≠ 0 → a ≤ m₀ ∧ d ≤ m₀) := by
  refine ⟨(H.coefficient_neg_k_bounds hψ (Nat.mul_pos ha hd) _).1, fun h => ?_⟩
  have : a * d ≤ m₀ := not_lt.1 fun k => h ((H.2.2 ψ hψ).2.2.2.1 _ _ (neg_lt_neg (by exact_mod_cast k)))
  exact ⟨by nlinarith, by nlinarith⟩

theorem unit_norm_existence_for_normalized_form (k : Fin 2) (ψ : mat2_zmod_p p) :
    ∃ ω, ‖ω‖ = 1 ∧ HasGoodLimit p (fun τ => discriminant_modular_form_valuation_height_bounds_5 k ψ τ / ModularForm.discriminant τ) ω := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hΔ : HasGoodLimit p (fun τ => ModularForm.discriminant τ) 1 := by
    simpa using discriminant_qparam_relation (p := p) (k := p) 0 one_pos one_pos one_ne_zero fun τ => by
      simp [qparam_p_th_power_eq_qparam_1]
  obtain ⟨a, b, d, ha, hd, ω, hω, he, hD⟩ : ∃ a b d : ℕ, 0 < a ∧ 0 < d ∧ ∃ ω : ℂ, ω ^ p = 1 ∧
      (discriminant_modular_form_valuation_height_bounds_5 k ψ = fun τ : ℍ => ModularForm.discriminant (ofComplex ((a * (τ : ℂ) + b) / d))) ∧
      ∃ k : ℕ, ∀ τ : ℍ, qParam 1 ((a * (τ : ℂ) + b) / d) = ω * qParam p τ ^ k := by
    by_cases h : ψ 1 0 = 0
    · refine ⟨p, 0, 1, hp0, one_pos, 1, one_pow _, by funext τ; simp [discriminant_modular_form_valuation_height_bounds_5, h], p * p,
        fun τ => ?_⟩
      rw [pow_mul, qparam_p_th_power_eq_qparam_1]
      simp only [qParam, ← Complex.exp_nat_mul, one_mul]
      congr 1
      push_cast
      ring
    · set b := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hb
      refine ⟨1, b, p, one_pos, hp0, Complex.exp (2 * π * Complex.I * b / p), ?_,
        by funext τ; simp [discriminant_modular_form_valuation_height_bounds_5, h, hb], 1, fun τ => ?_⟩
      · rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul_two_pi_mul_I b]
        congr 1
        field_simp
      · simp only [qParam, pow_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring
  obtain ⟨l, hl⟩ := hD
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    rintro rfl
    simp [hp0.ne'] at hω
  rw [he]
  exact ⟨ω, Complex.norm_eq_one_of_pow_eq_one hω hp0.ne', by
    simpa [div_eq_mul_inv] using (discriminant_qparam_relation b ha hd h_orthogonal_nilpotent hl).mul hΔ.analytic_family_inv⟩

theorem bounded_norm_existence (k : Fin 2) (c : cocycle_type p) (N₀ : ℕ) (ψ : subgroup_type p) :
    ∃ L, ‖L‖ ≤ p ^ (12 * (10 ^ 6 * N₀)) ∧ HasGoodLimit p (scaled_product_term k c ψ N₀) L := by
  choose ω h1 h2 using fun l => unit_norm_existence_for_normalized_form (p := p) 0 (level_matrix l)
  have hp := (Fact.out : p.Prime).pos
  refine ⟨_, ?_, (HasGoodLimit.const (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne'))).mul (HasGoodLimit.finset_prod_x fun l _ => (h2 l).pow _)⟩
  simp only [norm_mul, norm_prod, norm_pow, h1, one_pow, Finset.prod_const_one, mul_one, Complex.norm_natCast]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 hp) (by unfold ext; split_ifs <;> omega)

private theorem kernel_uniform_bound (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) :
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

private def exponent_weight_nat (c : cocycle_type p) (ψ : subgroup_type p) (x : ℕ × ℕ × ZMod p) : ℕ :=
  (24 * cocycle_eval c ψ x.1 x.2.2 x.2.1).toNat

open Classical in
private theorem as_sum_2 (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) :
    quadratic_exponent_sum c ψ m₀ = (∑ x ∈ index_finset_valuation_height_bounds_5 p m₀ with valuation_height_bounds_3.equivariance_condition_scaled_gamma_and_measure_construction x, exponent_weight_nat c ψ x : ℕ) := by
  have hp := (Fact.out : p.Prime).pos
  have key : ∀ k : ℕ, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0 =
      cocycle_eval c ψ (p * k : ℕ) 0 (p * k : ℕ) := by
    intro k
    rw [cocycle_eval, sq]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5]
  have hE : ∀ x ∈ (index_finset_valuation_height_bounds_5 p m₀).filter valuation_height_bounds_3.equivariance_condition_scaled_gamma_and_measure_construction,
      ((exponent_weight_nat c ψ x : ℕ) : ℤ) = 24 * cocycle_eval c ψ x.1 x.2.2 x.2.1 := fun x hx => by
    simp only [index_finset_valuation_height_bounds_5, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    have := (coefficient_ad_nonneg_and_bounded H hψ hx.1.1.1 hx.1.2.1.1 x.2.2).1
    exact Int.toNat_of_nonneg (by omega)
  rw [Nat.cast_sum, Finset.sum_congr rfl hE, quadratic_exponent_sum, ← Finset.mul_sum]
  simp only [key]
  congr 1
  refine Finset.sum_bij_ne_zero (fun k _ _ => (p * k, p * k, 0)) (fun k hk h0 => ?_)
    (fun k _ _ k' _ _ h => Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
    (fun ⟨a, d, x⟩ hx h0 => ?_) fun _ _ _ => rfl
  · have h1 : 1 ≤ p * k := Nat.mul_pos hp (Finset.mem_Icc.mp hk).1
    have := ((coefficient_ad_nonneg_and_bounded H hψ h1 h1 0).2 h0).1
    simp [index_finset_valuation_height_bounds_5, valuation_height_bounds_3.equivariance_condition_scaled_gamma_and_measure_construction, h1, this]
  · simp only [index_finset_valuation_height_bounds_5, valuation_height_bounds_3.equivariance_condition_scaled_gamma_and_measure_construction, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨h1, h2⟩, -⟩, rfl, ⟨k, rfl⟩, rfl⟩ := hx
    exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1, by nlinarith⟩, h0, rfl⟩

private theorem product_formula_main_identity (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) (τ₁ τ₂ : ℍ) :
    triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ ^ 24 / (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀ =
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
    (coefficient_ad_nonneg_and_bounded H hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 x).1
  simp only [exponent_weight_nat, q_series_factor, hk, zpow_natCast, ← pow_mul]
  congr 1
  omega

theorem structure_pseudo_modular_data.r_as_double_sum (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) (hψ : ψ.submodule_predicate_via_naturals t)
    (τ₁ τ₂ : ℍ) : R ψ τ₁ τ₂ = ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i τ₁) * b i' τ₂ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  rw [← inv_mul_cancel_left₀ hn (R ψ τ₁ τ₂), h.tensor ψ τ₁ τ₂ hψ, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem structure_pseudo_modular_data.basis_function_analytic_on_upper_half_plane (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) (i : Fin r) :
    AnalyticOnNhd ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (h.expansion i).1).analyticOnNhd isOpen_upperHalfPlaneSet

theorem structure_pseudo_modular_data.r_analytic_continuation (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) (hψ : ψ.submodule_predicate_via_naturals t)
    (τ₁ : ℍ) : AnalyticOnNhd ℂ (fun z => R ψ τ₁ (ofComplex z)) {z | 0 < z.im} := by
  simp only [h.r_as_double_sum hψ]
  exact fun z hz => Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (h.basis_function_analytic_on_upper_half_plane i z hz)

open Classical in
private theorem analytic_order_lower_bound_valuation_height_bounds_5_2 (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R)
    (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ((∑ x ∈ index_finset_valuation_height_bounds_5 p m₀ with nondegenerate_condition_valuation_height_bounds_5 τ₁ τ₂ x, exponent_weight_nat c ψ x : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y₁, B, hB⟩ := kernel_uniform_bound H hψ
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
  set G : ℍ → ℂ := fun τ => (p : ℂ) ^ (12 * card_le_pow_self 0 c ψ none) *
    (qParam p τ₁ ^ (-weighted_cocycle_sum 0 c ψ m₀) * qParam p τ ^ (-weighted_cocycle_sum 1 c ψ m₀)) ^ 24 *
    (scaled_product_term 0 c ψ N₀ τ₁ * scaled_product_term 1 c ψ N₀ τ) with hG
  have h_continuous_on_2 : ContinuousAt G τ₂ :=
    (continuous_const.mul ((continuous_const.mul ((continuous_qParam.comp continuous_coe).zpow₀ _
      fun _ => Or.inl (qParam_ne_zero _))).pow _)).continuousAt.mul (continuousAt_const.mul
        ((bounded_norm_existence 1 c N₀ ψ).choose_spec.2.mdiff_from τ₂ (by linarith [h₂.2.2])).continuousAt)
  have hP := IsBigO.finsetProd (s := index_finset_valuation_height_bounds_5 p m₀) fun x _ =>
    (big_o_bound_for_coefficient_function left_kernel_of_one_minus_eps x).pow (exponent_weight_nat c ψ x)
  simp only [ite_pow, one_pow, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum] at hP
  have hR : (fun τ => R ψ τ₁ τ) =O[𝓝[≠] τ₂] fun τ : ℍ =>
      ((τ : ℂ) - τ₂) ^ ∑ x ∈ index_finset_valuation_height_bounds_5 p m₀ with nondegenerate_condition_valuation_height_bounds_5 τ₁ τ₂ x, exponent_weight_nat c ψ x := by
    refine (((h_continuous_on_2.tendsto.isBigO_one ℂ).mul exp_nilpotent_intertiner).mul hP).mono nhdsWithin_le_nhds
      |>.congr' ?_ (by simp)
    filter_upwards [kernel_nonzero, nhdsWithin_le_nhds (hasFDeriv_im_of_hasDerivAt h₂.2.2)] with τ h1 h2
    rw [hC τ₁ τ (by nlinarith [h₁.2.1, h₁.2.2]) h1, ← product_formula_main_identity H hψ, main_formula, main_expression_two_var]
    simp only [hG]
    ring
  refine analytic_order_at_le_of_isBigO (h.r_analytic_continuation hψ τ₁ _ τ₂.im_pos) ?_
  rw [← isOpenEmbedding_coe.map_nhdsWithin_preimage_eq, isBigO_map]
  simpa [Function.comp_def, Set.preimage_compl, ← Set.image_singleton,
    Set.preimage_image_eq _ coe_injective] using hR

open Classical in
private theorem matrix_sum_le_coefficient_sum (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {τ₁ τ₂ : ℍ}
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
    obtain ⟨h1, h2⟩ := (coefficient_ad_nonneg_and_bounded H hψ ha hd y).2 fun h => by simp [h] at h0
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

theorem structure_pseudo_modular_data.analytic_order_via_matrices (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R)
    (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ∀ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, perm_preserves_agreement_sets X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) →
        ((∑ X ∈ s, (24 * modified_coefficient c ψ X).toNat : ℕ) : ℕ∞) ≤
          analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y, hY⟩ := analytic_order_lower_bound_valuation_height_bounds_5_2 h H hψ
  exact ⟨Y, fun τ₁ τ₂ h₁ h₂ s hs =>
    (Nat.cast_le.mpr (matrix_sum_le_coefficient_sum H hψ hs)).trans (hY τ₁ τ₂ h₁ h₂)⟩

private theorem analytic_order_transfer (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) (hψ : ψ.submodule_predicate_via_naturals t) {M : ℕ}
    {u v Y : ℝ} (hu : 0 < u) (hY : ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → (τ₂ : ℂ) = u * τ₁ + v →
      (M : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂)
    {τ₁ τ₂ : ℍ} (hτ : (τ₂ : ℂ) = u * τ₁ + v) :
    (M : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  simp only [fun τ₁ (τ₂ : ℍ) => natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := M)
    (h.r_analytic_continuation hψ τ₁ _ τ₂.im_pos)] at hY ⊢
  intro k hk
  set Φ : ℂ → ℂ := fun w => ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i (ofComplex w)) *
    iteratedDeriv k (fun z => b i' (ofComplex z)) (u * w + v) with hΦ
  have hD : ∀ τ₁ τ₂ : ℍ, (τ₂ : ℂ) = u * τ₁ + v →
      iteratedDeriv k (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ = Φ τ₁ := fun τ₁ τ₂ hτ => by
    simp only [h.r_as_double_sum hψ, hΦ, ← hτ, ofComplex_apply]
    rw [iteratedDeriv_fun_sum fun i _ =>
      (analyticAt_const.fun_mul (h.basis_function_analytic_on_upper_half_plane i _ τ₂.im_pos)).contDiffAt]
    simp only [iteratedDeriv_const_mul_field]
  have hasFDeriv_im_of_hasDerivAt : ∀ w : ℂ, 0 < w.im → 0 < ((u : ℂ) * w + v).im := fun w hw => by
    simpa using mul_pos hu hw
  have hA : AnalyticOnNhd ℂ Φ {z | 0 < z.im} := fun w hw => by
    have hL : AnalyticAt ℂ (fun w : ℂ => (u : ℂ) * w + v) w := by fun_prop
    simp only [hΦ, iteratedDeriv_eq_iterate]
    exact Finset.analyticAt_fun_sum _ fun i' _ => (Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (h.basis_function_analytic_on_upper_half_plane i w hw)).mul
        (((h.basis_function_analytic_on_upper_half_plane i').iterated_deriv k _ (hasFDeriv_im_of_hasDerivAt w hw)).comp_of_eq hL rfl)
  have log_height_nonneg_2 : max Y 0 < (((max Y 0 + 1 : ℝ) : ℂ) * Complex.I).im := by simp
  have homogeneous_form_eval_diophantine_approximation_main_2 : Φ =ᶠ[𝓝 (((max Y 0 + 1 : ℝ) : ℂ) * Complex.I)] 0 := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds log_height_nonneg_2)] with w hw
    have hw0 : 0 < w.im := (le_max_right _ _).trans_lt hw
    exact (hD ⟨w, hw0⟩ ⟨_, hasFDeriv_im_of_hasDerivAt w hw0⟩ rfl).symm.trans
      (hY ⟨w, hw0⟩ ⟨_, hasFDeriv_im_of_hasDerivAt w hw0⟩ ((le_max_left _ _).trans_lt hw) rfl k hk)
  exact (hD τ₁ τ₂ hτ).trans (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected ((le_max_right _ _).trans_lt log_height_nonneg_2) homogeneous_form_eval_diophantine_approximation_main_2 τ₁.im_pos)

private theorem analytic_order_via_proportional_matrices (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R)
    (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h₀ : X₀ 1 0 = 0) {D : ℤ} (hD : D ≠ 0)
    (hs : ∀ X ∈ s, 0 < X.det ∧ 0 < X 0 0 ∧ ∃ k : ℤ, D • X = k • X₀) {τ₁ τ₂ : ℍ}
    (hτ : perm_preserves_agreement_sets X₀ τ₁ τ₂) : ((∑ X ∈ s, (24 * modified_coefficient c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨det_bound_divisibility, hτ⟩ := hτ
  rw [Matrix.det_fin_two, h₀, mul_zero, sub_zero] at det_bound_divisibility
  have hd : (X₀ 1 1 : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul det_bound_divisibility.ne'
  have hu : (0 : ℝ) < X₀ 0 0 / X₀ 1 1 := div_pos_iff.mpr (by exact_mod_cast mul_pos_iff.mp det_bound_divisibility)
  obtain ⟨Y, hY⟩ := h.analytic_order_via_matrices H hψ
  refine analytic_order_transfer h hψ (v := X₀ 0 1 / X₀ 1 1) (Y := max Y (Y / (X₀ 0 0 / X₀ 1 1))) hu
    (fun σ₁ σ₂ h₁ hσ => hY σ₁ σ₂ ((le_max_left _ _).trans_lt h₁) ?_ s fun X hX => ?_) ?_
  · have := (div_lt_iff₀' hu).mp ((le_max_right _ _).trans_lt h₁)
    rw [← coe_im σ₂, hσ]
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul, coe_im]
  · obtain ⟨h1, h2, k, hk⟩ := hs X hX
    have e := fun i j => congrFun (congrFun hk i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at e
    have eval_sum_result : X 1 0 = 0 := by simpa [h₀, hD] using e 1 0
    refine ⟨⟨h1, mul_left_cancel₀ (Int.cast_ne_zero (α := ℂ).mpr hD) ?_⟩, eval_sum_result, h2⟩
    have e' := fun i j => congrArg (Int.cast : ℤ → ℂ) (e i j)
    push_cast at e' hσ
    field_simp at hσ
    rw [eval_sum_result, Int.cast_zero]
    linear_combination σ₁ * e' 0 0 + e' 0 1 - σ₂ * e' 1 1 - k * hσ
  · rw [h₀] at hτ
    push_cast at hτ ⊢
    field_simp
    linear_combination -hτ

private theorem SL2Z_invariance (hF : fourier_analytic_identities) (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (g : SL(2, ℤ)) {X Z : Matrix (Fin 2) (Fin 2) ℤ} (morphism_evaluation_at_points : Z = g.1 * X ∨ Z = -(g.1 * X)) :
    modified_coefficient c (g.1.map ((↑) : ℤ → ZMod p) * ψ) Z = modified_coefficient c ψ X := by
  classical
  have hneg : ∀ X, modified_coefficient c ψ (-X) = modified_coefficient c ψ X := fun X => by
    unfold modified_coefficient
    refine if_congr ⟨?_, ?_⟩ rfl ?_
    · rintro ⟨k, u, h⟩
      exact ⟨-k, u, by rw [mul_neg, _root_.neg_smul, ← h, neg_neg]⟩
    · rintro ⟨k, u, h⟩
      exact ⟨-k, u, by rw [mul_neg, _root_.neg_smul, ← h]⟩
    · rw [Matrix.map_neg _ Int.cast_neg, H.c_neg_X_eq_c_X hF hψ, Matrix.det_neg]
      simp
  have hmul : ∀ X, modified_coefficient c (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g.1 * X) =
      modified_coefficient c ψ X := fun X => by
    unfold modified_coefficient
    refine if_congr ⟨?_, ?_⟩ rfl ?_
    · rintro ⟨k, u, h⟩
      refine ⟨k, g⁻¹ * u, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_smul, ← h, ← Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mul]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, g * u, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_smul]⟩
    · have := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
        (-X.det) (X.map (↑))
      rw [Matrix.det_mul, g.2, one_mul, ← this,
        show (g.1 * X).map ((↑) : ℤ → ZMod p) = _ from Matrix.map_mul (f := Int.castRingHom _)]
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, subgroup_type.submodule_mul_one]
      rfl
  rcases morphism_evaluation_at_points with rfl | rfl
  · exact hmul X
  · rw [← Matrix.mul_neg, hmul, hneg]

private theorem sum_bounded_by_analytic_order (hF : fourier_analytic_identities) (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R)
    (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hs : ∀ X ∈ s, 0 < X.det ∧ -X ∉ s ∧ ∃ k : ℤ, X₀.det • X = k • X₀) {τ₁ τ₂ : ℍ}
    (hτ : perm_preserves_agreement_sets X₀ τ₁ τ₂) : ((∑ X ∈ s, (24 * modified_coefficient c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), (g.1 * X₀) 1 0 = 0 := by
    obtain ⟨a, d, ha, hd, hu⟩ := extract_gcd (X₀ 0 0) (X₀ 1 0)
    obtain ⟨u, v, huv⟩ := (gcd_isUnit_iff a d).mp hu
    refine ⟨⟨!![u, v; -d, a], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩, ?_⟩
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination a * hd - d * ha
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ τ : ℍ, ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1) := fun τ => by
    rw [coe_specialLinearGroup_apply]
    simp
  have hden : (g 1 0 : ℂ) * τ₂ + g 1 1 ≠ 0 := fun h0 => (g • τ₂).ne_zero (by rw [aeval_homogeneous_scaling_span_integrality_transcendence, h0, div_zero])
  have det_bound_divisibility : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, (g.1 * X).det = X.det := fun X => by
    rw [Matrix.det_mul, g.2, one_mul]
  have hψ' := hψ.left (sl2_int_reduction_det_nonzero g)
  set ν : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun X =>
    if 0 < (g.1 * X) 0 0 then g.1 * X else -(g.1 * X) with hν
  have h_nu_cases : ∀ X, ν X = g.1 * X ∨ ν X = -(g.1 * X) := fun X => ite_eq_or_eq _ _ _
  have hinj : Set.InjOn ν s := fun X hX X' hX' h_idempotent_eq => by
    have hc : ∀ {X X'}, g.1 * X = g.1 * X' → X = X' := fun {X X'} h => by
      simpa [← Matrix.mul_assoc, Matrix.adjugate_mul] using congrArg ((g⁻¹).1 * ·) h
    rcases h_nu_cases X with h1 | h1 <;> rcases h_nu_cases X' with h2 | h2 <;> rw [h1, h2] at h_idempotent_eq
    · exact hc h_idempotent_eq
    · exact absurd (hc (h_idempotent_eq.trans (Matrix.mul_neg _ _).symm) ▸ hX) (hs X' hX').2.1
    · exact absurd (hc (h_idempotent_eq.symm.trans (Matrix.mul_neg _ _).symm) ▸ hX') (hs X hX).2.1
    · exact hc (neg_injective h_idempotent_eq)
  have key := analytic_order_via_proportional_matrices h H hψ' (s := s.image ν) hg hτ.1.ne' (τ₁ := τ₁) (τ₂ := g • τ₂)
    (fun Z morphism_evaluation_at_points => ?_) ⟨det_bound_divisibility X₀ ▸ hτ.1, ?_⟩
  · rw [Finset.sum_image hinj] at key
    simp only [fun X => SL2Z_invariance hF H hψ g (h_nu_cases X)] at key
    set μ : ℂ → ℂ := fun z => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)
    have hμ : AnalyticAt ℂ μ τ₂ := AnalyticAt.div (by fun_prop) (by fun_prop) hden
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z : ℂ => R ψ τ₁ (ofComplex z)) =ᶠ[𝓝 (τ₂ : ℂ)]
        (fun z : ℂ => R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (ofComplex z)) ∘ μ := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos] with z hz
      rw [Function.comp_apply, ofComplex_apply_of_im_pos hz, show μ z = _ from (aeval_homogeneous_scaling_span_integrality_transcendence ⟨z, hz⟩).symm,
        ofComplex_apply, (h.r_equivariance_under_sl2z ψ 1 g τ₁ _ hψ).1]
    have hA := h.r_analytic_continuation hψ' τ₁ _ (g • τ₂).im_pos
    rw [aeval_homogeneous_scaling_span_integrality_transcendence] at key hA
    rw [analyticOrderAt_congr homogeneous_form_eval_diophantine_approximation_main_2, AnalyticAt.analyticOrderAt_comp (g := μ) hA hμ]
    exact key.trans (le_mul_of_one_le_right' (Order.one_le_iff_ne_zero.mpr
      ((hμ.sub analyticAt_const).analyticOrderAt_ne_zero.mpr (sub_self _))))
  · obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp morphism_evaluation_at_points
    obtain ⟨h1, -, k, hk⟩ := hs X hX
    have hk' : X₀.det • (g.1 * X) = k • (g.1 * X₀) := by
      rw [← Matrix.mul_smul, hk, Matrix.mul_smul]
    have eval_sum_result : (g.1 * X) 1 0 = 0 := by
      simpa [hg, hτ.1.ne'] using congrFun (congrFun hk' 1) 0
    have h_val_bound_8 : (g.1 * X) 0 0 ≠ 0 := fun h0 => by
      rw [← det_bound_divisibility, Matrix.det_fin_two, h0, eval_sum_result] at h1
      simp at h1
    simp only [hν]
    split_ifs with h0
    · exact ⟨det_bound_divisibility X ▸ h1, h0, k, hk'⟩
    · refine ⟨by rw [Matrix.det_neg, det_bound_divisibility]; simpa, ?_, -k, by rw [smul_neg, _root_.neg_smul, hk']⟩
      rw [Matrix.neg_apply]
      omega
  · rw [aeval_homogeneous_scaling_span_integrality_transcendence]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℂ) * hτ.2

theorem structure_pseudo_modular_data.sum_bounded_by_analytic_order_variant (hF : fourier_analytic_identities)
    (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (τ₁ τ₂ : ℍ) (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, perm_preserves_agreement_sets X τ₁ τ₂ ∧ -X ∉ s) :
    (((24 * ∑ X ∈ s, modified_coefficient c ψ X).toNat : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) (τ₂ : ℂ) := by
  classical
  have hle : (24 * ∑ X ∈ s, modified_coefficient c ψ X).toNat ≤
      ∑ X ∈ s, (24 * modified_coefficient c ψ X).toNat := by
    rw [Int.toNat_le, Finset.mul_sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun X _ => Int.self_le_toNat _
  refine (Nat.cast_le.mpr hle).trans ?_
  set g : Matrix (Fin 2) (Fin 2) ℤ → ℂ → ℂ := fun X w => (X 0 0 * w + X 0 1) / (X 1 0 * w + X 1 1)
  have hden : ∀ X ∈ s, (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := fun X hX h0 => by
    have eval_sum_result : X 1 0 = 0 := by simpa [τ₁.im_ne_zero] using congrArg Complex.im h0
    have hd_one_one : X 1 1 = 0 := by simpa [eval_sum_result] using h0
    simpa [Matrix.det_fin_two, eval_sum_result, hd_one_one] using (hs X hX).1.1
  have hg : ∀ X ∈ s, Tendsto (g X) (𝓝[≠] τ₁) (𝓝 τ₂) := fun X hX => by
    rw [show (τ₂ : ℂ) = g X τ₁ from eq_div_of_mul_eq (hden X hX) (by rw [(hs X hX).1.2, mul_comm])]
    exact (ContinuousAt.div (f := fun w : ℂ => X 0 0 * w + X 0 1)
      (g := fun w : ℂ => X 1 0 * w + X 1 1) (by fun_prop) (by fun_prop)
      (hden X hX)).tendsto.mono_left nhdsWithin_le_nhds
  have hU : ∀ τ : ℍ, ∀ᶠ w in 𝓝 (τ : ℂ), 0 < w.im := fun τ =>
    isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hc : ∀ z : ℂ, 0 < z.im → ContinuousAt
      (fun x : ℂ × ℂ => R ψ (ofComplex x.1) (ofComplex x.2)) ((τ₁ : ℂ), z) := fun z hz => by
    simp only [h.r_as_double_sum hψ]
    exact tendsto_finsetSum _ fun i' _ => (tendsto_finsetSum _ fun i _ =>
      ((h.basis_function_analytic_on_upper_half_plane i _ τ₁.im_pos).continuousAt.tendsto.comp
        (continuous_fst.tendsto ((τ₁ : ℂ), z))).const_mul _).mul
      ((h.basis_function_analytic_on_upper_half_plane i' _ hz).continuousAt.tendsto.comp
        (continuous_snd.tendsto ((τ₁ : ℂ), z)))
  refine analytic_order_limit_lower_bound (l := 𝓝[≠] (τ₁ : ℂ)) s g _ isOpen_upperHalfPlaneSet τ₂.im_pos
    (f := fun w z => R ψ (ofComplex w) (ofComplex z))
    (fun w => (h.r_analytic_continuation hψ _).differentiableOn)
    (h.r_analytic_continuation hψ _ _ τ₂.im_pos) (fun z hz => ?_) (K := ‖R ψ τ₁ τ₂‖ + 1) ?_ hg ?_
  · simpa [Function.comp_def] using ((hc z hz).tendsto.comp
      ((Continuous.prodMk_left z).tendsto _)).mono_left nhdsWithin_le_nhds
  · refine (prod_mono_left _ nhdsWithin_le_nhds) ?_
    rw [← nhds_prod_eq]
    exact (hc _ τ₂.im_pos).norm.eventually (ge_mem_nhds (by simp))
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU τ₁),
      (eventually_all_finset s).mpr fun X hX => (hg X hX).eventually (hU τ₂),
      (eventually_all_finset s).mpr fun X hX => nhdsWithin_le_nhds (ContinuousAt.eventually_ne
        (g := fun w : ℂ => (X 1 0 : ℂ) * w + X 1 1) (by fun_prop) (hden X hX))]
      with w kernel_nonzero hw hz hd X₀ h_x_nonneg
    have h_apply_2 : ∀ X ∈ s, g X w = g X₀ w → perm_preserves_agreement_sets X ⟨w, hw⟩ ⟨_, hz X₀ h_x_nonneg⟩ := fun X hX h_span_bound =>
      ⟨(hs X hX).1.1, by rw [coe_mk, coe_mk, ← h_span_bound, mul_div_cancel₀ _ (hd X hX)]⟩
    rw [ofComplex_apply_of_im_pos hw]
    refine sum_bounded_by_analytic_order hF h H hψ (fun X hX => ?_) (h_apply_2 X₀ h_x_nonneg rfl)
    obtain ⟨hX, h_span_bound⟩ := Finset.mem_filter.mp hX
    exact ⟨(hs X hX).1.1, fun h => (hs X hX).2 (Finset.mem_of_mem_filter _ h),
      matrix_relation_from_modular_pair (hs X hX).1 (hs X₀ h_x_nonneg).1 (h_apply_2 X hX h_span_bound) (h_apply_2 X₀ h_x_nonneg rfl) kernel_nonzero⟩

end modular_forms_core.E
