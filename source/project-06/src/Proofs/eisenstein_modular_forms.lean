module
public import Proofs.sl2z_modular_form_bounds
public import Proofs.bilinear_form_orthogonal
import all Proofs.cocycle_product_bounds
import all Proofs.modular_form_good_limit
import all Proofs.modular_form_discriminant_2
import all Proofs.sl2_matrix_action_invariance

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p} {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → teichmuller_ring p}
  {m : subgroup_type p → Fin r → Fin r → teichmuller_ring p} {R : subgroup_type p → ℍ → ℍ → ℂ}

variable {ι : Type} [Fintype ι] {V : ι → subgroup_type p}

def is_good_family_eisenstein_series_modular_forms (V : ι → subgroup_type p) (t : ℕ × ℕ) : Prop :=
  (∀ z, (V z).submodule_predicate_via_naturals t) ∧ ∀ g h : SL(2, ZMod p), ∃ e : ι ≃ ι, ∀ z, V (e z) = g.1 * V z * h.1
def count_coeff_sum (V : ι → subgroup_type p) (c : cocycle_type p) (a : ℕ) (b : ZMod p) (d : ℕ) : ℕ := ∑ ψ, 24 * (cocycle_eval c (V ψ) a b d).toNat
noncomputable def trace_sum_x (c : cocycle_type p) (V : ι → subgroup_type p) (Y : int_matrix_2x2) : ℤ := ∑ ψ, modified_coefficient c (V ψ) Y.adjugate
noncomputable def modular_form_scaled (c : cocycle_type p) (N₀ : ℕ) (ψ : subgroup_type p) (τ : ℍ) : ℂ := (p : ℂ) ^ (12 * card_le_pow_self 0 c ψ none) * scaled_product_term 1 c ψ N₀ τ
def is_sl2_invariant (t : ℕ × ℕ) (c : cocycle_type p) (N₀ : ℕ) : Prop := ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ (g : SL(2, ℤ)) τ,
  modular_form_scaled c N₀ (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g • τ) = modular_form_scaled c N₀ ψ τ

theorem product_equality (O : is_good_family_eisenstein_series_modular_forms V t) {L₁ : ι → ℂ} (hu₁ : ∀ ψ, HasGoodLimit p (modular_form_scaled c N₀ (V ψ)) (L₁ ψ)) (hU : is_sl2_invariant t c N₀) {σ : ℍ}
    (hσ : 1 / 3 < σ.im) : ∏ ψ, modular_form_scaled c N₀ (V ψ) σ = ∏ ψ, L₁ ψ := by
  refine (HasGoodLimit.finset_prod_x fun ψ _ => hu₁ ψ).modular_form_divides_const (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ
  obtain ⟨e, he⟩ := O.2 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1
  refine (Fintype.prod_equiv e _ _ fun ψ => ?_).symm
  rw [he, Matrix.SpecialLinearGroup.coe_one, subgroup_type.submodule_mul_one]
  exact (hU _ (O.1 ψ) g τ).symm

theorem bounds_eisenstein_series_modular_forms (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {X : int_matrix_2x2} (hX : 0 < X.det) :
    0 ≤ modified_coefficient c ψ X ∧ modified_coefficient c ψ X ≤ 2 * N₀ * wt t.1 t.2 ψ (subgroup_map p X) X.det := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have := H.coefficient_neg_k_bounds hψ (k := k) (by omega) (subgroup_map p X)
  rw [modified_coefficient, hk]
  split_ifs
  exacts [⟨le_rfl, (Int.cast_le.2 this.1).trans this.2⟩, this]

private theorem count_coeff_sum_int_eq (H : good_coefficient_system t N₀ m₀ c F) (O : is_good_family_eisenstein_series_modular_forms V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : (count_coeff_sum V c a b d : ℤ) = 24 *
      ∑ ψ, cocycle_eval c (V ψ) a b d := by
  rw [count_coeff_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [Nat.cast_mul, Int.toNat_of_nonneg (coefficient_ad_nonneg_and_bounded H (O.1 ψ) ha hd b).1,
    Nat.cast_ofNat]

private theorem count_coeff_divisibility (H : good_coefficient_system t N₀ m₀ c F) (O : is_good_family_eisenstein_series_modular_forms V t) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ZMod p) : 2 * p ∣ count_coeff_sum V c a b d ∧ (m₀ < a * d → count_coeff_sum V c a b d = 0) ∧
      (¬ p ∣ a → count_coeff_sum V c a b d = count_coeff_sum V c a 0 d) := by
  refine ⟨Int.natCast_dvd_natCast.1 ?_, fun h => Finset.sum_eq_zero fun ψ hψ => ?_, fun h => ?_⟩
  · rw [count_coeff_sum_int_eq H O ha hd]
    exact (Finset.dvd_sum fun ψ hψ =>
      (H.2.2 _ (O.1 ψ)).2.2.1 _ _).mul_left _
  · rw [cocycle_eval, (H.2.2 _ (O.1 ψ)).2.2.2.1 _ _
      (neg_lt_neg (by exact_mod_cast h))]
    rfl
  · have ha' : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let u : SL(2, ZMod p) := ⟨!![1, (a : ZMod p)⁻¹ * b; 0, 1], by simp⟩
    obtain ⟨e, he⟩ := O.2 1 u
    have hu : matrix_entry_valuation_height_bounds_5 (p := p) a 0 d * u.1 = matrix_entry_valuation_height_bounds_5 a b d := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, matrix_entry_valuation_height_bounds_5, Matrix.mul_apply, Fin.sum_univ_two, ha']
    refine (Fintype.sum_equiv e _ _ fun ψ => ?_).symm
    rw [cocycle_eval, cocycle_eval, he,
      ← (H.2.2 _ (O.1 ψ)).2.2.2.2.2.2.2.1 1 u _ (matrix_entry_valuation_height_bounds_5 a 0 d), ← hu]
    simp

private theorem trace_matrix_identity (H : good_coefficient_system t N₀ m₀ c F) (O : is_good_family_eisenstein_series_modular_forms V t) {a b d : ℕ} (ha : 0 < a)
    (hb : b < d) : (24 * trace_sum_x c V !![(a : ℤ), b; 0, d]).toNat =
      if b = 0 ∧ a = d ∧ p ∣ d then 0 else count_coeff_sum V c d (-(b : ZMod p)) a := by
  have hd : 0 < d := Nat.zero_lt_of_lt hb
  have hiff : (∃ (k : ℤ) (g : SL(2, ℤ)), (!![(a : ℤ), b; 0, d]).adjugate = (p * k) • g.1) ↔
      b = 0 ∧ a = d ∧ p ∣ d := by
    constructor
    · rintro ⟨k, g, hg⟩
      have e := fun i j => congrFun (congrFun hg i) j
      have h_val_bound_8 : (d : ℤ) = p * k * g 0 0 := by simpa using e 0 0
      have height_zero_one_bound : -(b : ℤ) = p * k * g 0 1 := by simpa using e 0 1
      have hd_one_one : (a : ℤ) = p * k * g 1 1 := by simpa using e 1 1
      have hk : (p : ℤ) * k ≠ 0 := fun h => by rw [h] at h_val_bound_8; omega
      have eval_sum_result : g 1 0 = 0 := (mul_eq_zero.1 (show (p * k : ℤ) * g 1 0 = 0 by
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          (e 1 0).symm.trans (by simp))).resolve_left hk
      have det_bound_divisibility : g 0 0 * g 1 1 = 1 := by
        have := g.det_coe
        rwa [Matrix.det_fin_two, eval_sum_result, mul_zero, sub_zero] at this
      have hdb : (d : ℤ) ∣ b := ⟨-(g 1 1 * g 0 1), by
        rw [h_val_bound_8]; linear_combination -height_zero_one_bound + (p * k * g 0 1) * det_bound_divisibility⟩
      refine ⟨Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 hdb) hb, ?_,
        Int.natCast_dvd_natCast.1 ⟨k * g 0 0, by rw [h_val_bound_8]; ring⟩⟩
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' det_bound_divisibility with h | h <;> simp only [h] at h_val_bound_8 hd_one_one <;>
        omega
    · rintro ⟨rfl, rfl, k, rfl⟩
      refine ⟨k, 1, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  simp only [trace_sum_x, modified_coefficient, hiff]
  split_ifs
  · simp
  · rw [← Int.toNat_natCast (count_coeff_sum _ _ _ _ _), count_coeff_sum_int_eq H O hd ha]
    congr 4
    funext ψ
    rw [cocycle_eval]
    congr 1
    · simp [Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5]

theorem det_t_sum_equals_divisible_sum (H : good_coefficient_system t N₀ m₀ c F) (O : is_good_family_eisenstein_series_modular_forms V t) :
    ∑ ψ, quadratic_exponent_sum c (V ψ) m₀ =
      (∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then count_coeff_sum V c a 0 a else 0 : ℕ) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∑ k ∈ Finset.Icc 1 m₀, count_coeff_sum V c (p * k) 0 (p * k) =
      ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then count_coeff_sum V c a 0 a else 0 := by
    refine Finset.sum_bij_ne_zero (fun k _ _ => p * k) (fun k hk h => ?_)
      (fun _ _ _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h) (fun a ha h => ?_) fun _ _ _ => by simp
    · have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
      exact Finset.mem_Icc.2 ⟨hk', (Nat.le_mul_self _).trans
        (not_lt.1 fun h' => h ((count_coeff_divisibility H O hk' hk' 0).2.1 h'))⟩
    · obtain ⟨⟨k, rfl⟩, h⟩ := ite_ne_right_iff.1 h
      rw [Finset.mem_Icc] at ha
      exact ⟨k, Finset.mem_Icc.2 ⟨Nat.pos_of_mul_pos_left ha.1,
        (Nat.le_mul_of_pos_left k hp0).trans ha.2⟩, h, rfl⟩
  rw [← h1, Nat.cast_sum]
  simp only [quadratic_exponent_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 0 < p * k := Nat.mul_pos hp0 (Finset.mem_Icc.1 hk).1
  have h0 : matrix_entry_valuation_height_bounds_5 (p := p) (p * k : ℕ) 0 (p * k : ℕ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5]
  simp only [count_coeff_sum_int_eq H O hk' hk', Finset.mul_sum, cocycle_eval, h0, sq]

theorem main_product_identity (H : good_coefficient_system t N₀ m₀ c F) (O : is_good_family_eisenstein_series_modular_forms V t) (T σ : ℂ) :
    ∏ ψ,
      (∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * T ^ a) ^ cocycle_eval c (V ψ) a b d) ^ 24 =
      (∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ factorization_triples k,
        (T ^ p - qParam 1 ((x.1 * σ + x.2.1) / x.2.2)) ^
          (24 * trace_sum_x c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat) *
        (T ^ p - qParam 1 σ) ^
          ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then count_coeff_sum V c a 0 a else 0 := by
  rw [prod_icc_triple_reindex, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  · simp only [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha0 : 0 < a := (Finset.mem_Icc.1 ha).1
    have h1 : (T ^ p - qParam 1 σ) ^ (if p ∣ a then count_coeff_sum V c a 0 a else 0) =
        ∏ d ∈ Finset.Icc 1 m₀, ∏ b ∈ Finset.range a, if b = 0 ∧ d = a ∧ p ∣ a then
          (T ^ p - qParam 1 σ) ^ count_coeff_sum V c a 0 a else 1 := by
      simp [ite_and, ha0, ha]
    rw [h1, ← Finset.prod_mul_distrib, Finset.prod_comm]
    refine Finset.prod_congr rfl fun d hd => ?_
    have moller_character_formula : 0 < d := (Finset.mem_Icc.1 hd).1
    rw [← Finset.prod_mul_distrib, Finset.prod_comm]
    refine (Finset.prod_congr rfl fun b _ => ?_).trans ((prod_zmod_factorization_identity ha0 d (count_coeff_sum V c a · d)
      (fun b => (count_coeff_divisibility H O ha0 moller_character_formula b).1)
      (fun h b => (count_coeff_divisibility H O ha0 moller_character_formula b).2.2 h) T σ).trans
      (Finset.prod_congr rfl fun b hb => ?_))
    · rw [count_coeff_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun ψ hψ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
        (coefficient_ad_nonneg_and_bounded H (O.1 ψ) ha0 moller_character_formula b).1
      rw [hn, zpow_natCast, Int.toNat_natCast, ← pow_mul, mul_comm n]
    · rw [trace_matrix_identity H O moller_character_formula (Finset.mem_range.1 hb)]
      split_ifs with h
      · obtain ⟨rfl, rfl, -⟩ := h
        simp [ha0.ne']
      · rw [mul_one]
  · intro a b d ha hb h
    rw [trace_matrix_identity H O ha hb, (count_coeff_divisibility H O (Nat.zero_lt_of_lt hb) ha _).2.1
      (by rwa [mul_comm]), ite_self, pow_zero]

private theorem coefficient_exponential_growth_bound (H : good_coefficient_system t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ (m : ℤ) (X : mat2_zmod_p p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.fourier_coefficient_subexponential_bound
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

theorem exp_of_satisfies (H : good_coefficient_system t N₀ m₀ c F) :
    ∃ Y : ℝ, ∀ σ : ℍ, Y < σ.im → ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t →
      HasGoodLimit p (fun τ => Complex.exp (log_series_term c ψ τ σ)) 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨C, K, hC, hK, hc⟩ := coefficient_exponential_growth_bound H
  have hw : ((1 / 3 : ℝ) * Complex.I : ℂ).im = 1 / 3 := by simp
  obtain ⟨r, hr, hr1⟩ := qParam_exp_bound (p := p) hK (w := (1 / 3 : ℝ) * Complex.I)
    (by rw [hw]; norm_num)
  obtain ⟨Y, log_height_nonneg_2, hY⟩ := qParam_norm_bound (p := p) (K * (1 / (4 * r)))
  refine ⟨Y, fun σ hσ ψ hψ => ?_⟩
  set ρ := exp (K * r) * ‖qParam p ((1 / 3 : ℝ) * Complex.I)‖ with hρ
  have hU : IsOpen {z : ℂ | 1 / 3 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hb : ∀ x, ∀ z ∈ {z : ℂ | 1 / 3 < z.im}, ‖double_qparam_char_term x z σ‖ ≤ 1 / 2 ∧ ‖double_log_expansion_term (fun _ => c ψ) 0 x z σ‖ ≤
      3 / 2 * C * (ρ ^ (x.1 + 1) * (1 * (1 / 2) ^ (x.2.2 + 1))) := fun x z hz => by
    refine two_var_coefficient_bound_via_rho hC hK (hc ψ hψ) hr.le (by positivity) (by field_simp; rfl) ?_
      (hY σ hσ) hr1.le (by norm_num) (mul_le_of_le_one_left (by norm_num) hr1.le) x
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [norm_qParam, norm_qParam, hw, Real.exp_le_exp, div_le_div_iff_of_pos_right hp]
    nlinarith [Real.pi_pos, show 1 / 3 < z.im from hz]
  have hs := double_index_summability (p := p) (by positivity) hr1 (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1) C
  have ideal_restriction_norm_bound : DifferentiableOn ℂ (fun z => ∑' x, double_log_expansion_term (fun _ => c ψ) 0 x z σ) {z | 1 / 3 < z.im} :=
    Complex.differentiableOn_tsum_of_summable_norm hs (fun x z hz =>
      (two_var_series_diff_first_var x (((hb x z hz).1).trans_lt
        (by norm_num))).differentiableWithinAt) hU fun x z hz => (hb x z hz).2
  have hlim : Tendsto (fun τ : ℍ => ∑' x, double_log_expansion_term (fun _ => c ψ) 0 x τ σ) atImInfty
      (𝓝 (∑' _ : ℕ × ZMod p × ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs (fun x => ?_)
      ((atImInfty_mem _).2 ⟨1, fun z hz x => (hb x z (show 1 / 3 < z.im by linarith)).2⟩)
    have h1 : Tendsto (fun τ : ℍ => 1 - double_qparam_char_term x τ σ) atImInfty (𝓝 1) := by
      simpa [double_qparam_char_term] using ((((qParam_tendsto_atImInfty hp).pow (x.1 + 1)).const_mul
        (ZMod.stdAddChar x.2.1)).mul_const (qParam p σ ^ (x.2.2 + 1))).const_sub 1
    simpa [double_log_expansion_term] using (h1.clog Complex.one_mem_slitPlane).const_mul _
  refine ⟨fun τ hτ => (ideal_restriction_norm_bound.cexp.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (mdifferentiable_coe τ), fun _ _ => Complex.exp_ne_zero _, one_ne_zero, 0, ?_⟩
  simpa [show ∀ τ, log_series_term c ψ τ σ = _ from fun τ => double_log_series_identity (c := fun _ => c ψ) (ψ := 0) τ σ] using hlim.cexp

theorem R_psi_mdifferentiable (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) (hψ : ψ.submodule_predicate_via_naturals t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem R_factorization_asymptotically (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (H : good_coefficient_system t N₀ m₀ c F) (O : is_good_family_eisenstein_series_modular_forms V t) {L₀ L₁ : ι → ℂ} (h_u0_le_u : ∀ ψ, HasGoodLimit p (scaled_product_term 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, HasGoodLimit p (modular_form_scaled c N₀ (V ψ)) (L₁ ψ)) (hU : is_sl2_invariant t c N₀)
    (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ, R (V ψ) τ σ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ factorization_triples k,
          (modular_j_invariant_ratio τ - modular_j_invariant_ratio (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * trace_sum_x c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨Y₁, pos_def_preserved⟩ := exp_of_satisfies H
  obtain ⟨Y₂, h_map_im_eq⟩ := qparam_difference_factorization (p := p) left_kernel_of_one_minus_eps
  choose! u hu using h_map_im_eq
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have h_convolution : 1 / 3 < σ.im := by linarith
  have h_sigma_6 : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * trace_sum_x c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then count_coeff_sum V c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ factorization_triples k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [factorization_triples, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(ofComplex_linear_fraction_im _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(ofComplex_linear_fraction_im _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (HasGoodLimit.finset_prod_x (s := Finset.univ) fun ψ hψ =>
    (((((qParam_pow_hasGoodLimit (-weighted_cocycle_sum 0 c (V ψ) m₀)).mul (HasGoodLimit.const (zpow_ne_zero
      (-weighted_cocycle_sum 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)))).mul (pos_def_preserved σ
      (by linarith [le_abs_self Y₁]) _ (O.1 ψ))).pow 24).mul
      (h_u0_le_u ψ)).mul (HasGoodLimit.const ((hu₁ ψ).ne_zero σ h_convolution))).mul
    ((HasGoodLimit.finset_prod_x (s := Finset.Icc 1 m₀) fun k hk => HasGoodLimit.finset_prod_x (s := factorization_triples k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ h_sigma_6).1.pow E))
  obtain ⟨g, g_def, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ HasGoodLimit p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ factorization_triples k,
    (modular_j_invariant_ratio τ - modular_j_invariant_ratio (ρ x)) ^ e x with hM
  have h_det_eq_3 : MDiff M := mdiff_finset_prod fun _ _ => mdiff_finset_prod fun _ _ =>
    (j_is_mdiff_valuation_height_bounds_5_2.sub mdifferentiable_const).pow _
  have h_has_fderiv : MDiff fun τ => ∏ ψ, R (V ψ) τ σ :=
    mdiff_finset_prod fun ψ hψ => (R_psi_mdifferentiable h (O.1 ψ) σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → modular_j_invariant_ratio τ ≠ modular_j_invariant_ratio σ → ∏ ψ, R (V ψ) τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ, triple_product_valuation_height_bounds_5 c (V ψ) m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ factorization_triples k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (modular_j_invariant_ratio τ - modular_j_invariant_ratio σ)) ^ E := by
      rw [← (hu σ h_sigma_6).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (main_product_identity H O _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ, (modular_j_invariant_ratio τ - modular_j_invariant_ratio σ) ^ quadratic_exponent_sum c (V ψ) m₀ = (modular_j_invariant_ratio τ - modular_j_invariant_ratio σ) ^ E := by
      rw [finset_prod_pow_eq_pow_sum _ _ hj', det_t_sum_equals_divisible_sum H O, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [g_def]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC _ (O.1 ψ) τ σ
      ((hB ⟨_, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, main_formula, main_expression_two_var,
      modular_form_scaled]
    ring
  have omega1_relation : ∀ᶠ τ in atImInfty, M τ * (modular_j_invariant_ratio τ - modular_j_invariant_ratio σ) ≠ 0 := by
    filter_upwards [eventually_separated (modular_j_invariant_ratio σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (factorization_triples k)).2 fun x _ =>
        eventually_separated (modular_j_invariant_ratio (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have g_in_closure := fun τ => hg.modular_form_divides_const (τ := τ)
    (N := fun τ => (∏ ψ, R (V ψ) τ σ) * (modular_j_invariant_ratio τ - modular_j_invariant_ratio σ)) (M := fun τ => M τ * (modular_j_invariant_ratio τ - modular_j_invariant_ratio σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, j_invariant_sl2z_invariance_valuation_height_bounds_5_2])
    (h_det_eq_3.mul (j_is_mdiff_valuation_height_bounds_5_2.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using omega1_relation.exists) fun τ hτ => ?_
  · refine mdiff_eventually_eq_implies_eq h_has_fderiv (mdifferentiable_const.mul h_det_eq_3) ?_
    filter_upwards [eventually_separated (modular_j_invariant_ratio σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, g_in_closure τ h₂, ← product_equality O hu₁ hU h_convolution, ← Finset.prod_mul_distrib (f := L₀)]
    congr 1
    have h1 := main_product_identity H O 0 σ
    have h2 : ∀ ψ : ι, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ cocycle_eval c (V ψ) a b d =
          qParam p σ ^ weighted_cocycle_sum 1 c (V ψ) m₀ := fun ψ => by
      simp only [weighted_cocycle_sum, ← finset_prod_pow_eq_pow_sum _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (weighted_cocycle_sum 1 c (V ψ) m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · obtain ⟨e, he⟩ := O.2 1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
    rw [j_invariant_sl2z_invariance_valuation_height_bounds_5_2, Fintype.prod_equiv e _ _ fun ψ => ?_]
    rw [he, Matrix.SpecialLinearGroup.coe_one, subgroup_type.one_mul_submodule]
    exact (h.r_equivariance_under_sl2z _ γ 1 τ σ (O.1 ψ)).2
  · by_cases hj : modular_j_invariant_ratio τ = modular_j_invariant_ratio σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem structure_pseudo_modular_data.prod_eq (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (H : good_coefficient_system t N₀ m₀ c F) (O : is_good_family_eisenstein_series_modular_forms V t) {L₀ L₁ : ι → ℂ} (h_u0_le_u : ∀ ψ, HasGoodLimit p (scaled_product_term 0 c (V ψ) N₀) (L₀ ψ))
    (hu₁ : ∀ ψ, HasGoodLimit p (modular_form_scaled c N₀ (V ψ)) (L₁ ψ)) (hU : is_sl2_invariant t c N₀)
    (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ, R (V ψ) τ₁ τ₂ =
      ((∏ ψ, L₀ ψ) * ∏ ψ, L₁ ψ) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ factorization_triples k,
          (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * trace_sum_x c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine mdiff_eventually_eq_implies_eq (mdiff_finset_prod fun ψ hψ =>
    (R_psi_mdifferentiable h (O.1 ψ) τ₁).2) (mdifferentiable_const.mul
      (mdiff_finset_prod fun k hk => mdiff_finset_prod fun x hx => ?_))
    ((R_factorization_asymptotically left_kernel_of_one_minus_eps H O h_u0_le_u hu₁ hU h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [factorization_triples, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (j_is_mdiff_valuation_height_bounds_5_2.comp (mdiff_of_linear_fractional_transform _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

private theorem SL2Z_invariance (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    modified_coefficient c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = modified_coefficient c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, subgroup_type.one_mul_submodule] at h1
  have is_unit_preserved_under_ring_map : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold modified_coefficient
  rw [Matrix.det_mul, g.2, mul_one, is_unit_preserved_under_ring_map]
  exact if_congr hiff rfl h1

private theorem sum_over_determinant_t (H : good_coefficient_system t N₀ m₀ c F) (O : is_good_family_eisenstein_series_modular_forms V t) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ, modified_coefficient c (V ψ) (matrix_from_triple_valuation_height_bounds_5 x * g.1) =
      trace_sum_x c V !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      matrix_from_triple_valuation_height_bounds_5 x := by
    simp [matrix_from_triple_valuation_height_bounds_5, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold trace_sum_x
  rw [hadj]
  symm
  obtain ⟨e, he⟩ := O.2 1 u
  refine Fintype.sum_equiv e _ _ fun ψ => ?_
  rw [he, Matrix.SpecialLinearGroup.coe_one, subgroup_type.one_mul_submodule]
  exact (SL2Z_invariance H (O.1 ψ) _ g).symm

private theorem double_sum_equality (left_kernel_of_one_minus_eps : j_invariant_surjective_equiv) (hS : stabilizer_cardinality_formula) (H : good_coefficient_system t N₀ m₀ c F) (O : is_good_family_eisenstein_series_modular_forms V t)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, perm_preserves_agreement_sets X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ factorization_triples k,
        (24 * trace_sum_x c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if modular_j_invariant_ratio (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = modular_j_invariant_ratio τ₁ then j_invariant_order τ₁ else 0) =
      ∑ ψ,
        (24 * ∑ X ∈ s, modified_coefficient c (V ψ) X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    orbit_representative_finset left_kernel_of_one_minus_eps hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (factorization_triples k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => matrix_from_triple_valuation_height_bounds_5 i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, factorization_triples, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have h_apply_2 : ∀ i ∈ I, perm_preserves_agreement_sets (f i) τ₁ τ₂ := fun i hi =>
    matrix_action_relation (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := decomposition_uniqueness_valuation_height_bounds_5 ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨h_apply_2 _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : matrix_from_triple_valuation_height_bounds_5 x' * g'.1 = matrix_from_triple_valuation_height_bounds_5 x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := decomposition_uniqueness_valuation_height_bounds_5 ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : ι, (V ψ).submodule_predicate_via_naturals t → ∀ i ∈ I, 0 ≤ modified_coefficient c (V ψ) (f i) := fun ψ hψ i hi =>
    (bounds_eisenstein_series_modular_forms H hψ (h_apply_2 i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ,
      ((24 * ∑ X ∈ I.image f, modified_coefficient c (V ψ) X).toNat : ℤ) =
        ∑ i ∈ I, 24 * modified_coefficient c (V ψ) (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (O.1 ψ)))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have log_height_bound_2 : ∀ g ∈ G x, ∑ ψ,
      24 * modified_coefficient c (V ψ) (f ⟨k, x, g⟩) =
        ((24 * trace_sum_x c V !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← sum_over_determinant_t H O x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (O.1 ψ) _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl log_height_bound_2, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem existence_bounded_p_adic_root (H : good_coefficient_system t N₀ m₀ c F) (hy : t.2 ≤ p ^ (4 - t.1)) (hψ : ψ.submodule_predicate_via_naturals t) :
    ∃ L, ‖L‖ ≤ p ^ (12 * (2 * N₀) + 12 * (10 ^ 6 * N₀)) ∧ HasGoodLimit p (modular_form_scaled c N₀ ψ) L := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨L, a, e⟩ := bounded_norm_existence 1 c N₀ ψ
  refine ⟨_, ?_, (HasGoodLimit.const (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne'))).mul e⟩
  rw [norm_mul, norm_pow, Complex.norm_natCast, pow_add]
  gcongr
  · exact Nat.one_le_cast.2 hp
  have := (H.2.2 ψ hψ).2.2.2.2.2.1 (transformed_vector_eisenstein_series_modular_forms 0 none ![1, 0]) (rank_one_matrix_construction (by simp) _).1.2 (rank_one_matrix_construction (by simp) _).1.1
  have y : (t.2 : ℝ) / p ^ (4 - t.1) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity)
  rw [card_le_pow_self, Int.toNat_le, ← Int.cast_le (R := ℝ), this]
  unfold wt
  push_cast
  rw [mul_comm (2 : ℝ) N₀]
  gcongr
  split_ifs <;> simp <;> linarith

def twisted_character_action_eisenstein_series_modular_forms (ψ : subgroup_type p) (z : SL(2, ZMod p) × SL(2, ZMod p)) : subgroup_type p := (z.1⁻¹).1 * ψ * z.2.1

theorem twisted_character_preserves_orbit_property (hψ : ψ.submodule_predicate_via_naturals t) : is_good_family_eisenstein_series_modular_forms (twisted_character_action_eisenstein_series_modular_forms ψ) t :=
  ⟨fun z => (hψ.left (by rw [(z.1⁻¹).2]; simp)).right (by rw [z.2.2]; simp), fun g h =>
    ⟨(Equiv.mulRight g⁻¹).prodCongr (Equiv.mulRight h), fun z => by
      rw [subgroup_type.select_as_sum g.1, twisted_character_action_eisenstein_series_modular_forms, twisted_character_action_eisenstein_series_modular_forms, subgroup_type.select_as_sum, subgroup_type.select_as_sum]; exact (congrArg₂ (map_scalar_mult · · ψ) (by simp) rfl).trans (subgroup_type.double_coset_composition _ _ _ _ _).symm⟩⟩

theorem structure_pseudo_modular_data.R_valence_bound_via_matrix_finset (h : structure_pseudo_modular_data c m₀ N₀ t A r b β n m R) (H : good_coefficient_system t N₀ m₀ c F)
    (hy : t.2 ≤ p ^ (4 - t.1)) (hU : is_sl2_invariant t c N₀) (hψ : ψ.submodule_predicate_via_naturals t) (τ₁ τ₂ : ℍ) : ∃ s : Finset int_matrix_2x2,
      (∀ X ∈ s, perm_preserves_agreement_sets X τ₁ τ₂) ∧ analytic_order (R ψ τ₁) τ₂ ≤ (24 * ∑ X ∈ s, modified_coefficient c ψ X).toNat := by
  have O := twisted_character_preserves_orbit_property hψ
  obtain ⟨s, hs, hsum⟩ := double_sum_equality j_invariant_six_properties_conjunction.1 j_invariant_six_properties_conjunction.2.2.2.2.2 H O τ₁ τ₂
  choose L₀ _ h_u0_le_u using fun z => bounded_norm_existence 0 c N₀ (twisted_character_action_eisenstein_series_modular_forms ψ z)
  choose L₁ _ hu₁ using fun z => existence_bounded_p_adic_root H hy (O.1 z)
  have H_product_rule := analytic_order_product Finset.univ (fun z (w : ℂ) => R (twisted_character_action_eisenstein_series_modular_forms ψ z) τ₁ (ofComplex w)) τ₂
    fun z _ => h.r_analytic_continuation (O.1 z) τ₁ _ τ₂.im_pos
  simp only [h.prod_eq j_invariant_six_properties_conjunction.1 H O h_u0_le_u hu₁ hU τ₁] at H_product_rule
  rw [analytic_order_product_j_differences j_invariant_six_properties_conjunction.2.1 τ₁ τ₂ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun z _ => (h_u0_le_u z).h_limit_ne_zero)
    (Finset.prod_ne_zero_iff.2 fun z _ => (hu₁ z).h_limit_ne_zero)), hsum] at H_product_rule
  have := bounded_order_implies_individual_bound _ _ (fun z => (24 * ∑ X ∈ s, modified_coefficient c (twisted_character_action_eisenstein_series_modular_forms ψ z) X).toNat) (Finset.mem_univ 1)
    (fun z _ => h.sum_bounded_by_analytic_order_variant fourier_analytic_identities_hold H (O.1 z) τ₁ τ₂ s hs) H_product_rule.ge
  exact ⟨s, fun X a => (hs X a).1, by simpa [twisted_character_action_eisenstein_series_modular_forms, analytic_order] using this⟩

end modular_forms_core.E
