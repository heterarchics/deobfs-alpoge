module
public import Proofs.eisenstein_nonvanishing

@[expose] public section

namespace valuation_height_bounds_4.modular_form_q_expansion_2

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open valuation_height_bounds_4
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

lemma sl2_action_composition {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a b : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : weil_tensor_action ρ a (weil_tensor_action ρ b φ) = weil_tensor_action ρ (a * b) φ := by
  funext x
  simp only [weil_tensor_action, map_mul, Matrix.mul_apply]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

lemma rep_commutes_scalar_mult {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (a : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (d : ℂ) (x : Fin 3 → ZMod p) :
    weil_tensor_action ρ a (fun y => φ y * d) x = weil_tensor_action ρ a φ x * d := by
  simp only [weil_tensor_action, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma slash_action_of_power (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) (N : ℕ) :
    (f ^ N) ∣[(N : ℤ) * k] γ = (f ∣[k] γ) ^ N := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (_ ^ (-k)), ← _root_.zpow_mul]
  congr 2
  ring

lemma cusp_function_power_analytic (N : ℕ) (F : ℍ → ℂ) (hF : AnalyticAt ℂ (cuspFunction N F) 0) :
    ∀ n : ℕ, AnalyticAt ℂ (cuspFunction N (F ^ (n + 1))) 0 ∧
      qExpansion N (F ^ (n + 1)) = qExpansion N F ^ (n + 1)
  | 0 => by simpa using hF
  | n + 1 => by
    obtain ⟨h1, h2⟩ := cusp_function_power_analytic N F hF n
    refine ⟨?_, ?_⟩
    · rw [pow_succ, cuspFunction_mul h1.continuousAt hF.continuousAt]
      exact h1.mul hF
    · rw [pow_succ, qExpansion_mul h1 hF, h2, ← pow_succ]

lemma cusp_function_sum_analytic {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f + g)) 0 := by
  rw [cuspFunction_add hf.continuousAt hg.continuousAt]
  exact hf.add hg

lemma cusp_function_product_analytic {N : ℝ} {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) (hg : AnalyticAt ℂ (cuspFunction N g) 0) :
    AnalyticAt ℂ (cuspFunction N (f * g)) 0 := by
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

lemma cusp_function_scalar_analytic {N : ℝ} {f : ℍ → ℂ} (a : ℂ)
    (hf : AnalyticAt ℂ (cuspFunction N f) 0) : AnalyticAt ℂ (cuspFunction N (a • f)) 0 := by
  rw [cuspFunction_smul hf.continuousAt]
  exact analyticAt_const.smul hf

lemma power_series_factor_X_pow (c : ℕ → ℂ) (r : ℕ) (hc : ∀ m < r, c m = 0) :
    PowerSeries.mk c = PowerSeries.X ^ r * PowerSeries.mk fun m => c (m + r) := by
  ext i
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs with h
  · simp [Nat.sub_add_cancel h]
  · exact hc i (by omega)

lemma power_series_pow_coeff_at_Nr (c : ℕ → ℂ) (r N : ℕ) (hc : ∀ m < r, c m = 0) :
    (PowerSeries.mk c ^ N).coeff (N * r) = c r ^ N ∧
      ∀ i < N * r, (PowerSeries.mk c ^ N).coeff i = 0 := by
  rw [power_series_factor_X_pow c r hc, mul_pow, ← pow_mul]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [mul_comm r N, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    simp
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by rw [Nat.mul_comm]; exact not_le.mpr hi)]

lemma power_series_map_range_membership (R : Subring ℂ) (P : PowerSeries ℂ) :
    P ∈ (PowerSeries.map R.subtype).range ↔ ∀ m, P.coeff m ∈ R := by
  constructor
  · rintro ⟨Q, rfl⟩ m
    rw [PowerSeries.coeff_map]
    exact Subtype.property _
  · intro hP
    refine ⟨PowerSeries.mk fun m => (⟨P.coeff m, hP m⟩ : R), ?_⟩
    ext m
    simp

def nonarchimedean_unit_subring {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (boolean_component_weight : IsNonarchimedean v) :
    Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (boolean_component_weight a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

lemma root_of_unity_abs_value_one {L : Type*} [Field L] (v : AbsoluteValue L ℝ) {z : L}
    {M : ℕ} (hM : M ≠ 0) (hz : z ^ M = 1) : v z = 1 := by
  have h := congrArg v hz
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (v.nonneg z) hM).mp h

lemma nonarchimedean_strict_triangle {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (boolean_component_weight : IsNonarchimedean v) {a b : L} (h : v b < v a) : v (a - b) = v a := by
  apply le_antisymm
  · calc v (a - b) = v (a + -b) := by rw [sub_eq_add_neg]
      _ ≤ max (v a) (v (-b)) := boolean_component_weight _ _
      _ = v a := by rw [map_neg_eq_map]; exact max_eq_left h.le
  · by_contra hlt
    push Not at hlt
    have := boolean_component_weight (a - b) b
    rw [sub_add_cancel] at this
    exact absurd this (not_le.mpr (max_lt hlt h))

lemma eigenvector_nonvanishing_2x2 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (u w : Fin 2 → ZMod p) (c : ZMod p) (hc : c ≠ 0)
    (hu : u ≠ 0) (hw : w ≠ 0) (h_u_in_m : u ᵥ* M = c • u) (h_bound_result_2 : w ᵥ* M = -c • w) :
    ¬ (u 0 = 0 ∧ w 0 = 0) ∧ (M 1 0 = 0 → u 0 = 0 ∨ w 0 = 0) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have c_lt_two_pow : c + c ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hc
  have hu0 := congrFun h_u_in_m 0
  have hu1 := congrFun h_u_in_m 1
  have hw0 := congrFun h_bound_result_2 0
  have hw1 := congrFun h_bound_result_2 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hu0 hu1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hw0 hw1
  refine ⟨fun ⟨ha, hb⟩ => ?_, fun eval_sum_result => ?_⟩
  · have unit_factorization_cond : u 1 ≠ 0 := fun h => hu (funext fun i => by fin_cases i <;> simp [ha, h])
    have w_j_eq_val : w 1 ≠ 0 := fun h => hw (funext fun i => by fin_cases i <;> simp [hb, h])
    rw [ha, zero_mul, zero_add] at hu1
    rw [hb, zero_mul, zero_add] at hw1
    have e1 := mul_left_cancel₀ unit_factorization_cond (hu1.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ w_j_eq_val (hw1.trans (mul_comm _ _))
    exact c_lt_two_pow (by linear_combination e2 - e1)
  · by_contra kernel_nonzero
    push Not at kernel_nonzero
    rw [eval_sum_result, mul_zero, add_zero] at hu0 hw0
    have e1 := mul_left_cancel₀ kernel_nonzero.1 (hu0.trans (mul_comm _ _))
    have e2 := mul_left_cancel₀ kernel_nonzero.2 (hw0.trans (mul_comm _ _))
    exact c_lt_two_pow (by linear_combination e2 - e1)

lemma map_mul_coeff_zero (V : PowerSeries ℤ) (E : PowerSeries ℂ) :
    (PowerSeries.map (Int.castRingHom ℂ) V * E).coeff 0 = (V.coeff 0 : ℂ) * E.coeff 0 := by
  simp [PowerSeries.coeff_mul]

lemma twelve_divides_5d3_plus_7d5 (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  apply Nat.dvd_of_mod_eq_zero
  have h := Nat.mod_lt d (by norm_num : 12 > 0)
  interval_cases hd : d % 12 <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hd]

lemma divisibility_sigma3_sigma5 (m : ℕ) : 12 ∣ 5 * σ 3 m + 7 * σ 5 m := by
  simp only [ArithmeticFunction.sigma_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun d _ => twelve_divides_5d3_plus_7d5 d

noncomputable def sigma_power_series_modular_form_q_expansion_3 (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (σ k m : ℤ)

noncomputable def normalized_divisor_combo_series : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (((5 * σ 3 m + 7 * σ 5 m) / 12 : ℕ) : ℤ)

lemma twelve_times_normalized_eq_combo :
    12 * normalized_divisor_combo_series = 5 * sigma_power_series_modular_form_q_expansion_3 3 + 7 * sigma_power_series_modular_form_q_expansion_3 5 := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [normalized_divisor_combo_series, sigma_power_series_modular_form_q_expansion_3]
  · simp only [normalized_divisor_combo_series, sigma_power_series_modular_form_q_expansion_3, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_mk, map_add, hm, ite_false]
    have := Nat.mul_div_cancel' (divisibility_sigma3_sigma5 m)
    exact_mod_cast this

lemma e4_q_expansion : qExpansion 1 ModularForm.E₄ =
    PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * sigma_power_series_modular_form_q_expansion_3 3) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [sigma_power_series_modular_form_q_expansion_3, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [sigma_power_series_modular_form_q_expansion_3, hm, map_ofNat, show bernoulli 4 = -1 / 30 by decide +kernel]
    norm_num

lemma e6_q_expansion : qExpansion 1 ModularForm.E₆ =
    PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * sigma_power_series_modular_form_q_expansion_3 5) := by
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [PowerSeries.coeff_map]
    simp [sigma_power_series_modular_form_q_expansion_3, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]
  · simp [sigma_power_series_modular_form_q_expansion_3, hm, map_ofNat, show bernoulli 6 = 1 / 42 by decide +kernel]
    norm_num

noncomputable def discriminant_delta : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
    ModularForm.mcast (by decide) (ModularForm.E₆.pow 2)

lemma discriminant_qexp_formula : qExpansion 1 ModularForm.discriminant =
    (1728 : ℂ)⁻¹ • (qExpansion 1 ModularForm.E₄ ^ 3 - qExpansion 1 ModularForm.E₆ ^ 2) := by
  have h_sum_elim_eq : (ModularForm.discriminant : ℍ → ℂ) = ⇑((1728 : ℂ)⁻¹ • discriminant_delta) := by
    funext τ
    simp only [discriminant_delta, FunLike.coe_smul, _root_.sub_apply, Pi.smul_apply,
      ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply, smul_eq_mul,
      ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [h_sum_elim_eq, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
  simp only [discriminant_delta, FunLike.coe_sub, ModularForm.coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

lemma discriminant_has_integer_expansion_with_vanishing : ∃ D : PowerSeries ℤ,
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X * D) ∧
        PowerSeries.constantCoeff D = 1 := by
  set sup_det_linear_independence := sigma_power_series_modular_form_q_expansion_3 3
  set ring_hom_row_transfer := sigma_power_series_modular_form_q_expansion_3 5
  set D : PowerSeries ℤ := normalized_divisor_combo_series + 100 * sup_det_linear_independence ^ 2 + 8000 * sup_det_linear_independence ^ 3 - 147 * ring_hom_row_transfer ^ 2
  have hD : (1 + 240 * sup_det_linear_independence) ^ 3 - (1 - 504 * ring_hom_row_transfer) ^ 2 = 1728 * D := by
    simp only [D]
    linear_combination (-144) * twelve_times_normalized_eq_combo
  have hq : qExpansion 1 ModularForm.discriminant = PowerSeries.map (Int.castRingHom ℂ) D := by
    rw [discriminant_qexp_formula, e4_q_expansion, e6_q_expansion, ← map_pow, ← map_pow,
      ← map_sub, hD, map_mul, map_ofNat]
    ext m
    simp
  have h0 : PowerSeries.constantCoeff D = 0 := by
    have h := CuspFormClass.qExpansion_coeff_zero (F := CuspForm 𝒮ℒ 12) (f := CuspForm.discriminant)
      one_pos one_mem_strictPeriods_SL
    rw [CuspForm.coe_discriminant, hq, PowerSeries.coeff_map] at h
    simpa using h
  obtain ⟨D1, hD1⟩ := PowerSeries.X_dvd_iff.mpr h0
  refine ⟨D1, by rw [hq, hD1], ?_⟩
  have h1 := ModularForm.discriminant_qExpansion_coeff_one
  rw [hq, hD1, PowerSeries.coeff_map, PowerSeries.coeff_succ_X_mul] at h1
  simpa using h1

lemma eisenstein_E4_has_integer_expansion : ∃ A : PowerSeries ℤ,
    qExpansion 1 ModularForm.E₄ = PowerSeries.map (Int.castRingHom ℂ) A ∧
      PowerSeries.constantCoeff A = 1 := by
  refine ⟨_, e4_q_expansion, ?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [sigma_power_series_modular_form_q_expansion_3, -PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one]

noncomputable def discriminant_pow_times_E4_pow (r j : ℕ) :
    ModularForm 𝒮ℒ ((r : ℤ) * 12 + (j : ℤ) * 4) :=
  ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow r).mul (ModularForm.E₄.pow j)

lemma discriminant_pow_E4_pow_pointwise (r j : ℕ) (τ : ℍ) : discriminant_pow_times_E4_pow r j τ =
    ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j := by
  simp [discriminant_pow_times_E4_pow, ModularForm.coe_pow]

lemma discriminant_pow_E4_pow_integer_expansion (r j : ℕ) : ∃ U : PowerSeries ℤ,
    qExpansion 1 (discriminant_pow_times_E4_pow r j) =
      PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U) ∧
      PowerSeries.constantCoeff U = 1 := by
  obtain ⟨D, hD, hD1⟩ := discriminant_has_integer_expansion_with_vanishing
  obtain ⟨A, hA, hA1⟩ := eisenstein_E4_has_integer_expansion
  refine ⟨D ^ r * A ^ j, ?_, by simp [hD1, hA1]⟩
  rw [discriminant_pow_times_E4_pow, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [show qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
    qExpansion 1 ModularForm.discriminant from rfl, hD, hA]
  simp only [map_mul, map_pow]
  ring

lemma qparam_pow_eq_qparam_one (p : ℕ) (hp : 1 ≤ p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = Function.Periodic.qParam 1 τ := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  push_cast
  field_simp

lemma exists_modular_form_gamma_p_with_q_expansion (height_with_unity_prepended : modular_form_q_expansion_criterion) (p : ℕ) (hp : 1 ≤ p) {k : ℤ}
    (f : ModularForm 𝒮ℒ k) : ∃ g : ModularForm (Gamma p) k, ⇑g = ⇑f ∧ ∀ γ : SL(2, ℤ),
      AnalyticAt ℂ (cuspFunction p (⇑g ∣[k] γ)) 0 ∧ qExpansion p (⇑g ∣[k] γ) =
        PowerSeries.mk fun m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0 := by
  refine height_with_unity_prepended p k (fun _ => ⇑f)
    (fun _ m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0) hp ?_ ?_ ?_
  · intro _ τ
    have h1 := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL τ
    have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left (by omega) h
    rw [← hinj.hasSum_iff]
    · convert h1 using 1
      funext m
      simp only [Function.comp, Nat.dvd_mul_right, ite_true,
        Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      rw [pow_mul, qparam_pow_eq_qparam_one p hp]
    · intro m hm
      have : ¬ p ∣ m := by
        rintro ⟨d, rfl⟩
        exact hm ⟨d, rfl⟩
      simp [this]
  · intro _ δ
    exact SlashInvariantFormClass.slash_action_eq f (Matrix.SpecialLinearGroup.mapGL ℝ δ)
      (MonoidHom.mem_range.mpr ⟨δ, rfl⟩)
  · intro _ _
    rfl

lemma exists_power_series_divisibility_factorization (p r : ℕ) (hp : 1 ≤ p) (U : PowerSeries ℤ)
    (hU : PowerSeries.constantCoeff U = 1) : ∃ V : PowerSeries ℤ,
      (PowerSeries.mk fun m => if p ∣ m then
        (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ r * U)).coeff (m / p) else 0) =
        PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) ∧
      PowerSeries.constantCoeff V = 1 := by
  refine ⟨PowerSeries.mk fun m => if p ∣ m then U.coeff (m / p) else 0, ?_, ?_⟩
  · ext m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_X_pow_mul']
    by_cases pm_intertwining : p ∣ m
    · obtain ⟨u, rfl⟩ := pm_intertwining
      have hpu : p * u / p = u := Nat.mul_div_cancel_left _ (by omega)
      by_cases h_reduce : r ≤ u
      · have h1 : p * r ≤ p * u := Nat.mul_le_mul_left p h_reduce
        have h2 : p * u - p * r = p * (u - r) := (Nat.mul_sub p u r).symm
        simp [hpu, h_reduce, h1, h2, Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      · have h1 : ¬ p * r ≤ p * u := fun h => h_reduce (Nat.le_of_mul_le_mul_left h (by omega))
        simp [hpu, h_reduce, h1]
    · have hnd : ∀ h : p * r ≤ m, ¬ p ∣ m - p * r := fun h hd => pm_intertwining (by
        have := Nat.dvd_add hd ⟨r, rfl⟩
        rwa [Nat.sub_add_cancel h] at this)
      by_cases h : p * r ≤ m
      · simp [pm_intertwining, h, hnd h]
      · simp [pm_intertwining, h]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [PowerSeries.coeff_mk, dvd_zero, ite_true, Nat.zero_div]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hU]

lemma exists_modular_form_discriminant_E4_power (height_with_unity_prepended : modular_form_q_expansion_criterion) (p r j : ℕ) (hp : 1 ≤ p) :
    ∃ (g : ModularForm (Gamma p) ((r : ℤ) * 12 + (j : ℤ) * 4)) (V : PowerSeries ℤ),
      (∀ τ, g τ = ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ j) ∧
      PowerSeries.constantCoeff V = 1 ∧
      ∀ γ : SL(2, ℤ), AnalyticAt ℂ (cuspFunction p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ)) 0 ∧
        qExpansion p (⇑g ∣[(r : ℤ) * 12 + (j : ℤ) * 4] γ) =
          PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * V) := by
  obtain ⟨g, hg, hgq⟩ := exists_modular_form_gamma_p_with_q_expansion height_with_unity_prepended p hp (discriminant_pow_times_E4_pow r j)
  obtain ⟨U, hU, extension_defect⟩ := discriminant_pow_E4_pow_integer_expansion r j
  obtain ⟨V, hV, hV1⟩ := exists_power_series_divisibility_factorization p r hp U extension_defect
  refine ⟨g, V, fun τ => by rw [hg, discriminant_pow_E4_pow_pointwise], hV1, fun γ => ⟨(hgq γ).1, ?_⟩⟩
  rw [(hgq γ).2, hU, hV]

end valuation_height_bounds_4.modular_form_q_expansion_2
