module
public import Proofs.binary_form_height_bound
public import Proofs.valuation_height_properties
public import Proofs.height_extension_invariance_2
public import Proofs.root_in_number_field

@[expose] public section

namespace valuation_height_bounds_4.integral_valuation_height

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

section Helpers

theorem discriminant_log_nonneg_valuation_height_bounds_5 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem valuation_integral_element_bounded {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : IsIntegral ℤ z) : v.valuation L z ≤ 1 :=
  v.valuation_le_one (⟨z, hz⟩ : 𝓞 L)

theorem root_of_integral_monic_is_integral {L : Type} [Field L] [NumberField L] {p : L[X]} (hm : p.Monic)
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e : L} (he : p.eval e = 0) : IsIntegral ℤ e := by
  have hl : p ∈ lifts (algebraMap (𝓞 L) L) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨g, hg, -, hgm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  have : IsIntegral (𝓞 L) e := ⟨g, hgm, by rw [← eval_map, hg, he]⟩
  exact isIntegral_trans (R := ℤ) (A := 𝓞 L) e this

theorem eval_integral_at_integral {L : Type} [Field L] {p : L[X]} (hp : ∀ i, IsIntegral ℤ (p.coeff i))
    {z : L} (hz : IsIntegral ℤ z) : IsIntegral ℤ (p.eval z) := by
  rw [eval_eq_sum_range]
  exact IsIntegral.sum _ fun i _ => (hp i).mul (hz.pow i)

theorem monotone_in_set_integral_valuation_height {K : Type} [Field K] [NumberField K]
    {S T : Finset (HeightOneSpectrum (𝓞 K))} {x : K} (h : integral_outside_set S x) (hST : S ⊆ T) :
    integral_outside_set T x :=
  fun v boolean_component_weight => h v fun h' => boolean_component_weight (hST h')

theorem valuation_product_eq_one_implies_eq_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  by_contra kernel_nonzero
  have hlt : a < 1 := lt_of_le_of_ne ha kernel_nonzero
  have : a * b < 1 := by
    calc a * b ≤ a * 1 := by gcongr
      _ = a := mul_one a
      _ < 1 := hlt
  exact absurd h this.ne

theorem valuation_polynomial_eval_bounded_computable_height_bounds_2 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {p : L[X]} (hp : ∀ i, v.valuation L (p.coeff i) ≤ 1) {t : L}
    (ht : v.valuation L t ≤ 1) : v.valuation L (p.eval t) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hp i) (pow_le_one' ht i)

end Helpers


section Taylor

variable {L : Type} [Field L] [NumberField L]

theorem valuation_eval_exact (v : HeightOneSpectrum (𝓞 L)) {p : L[X]}
    (hp : ∀ i, IsIntegral ℤ (p.coeff i)) {e x : L} (he : IsIntegral ℤ e) (hr : p.eval e = 0)
    (hd : v.valuation L (p.derivative.eval e) = 1)
    (hlt : v.valuation L (x - e) < 1) : v.valuation L (p.eval x) = v.valuation L (x - e) := by
  set q := taylor e p with hq
  set R := divX (divX q)
  set t := x - e
  have integral_valued_implies_bounded_denominator : divX q = R * X + C (q.coeff 1) := by
    rw [← divX_mul_X_add (divX q), coeff_divX]
  have h_approx_2 : q = (R * X + C (q.coeff 1)) * X + C (q.coeff 0) := by
    rw [← integral_valued_implies_bounded_denominator, divX_mul_X_add]
  have logHeight_nat_bound : ∀ m : ℕ, IsIntegral ℤ (m : L) := fun m => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := (m : ℤ))
  have hcoeff : ∀ n, IsIntegral ℤ (q.coeff n) := fun n => by
    rw [hq, taylor_coeff]
    refine eval_integral_at_integral (fun i => ?_) he
    rw [hasseDeriv_coeff]
    exact (logHeight_nat_bound _).mul (hp _)
  have hR : ∀ n, v.valuation L (R.coeff n) ≤ 1 := fun n => by
    simp only [R, coeff_divX]
    exact valuation_integral_element_bounded v (hcoeff _)
  have hx : p.eval x = (R.eval t * t + p.derivative.eval e) * t := by
    have h1 : q.eval t = p.eval x := by rw [hq, taylor_eval, sub_add_cancel]
    have h2 : q.eval t = (R.eval t * t + q.coeff 1) * t + q.coeff 0 := by
      conv_lhs => rw [h_approx_2]
      simp
    rw [← h1, h2, hq, taylor_coeff_zero, taylor_coeff_one, hr, add_zero]
  have option_equiv_eq : v.valuation L (R.eval t * t) < v.valuation L (p.derivative.eval e) := by
    rw [hd, map_mul]
    calc v.valuation L (R.eval t) * v.valuation L t ≤ 1 * v.valuation L t := by
          gcongr
          exact valuation_polynomial_eval_bounded_computable_height_bounds_2 v hR hlt.le
      _ < 1 := by rw [one_mul]; exact hlt
  rw [hx, map_mul, Valuation.map_add_eq_of_lt_right _ option_equiv_eq, hd, one_mul]

end Taylor

section Tower

theorem discriminant_bound_tower (hD : discriminant_bound_adjoin) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (ρ : L) (hgen : IntermediateField.adjoin K ({ρ} : Set L) = ⊤)
    {D k : ℕ} (hK : finrank ℚ K ≤ D) (hm : finrank K L ≤ k) {α Q : ℝ} (hQ : 1 ≤ Q)
    (hdisc : Real.log |(discr K : ℝ)| ≤ α * Q) (hρ : ht ρ ≤ Q) :
    Real.log |(discr L : ℝ)| ≤ (k * α + 2 * D * (k : ℝ) ^ 2 * (D * k + 2)) * Q := by
  have h := hD K L ρ hgen
  have hK' : (finrank ℚ K : ℝ) ≤ D := by exact_mod_cast hK
  have hm' : (finrank K L : ℝ) ≤ k := by exact_mod_cast hm
  have h0 := discriminant_log_nonneg_valuation_height_bounds_5 K
  have h_delta_bound_4 : 0 ≤ ht ρ := height_elem_nonneg ρ
  have h1 : (finrank K L : ℝ) * Real.log |(discr K : ℝ)| ≤ k * (α * Q) :=
    mul_le_mul hm' hdisc h0 (Nat.cast_nonneg k)
  have h2 : 2 * (finrank ℚ K : ℝ) * (finrank K L : ℝ) ^ 2 *
      ((finrank ℚ K * finrank K L + 1) * ht ρ + 1) ≤
      2 * (D : ℝ) * (k : ℝ) ^ 2 * ((D * k + 1) * Q + Q) := by
    gcongr
  nlinarith

noncomputable def iterated_disc_bound_coeff (D k : ℕ) : ℝ :=
  let α₁ : ℝ := k * 1 + 2 * D * (k : ℝ) ^ 2 * (D * k + 2)
  let α₂ : ℝ := k * α₁ + 2 * (D * k : ℕ) * (k : ℝ) ^ 2 * ((D * k : ℕ) * k + 2)
  k * α₂ + 2 * (D * k * k : ℕ) * (k : ℝ) ^ 2 * ((D * k * k : ℕ) * k + 2)

end Tower

section Tower

theorem exists_extension_splitting_into_three_roots (hD : discriminant_bound_adjoin) {F : Type} [Field F] [NumberField F] {f : F[X]}
    (hfm : f.Monic) (hk : 3 ≤ f.natDegree) {Q : ℝ} (hQ : 1 ≤ Q)
    (hDF : Real.log |(discr F : ℝ)| ≤ Q) (hH : poly_height f + Real.log 2 ≤ Q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e₁ e₂ e₃ : L) (g : L[X]),
      f.map (algebraMap F L) = (X - C e₁) * ((X - C e₂) * ((X - C e₃) * g)) ∧
      finrank ℚ L ≤ finrank ℚ F * f.natDegree * f.natDegree * f.natDegree ∧
      Real.log |(discr L : ℝ)| ≤ iterated_disc_bound_coeff (finrank ℚ F) f.natDegree * Q := by
  set k := f.natDegree with k_def
  set d := finrank ℚ F
  obtain ⟨L₁, _, _, _, e₁, he₁, base_change_poly, q1_nat_degree⟩ := root_in_number_field_extension (f := f) (by omega)
  set f₁ := f.map (algebraMap F L₁) with def_f1
  have hr₁ : IsRoot f₁ e₁ := by
    rw [IsRoot, def_f1, eval_map, ← aeval_def]; exact he₁
  set g₁ := f₁ /ₘ (X - C e₁)
  have hf₁ : f₁ = (X - C e₁) * g₁ := (mul_divByMonic_eq_iff_isRoot.2 hr₁).symm
  have hg₁ : g₁.natDegree = k - 1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C e₁), def_f1, natDegree_map, natDegree_X_sub_C]
  obtain ⟨L₂, _, _, _, e₂, he₂, gen_preservation, h_total_degree_2⟩ := root_in_number_field_extension (f := g₁) (by omega)
  let _ : Algebra F L₂ := ((algebraMap L₁ L₂).comp (algebraMap F L₁)).toAlgebra
  set f₂ := g₁.map (algebraMap L₁ L₂) with f2_def
  have hr₂ : IsRoot f₂ e₂ := by
    rw [IsRoot, f2_def, eval_map, ← aeval_def]; exact he₂
  set g₂ := f₂ /ₘ (X - C e₂)
  have hf₂ : f₂ = (X - C e₂) * g₂ := (mul_divByMonic_eq_iff_isRoot.2 hr₂).symm
  have hg₂ : g₂.natDegree = k - 2 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C e₂), f2_def, natDegree_map, natDegree_X_sub_C, hg₁]
    omega
  obtain ⟨L₃, _, _, _, e₃, h_e_def, h_scaling_3, h_specialization_deg_eq⟩ := root_in_number_field_extension (f := g₂) (by omega)
  let _ : Algebra F L₃ := ((algebraMap L₂ L₃).comp (algebraMap F L₂)).toAlgebra
  set f₃ := g₂.map (algebraMap L₂ L₃) with h_f3_def
  have hr₃ : IsRoot f₃ e₃ := by
    rw [IsRoot, h_f3_def, eval_map, ← aeval_def]; exact h_e_def
  set g₃ := f₃ /ₘ (X - C e₃)
  have hf₃ : f₃ = (X - C e₃) * g₃ := (mul_divByMonic_eq_iff_isRoot.2 hr₃).symm
  have hF₂ : f.map (algebraMap F L₂) = (X - C (algebraMap L₁ L₂ e₁)) * ((X - C e₂) * g₂) := by
    have : f.map (algebraMap F L₂) = f₁.map (algebraMap L₁ L₂) := by
      rw [def_f1, map_map]; rfl
    rw [this, hf₁, Polynomial.map_mul, ← f2_def, hf₂]
    simp
  have h_iterated_bounds : f.map (algebraMap F L₃) = (X - C (algebraMap L₂ L₃ (algebraMap L₁ L₂ e₁))) *
      ((X - C (algebraMap L₂ L₃ e₂)) * ((X - C e₃) * g₃)) := by
    have : f.map (algebraMap F L₃) = (f.map (algebraMap F L₂)).map (algebraMap L₂ L₃) := by
      rw [map_map]; rfl
    rw [this, hF₂, Polynomial.map_mul, Polynomial.map_mul, ← h_f3_def, hf₃]
    simp
  have h_aeval_zero_18 : aeval e₂ f = 0 := by
    rw [aeval_def, ← eval_map, hF₂]
    simp
  have h_aeval_zero_13 : aeval e₃ f = 0 := by
    rw [aeval_def, ← eval_map, h_iterated_bounds]
    simp
  have hd₁ : finrank ℚ L₁ ≤ d * k := by
    rw [← Module.finrank_mul_finrank ℚ F L₁]
    exact Nat.mul_le_mul_left _ q1_nat_degree
  have hd₂ : finrank ℚ L₂ ≤ d * k * k := by
    rw [← Module.finrank_mul_finrank ℚ L₁ L₂]
    exact Nat.mul_le_mul hd₁ (h_total_degree_2.trans (by omega))
  have hd₃ : finrank ℚ L₃ ≤ d * k * k * k := by
    rw [← Module.finrank_mul_finrank ℚ L₂ L₃]
    exact Nat.mul_le_mul hd₂ (h_specialization_deg_eq.trans (by omega))
  have hΔ₁ := discriminant_bound_tower hD e₁ base_change_poly (D := d) (k := k) le_rfl q1_nat_degree hQ (α := 1)
    (by rw [one_mul]; exact hDF) ((height_of_algebraic_integer_bound_valuation_height_bounds_5 hfm he₁).trans hH)
  have delta_ne_zero_2 := discriminant_bound_tower hD e₂ gen_preservation (D := d * k) (k := k) hd₁ (h_total_degree_2.trans (by omega)) hQ
    hΔ₁ ((height_of_algebraic_integer_bound_valuation_height_bounds_5 hfm h_aeval_zero_18).trans hH)
  have h_discriminant_bound_3 := discriminant_bound_tower hD e₃ h_scaling_3 (D := d * k * k) (k := k) hd₂ (h_specialization_deg_eq.trans (by omega)) hQ
    delta_ne_zero_2 ((height_of_algebraic_integer_bound_valuation_height_bounds_5 hfm h_aeval_zero_13).trans hH)
  exact ⟨L₃, inferInstance, inferInstance, inferInstance, _, _, _, g₃, h_iterated_bounds, hd₃, h_discriminant_bound_3⟩

end Tower

section Power

variable {L : Type} [Field L] [NumberField L]

theorem height_product_three_root_diffs_bound {p : L[X]} (hp : ∀ i, IsIntegral ℤ (p.coeff i))
    {T : Finset (HeightOneSpectrum (𝓞 L))} {e₁ e₂ e₃ x y : L} (h₁ : IsIntegral ℤ e₁)
    (h₂ : IsIntegral ℤ e₂) (h₃ : IsIntegral ℤ e₃) (hr₁ : p.eval e₁ = 0) (hr₂ : p.eval e₂ = 0)
    (hr₃ : p.eval e₃ = 0) (hx : integral_outside_set T x)
    (hδ : ∀ v ∉ T, v.valuation L (p.derivative.eval e₁ * p.derivative.eval e₂ *
      p.derivative.eval e₃ * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃))) = 1)
    (hy : y ^ 2 = p.eval x) (hy0 : p.eval x ≠ 0) :
    rth_power_unit_outside_set T 2 ((x - e₁) * (x - e₂) * (x - e₃)) := by
  intro v boolean_component_weight
  set V := v.valuation L
  have hI : ∀ {z : L}, IsIntegral ℤ z → V z ≤ 1 := fun hz => valuation_integral_element_bounded v hz
  have hd : ∀ {e : L}, IsIntegral ℤ e → IsIntegral ℤ (p.derivative.eval e) := fun he =>
    eval_integral_at_integral (fun i => by
      rw [coeff_derivative]
      exact (hp _).mul (by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := ((i : ℤ) + 1))))
      he
  have h_delta_v_le := hδ v boolean_component_weight
  have hA := hI ((h₁.sub h₂).mul (h₁.sub h₃) |>.mul (h₂.sub h₃))
  have hd₃ := hI (hd h₃)
  have hd₂ := hI (hd h₂)
  have hd₁ := hI (hd h₁)
  rw [map_mul, map_mul, map_mul] at h_delta_v_le
  have derivative_eval_product : V (p.derivative.eval e₁) * V (p.derivative.eval e₂) * V (p.derivative.eval e₃) = 1 :=
    valuation_product_eq_one_implies_eq_one (mul_le_one' (mul_le_one' hd₁ hd₂) hd₃) hA h_delta_v_le
  have pi_pow_mem_A : V ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) = 1 := by
    rw [mul_comm] at h_delta_v_le
    exact valuation_product_eq_one_implies_eq_one hA (mul_le_one' (mul_le_one' hd₁ hd₂) hd₃) h_delta_v_le
  have u₁₂ := valuation_product_eq_one_implies_eq_one (mul_le_one' hd₁ hd₂) hd₃ derivative_eval_product
  have u₃ : V (p.derivative.eval e₃) = 1 := by
    rw [mul_comm] at derivative_eval_product; exact valuation_product_eq_one_implies_eq_one hd₃ (mul_le_one' hd₁ hd₂) derivative_eval_product
  have u₁ := valuation_product_eq_one_implies_eq_one hd₁ hd₂ u₁₂
  have sum_problem_instance_parameters : V (p.derivative.eval e₂) = 1 := by
    rw [mul_comm] at u₁₂; exact valuation_product_eq_one_implies_eq_one hd₂ hd₁ u₁₂
  rw [map_mul, map_mul] at pi_pow_mem_A
  have h12 := hI (h₁.sub h₂)
  have h13 := hI (h₁.sub h₃)
  have h23 := hI (h₂.sub h₃)
  have zero_mult_eq_one := valuation_product_eq_one_implies_eq_one (mul_le_one' h12 h13) h23 pi_pow_mem_A
  have v₂₃ : V (e₂ - e₃) = 1 := by
    rw [mul_comm] at pi_pow_mem_A; exact valuation_product_eq_one_implies_eq_one h23 (mul_le_one' h12 h13) pi_pow_mem_A
  have v₁₂ := valuation_product_eq_one_implies_eq_one h12 h13 zero_mult_eq_one
  have v₁₃ : V (e₁ - e₃) = 1 := by
    rw [mul_comm] at zero_mult_eq_one; exact valuation_product_eq_one_implies_eq_one h13 h12 zero_mult_eq_one
  have hxv : V x ≤ 1 := hx v boolean_component_weight
  have hle : ∀ {e : L}, IsIntegral ℤ e → V (x - e) ≤ 1 := fun he =>
    (Valuation.map_sub _ _ _).trans (max_le hxv (hI he))
  have other : ∀ a b : L, V (a - b) = 1 → V (x - a) < 1 → V (x - b) = 1 := fun a b hab hxa => by
    rw [show x - b = (x - a) + (a - b) by ring, Valuation.map_add_eq_of_lt_right _ (hab ▸ hxa), hab]
  have hy2 : V (y ^ 2) = V (p.eval x) := by rw [hy]
  have kernel_nonzero : ∀ {e : L}, p.eval e = 0 → V (x - e) ≠ 0 := fun he h0 => by
    rw [map_eq_zero, sub_eq_zero] at h0
    exact hy0 (h0 ▸ he)
  have h_valued_nonzero : y ≠ 0 := by
    rintro rfl; exact hy0 (by rw [← hy]; ring)
  have close : ∀ {e : L}, p.eval e = 0 → V ((x - e₁) * (x - e₂) * (x - e₃)) = V (x - e) →
      V (p.eval x) = V (x - e) → ∃ w : L, w ≠ 0 ∧ V ((x - e₁) * (x - e₂) * (x - e₃) / w ^ 2) = 1 :=
    fun he hP hpx => ⟨y, h_valued_nonzero, by rw [map_div₀, hy2, hP, hpx, div_self (kernel_nonzero he)]⟩
  by_cases c₁ : V (x - e₁) < 1
  · refine close hr₁ ?_ (valuation_eval_exact v hp h₁ hr₁ u₁ c₁)
    rw [map_mul, map_mul, other _ _ v₁₂ c₁, other _ _ v₁₃ c₁, mul_one, mul_one]
  by_cases c₂ : V (x - e₂) < 1
  · have v₂₁ : V (e₂ - e₁) = 1 := by rw [Valuation.map_sub_swap]; exact v₁₂
    refine close hr₂ ?_ (valuation_eval_exact      v hp h₂ hr₂ sum_problem_instance_parameters c₂)
    rw [map_mul, map_mul, other _ _ v₂₁ c₂, other _ _ v₂₃ c₂, one_mul, mul_one]
  by_cases c₃ : V (x - e₃) < 1
  · have v₃₁ : V (e₃ - e₁) = 1 := by rw [Valuation.map_sub_swap]; exact v₁₃
    have h_v_diff_eq_one : V (e₃ - e₂) = 1 := by rw [Valuation.map_sub_swap]; exact v₂₃
    refine close hr₃ ?_ (valuation_eval_exact      v hp h₃ hr₃ u₃ c₃)
    rw [map_mul, map_mul, other _ _ v₃₁ c₃, other _ _ h_v_diff_eq_one c₃, one_mul, one_mul]
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_pow, div_one, map_mul, map_mul, (hle h₁).antisymm (not_lt.1 c₁),
    (hle h₂).antisymm (not_lt.1 c₂), (hle h₃).antisymm (not_lt.1 c₃), one_mul, one_mul]

end Power

section measure_minkowski_constructions

variable {L : Type} [Field L] [NumberField L]

theorem height_sum_bound_computable_height_bounds_2_3 {ι : Type} (s : Finset ι) (g : ι → L) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [height_add_le_log2_add_height_bound_algebraic_independence (g a) (∑ i ∈ s, g i)]

theorem height_natural_number_bound_computable_height_bounds_2 (m : ℕ) : ht (m : L) ≤ m := by
  have h := height_int_le_natAbs_mul_log2 (F := L) (m : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((m : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg m)]
  rcases le_total (m : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

theorem height_eval_bound (p : L[X]) {n : ℕ} (hn : p.natDegree < n) (z : L) :
    ht (p.eval z) ≤ ∑ i ∈ Finset.range n, (ht (p.coeff i) + i * ht z + Real.log 2) := by
  rw [eval_eq_sum_range' hn]
  refine (height_sum_bound_computable_height_bounds_2_3 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have := height_mul_le_add_height_bound_algebraic_independence (p.coeff i) (z ^ i)
  rw [ht_pow] at this
  linarith

theorem height_derivative_eval_bound {F : Type} [Field F] [NumberField F] [Algebra F L] {f : F[X]}
    {k : ℕ} (hk : f.natDegree = k) (from_membership : 1 ≤ k) {e : L} {B : ℝ} (he : ht e ≤ B) :
    ht ((f.map (algebraMap F L)).derivative.eval e) ≤ poly_height f + k * (k + k * B + 1) := by
  have total_coeff_degree : (f.map (algebraMap F L)).derivative.natDegree < k := by
    rw [← hk, ← natDegree_map (algebraMap F L) (p := f)]
    exact natDegree_derivative_lt (by rw [natDegree_map]; omega)
  refine (height_eval_bound _ total_coeff_degree e).trans ?_
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos; linarith
  have he0 : 0 ≤ ht e := height_elem_nonneg e
  have log_height_bound : ∀ i ∈ Finset.range k, ht ((f.map (algebraMap F L)).derivative.coeff i) + i * ht e +
      Real.log 2 ≤ ht (f.coeff (i + 1)) + (k + k * B + 1) := fun i hi => by
    have hik : (i : ℝ) + 1 ≤ k := by
      have := Finset.mem_range.1 hi; exact_mod_cast this
    rw [coeff_derivative, coeff_map, ← height_invariant_under_extension (L := L) (f.coeff (i + 1))]
    have h1 := height_mul_le_add_height_bound_algebraic_independence (algebraMap F L (f.coeff (i + 1))) ((i : L) + 1)
    have h2 := height_natural_number_bound_computable_height_bounds_2 (L := L) (i + 1)
    push_cast at h2
    have h3 : (i : ℝ) * ht e ≤ k * B := by
      have : (i : ℝ) ≤ k := by linarith
      exact mul_le_mul this he he0 (Nat.cast_nonneg k)
    linarith
  refine (Finset.sum_le_sum log_height_bound).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ∑ i ∈ Finset.range k, ht (f.coeff (i + 1)) ≤ poly_height f := by
    rw [poly_height, hk, Finset.sum_range_succ']
    linarith [height_elem_nonneg (f.coeff 0)]
  linarith

end measure_minkowski_constructions

end valuation_height_bounds_4.integral_valuation_height
