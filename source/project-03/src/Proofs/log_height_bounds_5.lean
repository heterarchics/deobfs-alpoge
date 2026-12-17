module
public import Proofs.cone_data_evaluation
import Proofs.number_field_height_extension

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module

private lemma log_height_pair_eq_logHeight_one {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma logHeight_algebraMap_finrank_ratio {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L'), algebraMap L L' x] / finrank ℚ L' =
      logHeight ![(1 : L), x] / finrank ℚ L := by
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have boolean_component_weight : algebraMap L L' ∘ ![(1 : L), x] = ![(1 : L'), algebraMap L L' x] := by
    funext i
    fin_cases i <;> simp
  have h := bounded_height_framework.ring_localization_derivation.logHeight_extension_linear (L' := L') ![(1 : L), x]
  rw [boolean_component_weight] at h
  have tower_degree_lower_bound : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have he : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  rw [h, ← Module.finrank_mul_finrank ℚ L L']
  push_cast
  field_simp

private lemma logHeight_mul_le_add {K : Type} [Field K] [NumberField K] (x y : K) :
    logHeight ![(1 : K), x * y] ≤ logHeight ![(1 : K), x] + logHeight ![(1 : K), y] := by
  simp only [log_height_pair_eq_logHeight_one]
  exact logHeight₁_mul_le x y

private lemma logHeight_pow_eq_mul {K : Type} [Field K] [NumberField K] (x : K) (m : ℕ) :
    logHeight ![(1 : K), x ^ m] = m * logHeight ![(1 : K), x] := by
  simp only [log_height_pair_eq_logHeight_one]
  exact logHeight₁_pow x m

private lemma logHeight_inv_eq {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x⁻¹] = logHeight ![(1 : K), x] := by
  simp only [log_height_pair_eq_logHeight_one]
  exact logHeight₁_inv x

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma abs_val_int_le_abs (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self m

private lemma abs_val_monoid_prod_bound [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma abs_val_poly_eval_bound (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (abs_val_int_le_abs v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma abs_val_poly_eval_nonarch_bound {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine boolean_component_weight.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    boolean_component_weight.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section uniform_derivation_witness

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma sup_abs_val_finite_mul_support {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_)
      (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

private lemma mul_height_bound_via_power {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (gauss_theta_result : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have is_fourier_type := sup_abs_val_finite_mul_support hx
  have normalized_ratio_power := sup_abs_val_finite_mul_support hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v boolean_component_weight => Real.iSup_le (gauss_theta_result v boolean_component_weight) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow is_fourier_type]
    exact finprod_le_finprod₀ normalized_ratio_power (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (is_fourier_type.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end uniform_derivation_witness

private lemma logHeight_option_le_sum {K : Type} [Field K] [NumberField K] {σ : Type} [Fintype σ]
    (x : σ → K) :
    logHeight (fun o : Option σ => o.elim 1 x) ≤ ∑ i, logHeight ![(1 : K), x i] := by
  classical
  let f : Option σ → σ → Fin 2 := fun o a => o.elim 0 fun i => if a = i then 1 else 0
  have hY : (fun o : Option σ => o.elim 1 x) =
      (fun I : σ → Fin 2 => ∏ a, ![(1 : K), x a] (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  rw [hY]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  exact logHeight_fun_prod_eq (x := fun a => ![(1 : K), x a]) fun a h => by
    simpa using congr_fun h 0

private lemma log_height_aeval_bound_gaussian_theta_transformations {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [NumberField K] (x : σ → K),
      logHeight ![(1 : K), aeval x P] ≤
        finrank ℚ K * B + P.totalDegree * ∑ i, logHeight ![(1 : K), x i] := by
  classical
  set A : ℝ := ∑ d ∈ P.support, |(P.coeff d : ℝ)| with hA
  have h_poly_coeff_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := 1 + A with hB
  have hB1 : 1 ≤ B := by linarith
  refine ⟨Real.log B, Real.log_nonneg hB1, fun K _ _ x => ?_⟩
  set X : Option σ → K := fun o => o.elim 1 x with hX
  have h_log_height_nonneg_4 : X ≠ 0 := fun h => one_ne_zero (congr_fun h none)
  set N := P.totalDegree
  have hM : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (X o) := fun v =>
    le_trans (by simp [X]) (Finite.le_ciSup (fun o => v (X o)) none)
  have hmono : ∀ v : AbsoluteValue K ℝ, ∀ d ∈ P.support,
      v (∏ i ∈ d.support, x i ^ d i) ≤ (⨆ o, v (X o)) ^ N := by
    intro v d hd
    have hM1 := hM v
    have hρ : ∀ i, v (x i) ≤ ⨆ o, v (X o) := fun i =>
      Finite.le_ciSup (fun o => v (X o)) (some i)
    refine (abs_val_monoid_prod_bound v hρ d).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hM1 ?_
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have gauss_theta_result : ∀ v ∈ AdmissibleAbsValues.archAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ B * (⨆ o, v (X o)) ^ N := by
    intro v _ j
    have hM1 := hM v
    have house_pow_le_pow_house : 1 ≤ (⨆ o, v (X o)) ^ N := one_le_pow₀ hM1
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (abs_val_poly_eval_bound v P x (hmono v)).trans ?_
      gcongr
      linarith
  have hnon : ∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ (⨆ o, v (X o)) ^ N := by
    intro v boolean_component_weight j
    have hM1 := hM v
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      exact one_le_pow₀ hM1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact abs_val_poly_eval_nonarch_bound (AdmissibleAbsValues.isNonarchimedean v boolean_component_weight) P x
        (pow_nonneg (zero_le_one.trans hM1) _) (hmono v)
  have h := mul_height_bound_via_power h_log_height_nonneg_4 ![(1 : K), aeval x P] N hB1 gauss_theta_result hnon
  rw [totalWeight_eq_finrank] at h
  have hl : logHeight ![(1 : K), aeval x P] ≤ finrank ℚ K * Real.log B + N * logHeight X := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
    calc _ ≤ Real.log (B ^ finrank ℚ K * mulHeight X ^ N) := Real.log_le_log (mulHeight_pos _) h
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hX' := logHeight_option_le_sum x
  exact hl.trans (by gcongr)

private lemma integral_element_valuation_bounded_gaussian_theta_transformations {K : Type} [Field K] [NumberField K]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K} (hx : IsIntegral ℤ x) :
    w.valuation K x ≤ 1 :=
  w.valuation_le_one (K := K) (⟨x, hx⟩ : 𝓞 K)

private lemma valuation_transfer_algebra_map {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {ι : Type} {q : ℕ} (hq : q.Prime) (u : ι → L)
    (hint : ∀ a, IsIntegral ℤ (u a))
    (hprim : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
      ∃ a, w.valuation L (u a) = 1)
    (w' : IsDedekindDomain.HeightOneSpectrum (𝓞 L')) (hw' : (q : 𝓞 L') ∈ w'.asIdeal) :
    ∃ a, w'.valuation L' (algebraMap L L' (u a)) = 1 := by
  let φ : 𝓞 L →+* 𝓞 L' := algebraMap (𝓞 L) (𝓞 L')
  have hcoe : ∀ r : 𝓞 L, algebraMap (𝓞 L') L' (φ r) = algebraMap L L' (algebraMap (𝓞 L) L r) :=
    fun r => rfl
  have zero_character_bounded_denominator : (q : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmem : (q : 𝓞 L) ∈ w'.asIdeal.comap φ := by
    rw [Ideal.mem_comap, map_natCast]
    exact hw'
  have := w'.isPrime
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨w'.asIdeal.comap φ, inferInstance, fun h => zero_character_bounded_denominator (by rw [h] at hmem; simpa using hmem)⟩
  obtain ⟨a, ha⟩ := hprim w hmem
  refine ⟨a, ?_⟩
  let r : 𝓞 L := ⟨u a, (mem_integralClosure_iff ℤ L).mpr (hint a)⟩
  have hr : u a = algebraMap (𝓞 L) L r := rfl
  rw [hr, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem] at ha
  rw [hr, ← hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact ha

private lemma log_discriminant_nonneg_height_bound_system (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private lemma sum_log_primes_subtype_eq_height_absolute_value_bounds_3 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ (S.subtype Nat.Prime : Finset Nat.Primes), Real.log ((q : ℕ) : ℝ) =
      ∑ q ∈ S, Real.log (q : ℝ) := by
  rw [Finset.sum_subtype_eq_sum_filter (f := fun q : ℕ => Real.log (q : ℝ)),
    Finset.filter_true_of_mem hS]

private lemma aeval_weighted_homogeneous_scaling_height_absolute_value_bounds_3 {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {w : σ → ℕ} {n : ℕ} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w n) (c : A)
    (x : σ → A) : aeval (fun i => c ^ w i * x i) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = n := hφ (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  have he : ∑ i ∈ d.support, w i * d i = ∑ i ∈ d.support, d i • w i :=
    Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.mul_comm]
  rw [he]
  ring

private lemma aeval_cone_decomposition (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.cone_eval_map s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.cone_combined_map t y) (𝒞.W f) := by
  have h : 𝒞.cone_eval_map s t y =
      fun v => algebraMap L L' s ^ 𝒞.action_2 v * 𝒞.cone_combined_map t y v := by
    funext v
    rcases v with a | j
    · simp [Cone.cone_eval_map, Cone.cone_combined_map, Cone.action_2, map_mul]
    · simp [Cone.cone_eval_map, Cone.cone_combined_map, Cone.action_2]
  rw [h]
  exact aeval_weighted_homogeneous_scaling_height_absolute_value_bounds_3 (𝒞.is_weighted_homogeneous_2 f) _ _

private lemma bound_h_over_d_height_absolute_value_bounds_3 {h C X Y Z d a E Λ : ℝ} (hd : 0 < d) (h_log_height_nonneg_4 : 0 ≤ X)
    (log_height_nonneg_2 : 0 ≤ Y) (h_z_nonneg : 0 ≤ Z) (hh : h ≤ C * (X + Y + d * Z)) (hX : X / d ≤ a * Λ)
    (hY : Y / d ≤ E * Λ) (morphism_evaluation_at_points : Z ≤ E * Λ) : h / d ≤ |C| * (a + 2 * E) * Λ := by
  have h1 : h ≤ |C| * (X + Y + d * Z) :=
    hh.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have e : X + Y + d * Z = d * (X / d + Y / d + Z) := by field_simp
  rw [e] at h1
  have h2 : h / d ≤ |C| * (X / d + Y / d + Z) := by
    rw [div_le_iff₀ hd]
    linarith
  calc h / d ≤ |C| * (X / d + Y / d + Z) := h2
    _ ≤ |C| * (a * Λ + E * Λ + E * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = |C| * (a + 2 * E) * Λ := by ring

private lemma sum_div_bound_by_card {ι : Type} [Fintype ι] {h : ι → ℝ} {d M : ℝ}
    (hb : ∀ i, h i / d ≤ M) : (∑ i, h i) / d ≤ Fintype.card ι * M := by
  rw [Finset.sum_div]
  calc ∑ i, h i / d ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card ι * M := by simp

theorem hypothesis_bundle_b_main_theorem : hypothesis_bundle_b := by
  intro h_primitive_element h_scaling_control bezout_height_bound_2 cone_ext_bound discriminant_bound_prop 𝒞 g d K C₀ a₀ α
  obtain ⟨c₀, matrix_growth_condition_closure, hc₀, h_primitive_element⟩ := h_primitive_element d
  obtain ⟨h_theta_bound, h_eval_zero_3⟩ := h_scaling_control d 𝒞.θ
  obtain ⟨obtain_pair_2, h_result_22⟩ := h_scaling_control d 𝒞.Φ
  obtain ⟨box_bound_combined, hB⟩ := bezout_height_bound_2 d g 𝒞.Φ
  obtain ⟨_, h_finrank_le_s⟩ := cone_ext_bound 𝒞
  obtain ⟨complex_valued_graded, hD⟩ := discriminant_bound_prop 𝒞 d
  choose global_growth_estimate h_growth_nonneg h_wronskian_vanish using fun f => log_height_aeval_bound_gaussian_theta_transformations (𝒞.W f)
  obtain ⟨E, h_e_eq_zero, energy_eq, e_le_c⟩ : ∃ E : ℝ, 0 ≤ E ∧ K + |complex_valued_graded| ≤ E ∧ C₀ + 1 ≤ E :=
    ⟨|K| + |complex_valued_graded| + |C₀| + 1, by positivity, by linarith [le_abs_self K, abs_nonneg C₀],
      by linarith [le_abs_self C₀, abs_nonneg K, abs_nonneg complex_valued_graded]⟩
  have h_wt_bound : ∀ j, (𝒞.wt j : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := fun j =>
    (Finset.single_le_sum (f := fun j => (𝒞.wt j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have h_sum_ge_one : (1 : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hN : ∀ f, ((𝒞.W f).totalDegree : ℝ) ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := fun f =>
    Finset.single_le_sum (f := fun f => ((𝒞.W f).totalDegree : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ f)
  have valuation_bound_submodule_2 : 0 ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_growth_le_sum : ∀ f, global_growth_estimate f ≤ ∑ f, global_growth_estimate f := fun f =>
    Finset.single_le_sum (f := global_growth_estimate) (fun f _ => h_growth_nonneg f) (Finset.mem_univ f)
  have sum_growth_nonneg : 0 ≤ ∑ f, global_growth_estimate f := Finset.sum_nonneg fun f _ => h_growth_nonneg f
  obtain ⟨e_bound, h_coeff_map, nonneg_2⟩ : ∃ e_bound : ℝ, e_bound = |matrix_growth_condition_closure| * (0 + 2 * E) ∧ 0 ≤ e_bound :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (by linarith)⟩
  obtain ⟨approximable_set_matroid_filtration_valuation, h_span_ideal, subring_nonneg⟩ : ∃ approximable_set_matroid_filtration_valuation : ℝ, approximable_set_matroid_filtration_valuation = |h_theta_bound| * (Fintype.card 𝒞.θ * |C₀| + 2 * E) ∧ 0 ≤ approximable_set_matroid_filtration_valuation :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (by linarith))⟩
  obtain ⟨computable_function_closure_3, h_aeval_eq_3, closure_nonneg⟩ : ∃ computable_function_closure_3 : ℝ, computable_function_closure_3 = (1 + ∑ j, (𝒞.wt j : ℝ)) * approximable_set_matroid_filtration_valuation + |C₀| ∧ 0 ≤ computable_function_closure_3 :=
    ⟨_, rfl, add_nonneg (mul_nonneg (by linarith) subring_nonneg) (abs_nonneg _)⟩
  obtain ⟨idempotent_decomposition_properties, solution_bundle_eq, solution_bundle_nonneg⟩ : ∃ idempotent_decomposition_properties : ℝ, idempotent_decomposition_properties = ∑ f, global_growth_estimate f +
      (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * computable_function_closure_3) ∧ 0 ≤ idempotent_decomposition_properties :=
    ⟨_, rfl, add_nonneg sum_growth_nonneg (mul_nonneg valuation_bound_submodule_2 (mul_nonneg (Nat.cast_nonneg _) closure_nonneg))⟩
  obtain ⟨algebraic_height_bounds_3, hCs, term_tixnex⟩ : ∃ algebraic_height_bounds_3 : ℝ, algebraic_height_bounds_3 = |obtain_pair_2| * (Fintype.card 𝒞.Φ * idempotent_decomposition_properties + 2 * E) ∧ 0 ≤ algebraic_height_bounds_3 :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) solution_bundle_nonneg)
      (by linarith))⟩
  obtain ⟨CA, hCA, h_ca_nonneg⟩ : ∃ CA : ℝ, CA = |box_bound_combined| * (Fintype.card 𝒞.Φ * (algebraic_height_bounds_3 + idempotent_decomposition_properties) + 2 * E) ∧
      0 ≤ CA :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg term_tixnex solution_bundle_nonneg)) (by linarith))⟩
  refine ⟨c₀, e_bound + approximable_set_matroid_filtration_valuation + computable_function_closure_3 + algebraic_height_bounds_3 + CA, hc₀, ?_⟩
  intro L L' _ _ _ _ _ t y D n S cone_satisfaction_2 hvalid _ existence_special_eigenvector hSp _ h_finite_support_3
  obtain ⟨total_coeff_degree, hgen, hrel, -, height_of_finite_family_nonneg, ⟨f₀, hf₀⟩, hdisc⟩ := cone_satisfaction_2
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have left_kernel_of_one_minus_eps : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, normalized_log_height_gaussian_theta_transformations_2 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at existence_special_eigenvector h_finite_support_3 hdisc ⊢
  have one_le_lambda : 1 ≤ Λ := by linarith
  have h_norm_nonzero : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have h_discriminant_bound : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) total_coeff_degree
  have tower_degree_lower_bound : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_finrank_pos_6 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have h_log_disc_nonneg := log_discriminant_nonneg_height_bound_system L
  have h_log_discr_nonneg := log_discriminant_nonneg_height_bound_system L'
  have h_etale_field : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg complex_valued_graded]) h_norm_nonzero)
  have h_intro_71 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right e_le_c h_norm_nonzero
    nlinarith
  have h_log_disc_bound : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' total_coeff_degree t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold normalized_log_height_gaussian_theta_transformations_2
      field_simp
    have h_frobenius_2 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have coroot_commutes_with_other_e : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg tower_degree_lower_bound.le h_norm_nonzero
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ tower_degree_lower_bound).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self complex_valued_graded) P
    have coeff_map_ideal_image := le_mul_of_one_le_right (mul_nonneg (abs_nonneg complex_valued_graded) P) coroot_commutes_with_other_e
    have homogeneous_ideal_membership := mul_le_mul_of_nonneg_right energy_eq (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ h_finrank_pos_6, h_frobenius_2]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have log_sum_bound_2 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact sum_log_primes_subtype_eq_height_absolute_value_bounds_3 S hSp
  have primes_subset : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have h_z_nonneg : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, theta_property, -, h_prime_bound_3, integral_generator⟩ := h_primitive_element L h_discriminant_bound S'
  obtain ⟨θ', h_theta_exists, -, h_theta_prime, h_theta_result⟩ := h_primitive_element L' total_coeff_degree S'
  rw [log_sum_bound_2] at integral_generator h_theta_result
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs height_of_finite_family_nonneg) (congr_fun h a₀)
  obtain ⟨l, h_last_bound, h_l_property_2, h_l_bound_2, hlh⟩ := h_eval_zero_3 L h_discriminant_bound (fun a => D.s * t a) hu S'
  rw [log_sum_bound_2] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using h_l_property_2 a
  set x := 𝒞.cone_eval_map (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, aeval_cone_decomposition, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero h_last_bound hDs)))
  obtain ⟨σ, h_sigma_exists_2, h_sigma_12, h_coeff_degree_3, h_total_coeff_3⟩ := h_result_22 L' total_coeff_degree _ hWx S'
  rw [log_sum_bound_2] at h_total_coeff_3
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [h_sigma_exists_2] using this
  obtain ⟨A, h_a_exists, hAint, h_remaining_9⟩ := hB L' total_coeff_degree _ S' hω h_sigma_12 h_coeff_degree_3
  rw [log_sum_bound_2] at h_remaining_9
  have h_large_prime : logHeight ![(1 : L), l] / finrank ℚ L ≤ approximable_set_matroid_filtration_valuation * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ |C₀| * Λ := fun a => by
      rw [← logHeight_algebraMap_finrank_ratio (L' := L')]
      exact (existence_special_eigenvector (Sum.inl a)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_norm_nonzero)
    have hX := sum_div_bound_by_card hb
    have h := bound_h_over_d_height_absolute_value_bounds_3 tower_degree_lower_bound (Finset.sum_nonneg fun a _ => logHeight_nonneg _) h_log_disc_nonneg
      h_z_nonneg hlh (a := Fintype.card 𝒞.θ * |C₀|) (by linarith) h_etale_field h_intro_71
    rw [h_span_ideal]
    exact h
  have h_log_height_bound_2 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ approximable_set_matroid_filtration_valuation * Λ := by
    rw [logHeight_algebraMap_finrank_ratio]
    exact h_large_prime
  have h_log_height_bound : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ computable_function_closure_3 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.action_2 v * D.lift_to_away_den t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.cone_eval_map, table_data.lift_to_away_den, Cone.action_2, mul_pow, mul_assoc]
    have hw : (𝒞.action_2 v : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := by
      rcases v with a | j
      · simpa [Cone.action_2] using h_sum_ge_one
      · simpa [Cone.action_2] using h_wt_bound j
    have h1 := logHeight_mul_le_add (algebraMap L L' l ^ 𝒞.action_2 v) (D.lift_to_away_den t y v)
    rw [logHeight_pow_eq_mul] at h1
    have h2 := (div_le_iff₀ h_finrank_pos_6).mp (existence_special_eigenvector v)
    have weighted_summable_submodule := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_finrank_pos_6).mp h_log_height_bound_2)
      (Nat.cast_nonneg (𝒞.action_2 v))
    have zmod_two := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg subring_nonneg h_norm_nonzero) h_finrank_pos_6.le)
    have binary_cubic_form := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) h_norm_nonzero)
      h_finrank_pos_6.le
    rw [e, div_le_iff₀ h_finrank_pos_6, h_aeval_eq_3]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ idempotent_decomposition_properties * Λ := fun f => by
    have h := h_wronskian_vanish f L' x
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (computable_function_closure_3 * Λ) * finrank ℚ L' := by
      have := sum_div_bound_by_card (d := (finrank ℚ L' : ℝ)) h_log_height_bound
      rwa [div_le_iff₀ h_finrank_pos_6] at this
    have wronskian_valuation_bounds : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * (computable_function_closure_3 * Λ) * finrank ℚ L') :=
      mul_le_mul (hN f) hs (Finset.sum_nonneg fun v _ => logHeight_nonneg _) valuation_bound_submodule_2
    have G2 : (finrank ℚ L' : ℝ) * global_growth_estimate f ≤ finrank ℚ L' * ((∑ f, global_growth_estimate f) * Λ) :=
      mul_le_mul_of_nonneg_left ((h_growth_le_sum f).trans (le_mul_of_one_le_right sum_growth_nonneg one_le_lambda)) h_finrank_pos_6.le
    rw [div_le_iff₀ h_finrank_pos_6, solution_bundle_eq]
    linarith
  have h_sigma_in_s : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ algebraic_height_bounds_3 * Λ := by
    have hX := sum_div_bound_by_card hW
    have h := bound_h_over_d_height_absolute_value_bounds_3 h_finrank_pos_6 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_log_discr_nonneg
      h_z_nonneg h_total_coeff_3 (a := Fintype.card 𝒞.Φ * idempotent_decomposition_properties) (by linarith) h_log_disc_bound h_intro_71
    rw [hCs]
    exact h
  have trace_decomp_witness : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (algebraic_height_bounds_3 + idempotent_decomposition_properties) * Λ := fun f => by
    have h1 := logHeight_mul_le_add σ (aeval x (𝒞.W f))
    have h2 := h_sigma_in_s
    have h3 := hW f
    rw [div_le_iff₀ h_finrank_pos_6] at h2 h3 ⊢
    linarith
  have analytic_bound : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := sum_div_bound_by_card trace_decomp_witness
    have h := bound_h_over_d_height_absolute_value_bounds_3 h_finrank_pos_6 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_log_discr_nonneg
      h_z_nonneg (h_remaining_9 f) (a := Fintype.card 𝒞.Φ * (algebraic_height_bounds_3 + idempotent_decomposition_properties)) (by linarith) h_log_disc_bound h_intro_71
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ e_bound + approximable_set_matroid_filtration_valuation + computable_function_closure_3 + algebraic_height_bounds_3 + CA → c * Λ ≤ (e_bound + approximable_set_matroid_filtration_valuation + computable_function_closure_3 + algebraic_height_bounds_3 + CA) * Λ :=
    fun hc => mul_le_mul_of_nonneg_right hc h_norm_nonzero
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨h_theta_exists, theta_property, mul_ne_zero h_last_bound hDs, inv_ne_zero h_sigma_exists_2, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => h_prime_bound_3 _ (primes_subset q hq)⟩, ⟨θ', rfl, fun q hq => h_theta_prime _ (primes_subset q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_a_exists, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => integral_element_valuation_bounded_gaussian_theta_transformations w ((hsS a).algebraMap), ?_⟩
    exact valuation_transfer_algebra_map (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (h_l_bound_2 _ (primes_subset q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact integral_element_valuation_bounded_gaussian_theta_transformations w ((h_finrank_le_s L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (primes_subset q hq) w hw
  · intro w hw
    have h_norm_bound_3 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : table_data 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, table_data.omega, table_data.lift_to_away_den, div_inv_eq_mul, mul_comm]
    simp only [h_norm_bound_3]
    exact ⟨fun f => integral_element_valuation_bounded_gaussian_theta_transformations w (h_sigma_12 f), h_coeff_degree_3 _ (primes_subset q hq) w hw⟩
  · have h := bound_h_over_d_height_absolute_value_bounds_3 h_finrank_pos_6 le_rfl h_log_discr_nonneg h_z_nonneg (X := 0) (C := matrix_growth_condition_closure) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ matrix_growth_condition_closure * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_theta_result)
      (by simp) h_log_disc_bound h_intro_71
    rw [← h_coeff_map] at h
    exact h.trans (hle (by linarith))
  · have h := bound_h_over_d_height_absolute_value_bounds_3 tower_degree_lower_bound le_rfl h_log_disc_nonneg h_z_nonneg (X := 0) (C := matrix_growth_condition_closure) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ matrix_growth_condition_closure * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact integral_generator)
      (by simp) h_etale_field h_intro_71
    rw [← h_coeff_map] at h
    exact h.trans (hle (by linarith))
  · show logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact h_large_prime.trans (hle (by linarith))
  · exact fun v => (h_log_height_bound v).trans (hle (by linarith))
  · show logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [logHeight_inv_eq]
    exact h_sigma_in_s.trans (hle (by linarith))
  · exact fun f => (analytic_bound f).trans (hle (by linarith))

end bounded_height_framework.gaussian_theta_transformations
