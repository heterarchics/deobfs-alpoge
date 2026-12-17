import Proofs.bivariate_poly_homogenization
import Mathlib.NumberTheory.Height.NumberField

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D

private lemma abs_val_root_coeff_bound {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {p : F[X]} (hp : p ≠ 0) {y : F} (h : p.eval y = 0) :
    v p.leadingCoeff * max (v y) 1 ≤ 2 * ⨆ k : Fin (p.natDegree + 1), v (p.coeff k) := by
  set n := p.natDegree
  set M := ⨆ k : Fin (n + 1), v (p.coeff k)
  have hM : ∀ k ≤ n, v (p.coeff k) ≤ M := fun k hk =>
    Finite.le_ciSup_of_le (⟨k, by omega⟩ : Fin (n + 1)) le_rfl
  have hlead : v p.leadingCoeff ≤ M := hM n le_rfl
  have h_last_bound : 0 < v p.leadingCoeff := v.pos (leadingCoeff_ne_zero.mpr hp)
  rcases le_or_gt (v y) 1 with hy | hy
  · rw [max_eq_right hy, mul_one]
    linarith
  · rw [max_eq_left hy.le]
    have hsum : p.leadingCoeff * y ^ n = -∑ i ∈ Finset.range n, p.coeff i * y ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ] at h
      rw [Polynomial.leadingCoeff]
      linear_combination h
    set r := v y
    have h1 : v p.leadingCoeff * r ^ n ≤ M * ∑ i ∈ Finset.range n, r ^ i := by
      calc v p.leadingCoeff * r ^ n = v (p.leadingCoeff * y ^ n) := by rw [map_mul, map_pow]
        _ = v (∑ i ∈ Finset.range n, p.coeff i * y ^ i) := by rw [hsum, AbsoluteValue.map_neg]
        _ ≤ ∑ i ∈ Finset.range n, v (p.coeff i * y ^ i) := v.sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, M * r ^ i := by
            gcongr with i hi
            rw [map_mul, map_pow]
            exact mul_le_mul_of_nonneg_right (hM i (by simp at hi; omega)) (by positivity)
        _ = M * ∑ i ∈ Finset.range n, r ^ i := by rw [Finset.mul_sum]
    have hg := geom_sum_mul r n
    have m_pos_x : 0 < M := lt_of_lt_of_le h_last_bound hlead
    have hrn : 0 < r ^ n := by positivity
    have h2 : v p.leadingCoeff * (r - 1) * r ^ n < M * r ^ n := by
      calc v p.leadingCoeff * (r - 1) * r ^ n = v p.leadingCoeff * r ^ n * (r - 1) := by ring
        _ ≤ M * (∑ i ∈ Finset.range n, r ^ i) * (r - 1) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = M * (r ^ n - 1) := by rw [mul_assoc, hg]
        _ < M * r ^ n := by nlinarith
    have h3 : v p.leadingCoeff * (r - 1) < M := lt_of_mul_lt_mul_right h2 hrn.le
    nlinarith

private lemma nonarchimedean_root_coeff_bound {F : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (boolean_component_weight : IsNonarchimedean v) {p : F[X]} (hp : p ≠ 0) {y : F}
    (h : p.eval y = 0) :
    v p.leadingCoeff * max (v y) 1 ≤ ⨆ k : Fin (p.natDegree + 1), v (p.coeff k) := by
  set n := p.natDegree
  set M := ⨆ k : Fin (n + 1), v (p.coeff k)
  have hM : ∀ k ≤ n, v (p.coeff k) ≤ M := fun k hk =>
    Finite.le_ciSup_of_le (⟨k, by omega⟩ : Fin (n + 1)) le_rfl
  have hlead : v p.leadingCoeff ≤ M := hM n le_rfl
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rcases le_or_gt (v y) 1 with hy | hy
  · rw [max_eq_right hy, mul_one]
    exact hlead
  · rw [max_eq_left hy.le]
    have hsum : p.leadingCoeff * y ^ n = -∑ i ∈ Finset.range n, p.coeff i * y ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ] at h
      rw [Polynomial.leadingCoeff]
      linear_combination h
    set r := v y
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := by
      rcases Nat.eq_zero_or_eq_succ_pred n with h0 | h0
      · rw [h0, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, neg_zero] at hsum
        exact absurd hsum hl
      · exact ⟨_, h0⟩
    have kernel_nonzero : (Finset.range n).Nonempty := ⟨0, by simp [hm]⟩
    have h1 : v p.leadingCoeff * (r * r ^ m) ≤ M * r ^ m := by
      calc v p.leadingCoeff * (r * r ^ m) = v (p.leadingCoeff * y ^ n) := by
            rw [map_mul, map_pow, hm, pow_succ, mul_comm (r ^ m) r]
        _ = v (∑ i ∈ Finset.range n, p.coeff i * y ^ i) := by rw [hsum, AbsoluteValue.map_neg]
        _ ≤ (Finset.range n).sup' kernel_nonzero (fun i => v (p.coeff i * y ^ i)) := boolean_component_weight.apply_sum_le_sup kernel_nonzero
        _ ≤ M * r ^ m := by
            refine Finset.sup'_le kernel_nonzero _ fun i hi => ?_
            have hi' : i ≤ m := by simp at hi; omega
            rw [map_mul, map_pow]
            exact mul_le_mul (hM i (by omega)) (pow_le_pow_right₀ hy.le hi') (by positivity)
              (lt_of_lt_of_le (v.pos hl) hlead).le
    have hrm : 0 < r ^ m := by positivity
    have : v p.leadingCoeff * r * r ^ m ≤ M * r ^ m := by rw [mul_assoc]; exact h1
    exact le_of_mul_le_mul_right this hrm

private lemma sup_vec_cy_one {F : Type*} [Field F] (v : AbsoluteValue F ℝ) (c y : F) :
    ⨆ i, v ((c • ![y, 1]) i) = v c * max (v y) 1 := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← Real.mul_iSup_of_nonneg (v.nonneg c)]
  congr 1
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (Finite.le_ciSup_of_le 0 (by simp)) (Finite.le_ciSup_of_le 1 (by simp))

open Height AdmissibleAbsValues in
private lemma root_mul_height_bound {F : Type*} [Field F] [AdmissibleAbsValues F]
    {p : F[X]} (hp : p ≠ 0) {y : F} (h : p.eval y = 0) :
    mulHeight₁ y ≤ 2 ^ totalWeight F * mulHeight (fun k : Fin (p.natDegree + 1) => p.coeff k) := by
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hx : (fun k : Fin (p.natDegree + 1) => p.coeff k) ≠ 0 := fun H => by
    have := congrFun H (Fin.last _)
    simp only [Fin.val_last, Pi.zero_apply] at this
    exact hl this
  have hy : p.leadingCoeff • ![y, 1] ≠ 0 := fun H => by simpa [hl] using congrFun H 1
  rw [mulHeight₁_eq_mulHeight, ← mulHeight_smul_eq_mulHeight _ hl, mulHeight_eq hy, mulHeight_eq hx]
  simp only [sup_vec_cy_one]
  rw [← mul_assoc]
  have gauss_theta_result : (archAbsVal.map fun v : AbsoluteValue F ℝ => v p.leadingCoeff * max (v y) 1).prod ≤
      2 ^ totalWeight F * (archAbsVal.map fun v : AbsoluteValue F ℝ =>
        ⨆ k : Fin (p.natDegree + 1), v (p.coeff k)).prod := by
    have h2 : (2 : ℝ) ^ totalWeight F = (archAbsVal.map fun _ : AbsoluteValue F ℝ =>
        (2 : ℝ)).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate, totalWeight]
    rw [h2, ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity)
      fun v _ => abs_val_root_coeff_bound v hp h
  have hnon : ∏ᶠ v : nonarchAbsVal (K := F), v.val p.leadingCoeff * max (v.val y) 1 ≤
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ k : Fin (p.natDegree + 1), v.val (p.coeff k) :=
    finprod_le_finprod₀ (by fun_prop)
      (fun v => mul_nonneg (v.val.nonneg _) (le_max_of_le_right zero_le_one)) (by fun_prop) fun v =>
      nonarchimedean_root_coeff_bound (isNonarchimedean _ v.prop) hp h
  have h0 : 0 ≤ (archAbsVal.map fun v : AbsoluteValue F ℝ => v p.leadingCoeff * max (v y) 1).prod :=
    Multiset.prod_map_nonneg fun v _ => mul_nonneg (v.nonneg _) (le_max_of_le_right zero_le_one)
  exact mul_le_mul gauss_theta_result hnon (finprod_nonneg fun _ => by positivity) (h0.trans gauss_theta_result)

open Height AdmissibleAbsValues Finset in
private lemma mul_height_tuple_bound {F : Type*} [Field F] [AdmissibleAbsValues F]
    {ι : Type*} [Fintype ι] (x : ι → F) : mulHeight x ≤ ∏ i, mulHeight₁ (x i) := by
  by_cases hx : x = 0
  · rw [hx, mulHeight_zero]
    exact one_le_prod₀ fun i _ => one_le_mulHeight₁ _
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  rw [mulHeight_eq hx]
  simp only [Height.mulHeight₁_eq]
  rw [prod_mul_distrib, ← finprod_prod_comm _ _ (by fun_prop), ← Multiset.prod_map_prod]
  gcongr
  · exact finprod_nonneg fun v => Real.iSup_nonneg fun i => v.val.nonneg _
  · exact Multiset.prod_map_nonneg fun v _ => prod_nonneg fun _ _ => by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg fun i => v.nonneg _)
      fun v _ => ciSup_le fun i => le_prod_max_one (mem_univ i) fun i => v (x i)
  · exact finprod_le_finprod₀ (by fun_prop) (fun v => Real.iSup_nonneg fun i => v.val.nonneg _)
      (by fun_prop) fun v => ciSup_le fun i => le_prod_max_one (mem_univ i) fun i => v.val (x i)

variable {K : Type} [Field K] [NumberField K]

open Height in
theorem root_height_sum_bound {p : K[X]} (hp : p ≠ 0) {y : K} (hy : p.eval y = 0) :
    diophantine_approximation_height_bounds.ht y ≤ ∑ i ∈ p.support, diophantine_approximation_height_bounds.ht (p.coeff i) + Real.log 2 := by
  have hb : mulHeight₁ y ≤ 2 ^ totalWeight K * ∏ k : Fin (p.natDegree + 1),
      mulHeight₁ (p.coeff k) :=
    (root_mul_height_bound hp hy).trans <| mul_le_mul_of_nonneg_left
      (mul_height_tuple_bound fun k : Fin (p.natDegree + 1) => p.coeff k) (by positivity)
  have nonvanishing_log_representation : logHeight₁ y ≤
      totalWeight K * Real.log 2 + ∑ k : Fin (p.natDegree + 1), logHeight₁ (p.coeff k) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    calc Real.log (mulHeight₁ y)
        ≤ Real.log (2 ^ totalWeight K * ∏ k : Fin (p.natDegree + 1), mulHeight₁ (p.coeff k)) :=
          Real.log_le_log (mulHeight₁_pos _) hb
      _ = totalWeight K * Real.log 2 + ∑ k : Fin (p.natDegree + 1), logHeight₁ (p.coeff k) := by
          rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun k _ =>
              mulHeight₁_ne_zero _),
            Real.log_pow, Real.log_prod fun k _ => mulHeight₁_ne_zero _]
          rfl
  have hsum : ∑ k : Fin (p.natDegree + 1), logHeight₁ (p.coeff k) =
      ∑ i ∈ p.support, logHeight₁ (p.coeff i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => logHeight₁ (p.coeff i))]
    refine (Finset.sum_subset (supp_subset_range_natDegree_succ) fun i _ hi => ?_).symm
    rw [notMem_support_iff.mp hi, logHeight₁_zero]
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [totalWeight_eq_finrank K, hsum] at nonvanishing_log_representation
  simp only [diophantine_approximation_height_bounds.ht]
  rw [← Finset.sum_div, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

open Height in
theorem height_nat_plus_inverse_bound (e : ℕ) (t : K) : diophantine_approximation_height_bounds.ht ((e : K) + t⁻¹) ≤
    diophantine_approximation_height_bounds.ht t + Real.log (e + 1) + Real.log 2 := by
  have h1 := logHeight₁_add_le (e : K) t⁻¹
  rw [logHeight₁_inv, totalWeight_eq_finrank K] at h1
  have h2 : logHeight₁ (e : K) ≤ finrank ℚ K * Real.log (e + 1) := by
    have h := logHeight₁_sum_le (K := K) (Finset.range e) fun _ => 1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
      mul_zero, add_zero, totalWeight_eq_finrank K] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · exact Real.log_le_log (by exact_mod_cast he) (by linarith)
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  simp only [diophantine_approximation_height_bounds.ht]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

section Ring
variable {R : Type*} [CommRing R]

private lemma rearrange_additive (G G' : MvPolynomial (Fin 2) R) : mv_to_univariate_eval_height_bound_transcendence (G + G') = mv_to_univariate_eval_height_bound_transcendence G + mv_to_univariate_eval_height_bound_transcendence G' :=
  MvPolynomial.eval₂_add _ _

private lemma rearrange_monomial (d : Fin 2 →₀ ℕ) (c : R) :
    mv_to_univariate_eval_height_bound_transcendence (MvPolynomial.monomial d c) = C (C c * X ^ d 0) * X ^ d 1 := by
  rw [mv_to_univariate_eval_height_bound_transcendence, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
    Fin.prod_univ_two]
  simp only [RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul, map_pow]
  ring

private lemma coeff_swap_bivariate (G : MvPolynomial (Fin 2) R) (j k : ℕ) :
    ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).coeff k = G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  induction G using MvPolynomial.induction_on' with
  | monomial d c =>
    have key : d = Finsupp.single 0 k + Finsupp.single 1 j ↔ k = d 0 ∧ j = d 1 :=
      ⟨fun h => by simp [h], fun ⟨hk, hj⟩ => by ext i; fin_cases i <;> simp [hk, hj]⟩
    rw [rearrange_monomial, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    simp only [key]
    by_cases hj : j = d 1 <;> by_cases hk : k = d 0 <;> simp [hj, hk]
  | add p q hp hq => simp [rearrange_additive, hp, hq]

private lemma rearrange_eval_commutes (G : MvPolynomial (Fin 2) R) (a b : R) :
    ((mv_to_univariate_eval_height_bound_transcendence G).map (evalRingHom a)).eval b = MvPolynomial.eval ![a, b] G := by
  induction G using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [rearrange_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
      Fin.prod_univ_two]
    simp [mul_assoc]
  | add p q hp hq => rw [rearrange_additive, Polynomial.map_add, eval_add, hp, hq, map_add]

private lemma coeff_vanishes_beyond_degree_height_bound_transcendence {G : MvPolynomial (Fin 2) R} {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) {a b : ℕ} (hab : δ < a + b) :
    G.coeff (Finsupp.single 0 a + Finsupp.single 1 b) = 0 := by
  by_contra h
  have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
    Finsupp.sum_single_index rfl] at this
  omega

private lemma rearrange_coeff_eval_finite_sum {G : MvPolynomial (Fin 2) R} {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (j : ℕ) (a : R) :
    ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).eval a =
      ∑ k ∈ Finset.range (δ + 1), G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) * a ^ k := by
  have total_coeff_degree : ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).natDegree < δ + 1 :=
    Nat.lt_succ_of_le <| natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [coeff_swap_bivariate]
      exact coeff_vanishes_beyond_degree_height_bound_transcendence hδ (by omega)
  rw [eval_eq_sum_range' total_coeff_degree]
  simp_rw [coeff_swap_bivariate]

end Ring

open Height in
theorem height_bound_bivariate_root_height_bound_transcendence (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ) (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) (P : Fin 2 → K) (hP : MvPolynomial.eval P G = 0)
    (last_component_2 : (mv_to_univariate_eval_height_bound_transcendence G).map (evalRingHom (P 0)) ≠ 0) (j : Fin 2) :
    diophantine_approximation_height_bounds.ht (P j) ≤ (δ + 2) ^ 4 * (H + 1 + diophantine_approximation_height_bounds.ht (P 0)) := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have height_of_finite_family_nonneg : ∀ z : K, 0 ≤ diophantine_approximation_height_bounds.ht z := fun z => div_nonneg (zero_le_logHeight₁ z) hd.le
  have h_alg_indep_apply : 0 ≤ H := (height_of_finite_family_nonneg _).trans (hH 0)
  set h := diophantine_approximation_height_bounds.ht (P 0) with hh
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := height_of_finite_family_nonneg _
  have hD : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have house_pow_le_pow_house : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := one_le_pow₀ (by linarith)
  fin_cases j
  · change h ≤ _
    nlinarith
  change diophantine_approximation_height_bounds.ht (P 1) ≤ _
  set q := (mv_to_univariate_eval_height_bound_transcendence G).map (evalRingHom (P 0)) with hq
  have neg_j_tau_product : q.eval (P 1) = 0 := by
    rw [hq, rearrange_eval_commutes]
    convert hP
    ext i
    fin_cases i <;> rfl
  have hcoeff : ∀ i, q.coeff i = ∑ k ∈ Finset.range (δ + 1),
      G.coeff (Finsupp.single 0 k + Finsupp.single 1 i) * P 0 ^ k := fun i => by
    rw [hq, coeff_map, coe_evalRingHom, rearrange_coeff_eval_finite_sum hδ]
  have hL : ∀ m, logHeight₁ (G.coeff m) ≤ finrank ℚ K * H := fun m => by
    have := hH m
    rwa [diophantine_approximation_height_bounds.ht, div_le_iff₀ hd, mul_comm] at this
  have hx : logHeight₁ (P 0) = finrank ℚ K * h := by
    rw [hh, diophantine_approximation_height_bounds.ht, mul_div_cancel₀ _ hd.ne']
  have cq_ne_zero : ∀ i, diophantine_approximation_height_bounds.ht (q.coeff i) ≤ Real.log (δ + 1) + (δ + 1) * (H + δ * h) := fun i => by
    have h1 := logHeight₁_sum_le (K := K) (Finset.range (δ + 1))
      fun k => G.coeff (Finsupp.single 0 k + Finsupp.single 1 i) * P 0 ^ k
    have h2 : ∀ k ∈ Finset.range (δ + 1),
        logHeight₁ (G.coeff (Finsupp.single 0 k + Finsupp.single 1 i) * P 0 ^ k) ≤
          finrank ℚ K * (H + δ * h) := fun k hk => by
      have hk' : (k : ℝ) ≤ δ := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc _ ≤ logHeight₁ (G.coeff (Finsupp.single 0 k + Finsupp.single 1 i)) +
              logHeight₁ (P 0 ^ k) := logHeight₁_mul_le _ _
        _ ≤ finrank ℚ K * H + δ * (finrank ℚ K * h) := by
            rw [logHeight₁_pow, hx]
            gcongr
            exact hL _
        _ = finrank ℚ K * (H + δ * h) := by ring
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    rw [totalWeight_eq_finrank K, Finset.card_range] at h1
    rw [hcoeff, diophantine_approximation_height_bounds.ht, div_le_iff₀ hd]
    push_cast at h1 h3 ⊢
    nlinarith
  have hsupp : q.support ⊆ Finset.range (δ + 1) := fun i hi => by
    rw [Finset.mem_range]
    by_contra hi'
    apply mem_support_iff.mp hi
    rw [hcoeff]
    exact Finset.sum_eq_zero fun k _ => by
      rw [coeff_vanishes_beyond_degree_height_bound_transcendence hδ (by omega), zero_mul]
  have bounded_integral_power_and_root := root_height_sum_bound last_component_2 neg_j_tau_product
  have hsum : ∑ i ∈ q.support, diophantine_approximation_height_bounds.ht (q.coeff i) ≤
      (δ + 1) * (Real.log (δ + 1) + (δ + 1) * (H + δ * h)) := by
    calc _ ≤ ∑ i ∈ Finset.range (δ + 1), diophantine_approximation_height_bounds.ht (q.coeff i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsupp fun i _ _ => height_of_finite_family_nonneg _
      _ ≤ ∑ i ∈ Finset.range (δ + 1), (Real.log (δ + 1) + (δ + 1) * (H + δ * h)) :=
          Finset.sum_le_sum fun i _ => cq_ne_zero i
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have nonvanishing_log_representation : Real.log (δ + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < δ + 1 by linarith)
    linarith
  have h_log_nonneg_14 : 0 ≤ Real.log (δ + 1) := Real.log_nonneg (by linarith)
  have linear_le_tower : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have e1 : ((δ : ℝ) + 1) ^ 2 ≤ (δ + 2) ^ 4 := by nlinarith
  have e2 : ((δ : ℝ) + 1) ^ 2 * δ ≤ (δ + 2) ^ 4 := by nlinarith
  have eval_rename_sum_inr_eq_aeval_map : ((δ : ℝ) + 1) * δ + 1 ≤ (δ + 2) ^ 4 := by nlinarith
  calc diophantine_approximation_height_bounds.ht (P 1) ≤ (δ + 1) * (Real.log (δ + 1) + (δ + 1) * (H + δ * h)) + Real.log 2 := by
        linarith
    _ ≤ ((δ + 1) * δ + 1) + (δ + 1) ^ 2 * H + (δ + 1) ^ 2 * δ * h := by nlinarith
    _ ≤ (δ + 2) ^ 4 * 1 + (δ + 2) ^ 4 * H + (δ + 2) ^ 4 * h := by
        gcongr
        · linarith
    _ = (δ + 2) ^ 4 * (H + 1 + h) := by ring

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
