import Proofs.witt_vector_conjecture

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open scoped ENNReal

private def vertex_weight_fn (p m : ℕ) (θ c : ℝ) (α : Fin (m + 1) → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * base_p_expansion p α / (θ * p ^ m))))

private def boltzmann_weight (p m : ℕ) (θ : ℝ) (S : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(1 * (S : ℝ) / (θ * p ^ m))))

private lemma tsum_prod_eq_tsum_pow {β : Type*} : ∀ (n : ℕ) (f : Fin n → β → ℝ≥0∞),
    ∑' a : Fin n → β, ∏ k, f k (a k) = ∏ k, ∑' b, f k b
  | 0, f => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact tsum_eq_single (Fin.elim0 : Fin 0 → β) fun b hb => absurd (funext fun i => i.elim0) hb
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => β).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_prod_eq_tsum_pow n fun k => f k.succ]

private lemma ncard_as_tsum_indicator {γ : Type*} (D : γ → ℕ) (P : γ → Prop) [DecidablePred P] (S : ℕ)
    (hs : {a | D a = S ∧ P a}.Finite) :
    ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) = ∑' a, if D a = S ∧ P a then 1 else 0 := by
  have hx' : ∀ x ∈ hs.toFinset, D x = S ∧ P x := fun x hx => hs.mem_toFinset.mp hx
  rw [tsum_eq_sum (f := fun a => if D a = S ∧ P a then (1 : ℝ≥0∞) else 0)
      (s := hs.toFinset) fun x hx => if_neg fun h => hx (hs.mem_toFinset.mpr h),
    Set.ncard_eq_toFinset_card _ hs, Finset.sum_ite_of_true hx']
  simp

private lemma component_le_weight {p m : ℕ} (hp : 0 < p) (α : Fin (m + 1) → ℕ) (j : Fin (m + 1)) :
    α j ≤ base_p_expansion p α :=
  calc α j ≤ p ^ (j : ℕ) * α j := Nat.le_mul_of_pos_left _ (pow_pos hp _)
    _ ≤ ∑ i : Fin (m + 1), p ^ (i : ℕ) * α i :=
      Finset.single_le_sum (f := fun i : Fin (m + 1) => p ^ (i : ℕ) * α i)
          (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    _ = base_p_expansion p α := rfl

private lemma polys_eval_finite_preimage (p m N S : ℕ) (hp : 0 < p) :
    {a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S}.Finite := by
  refine (Fintype.piFinset fun _ : Fin N =>
    Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (S + 1)).finite_toSet.subset ?_
  intro a ha
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_range]
  refine Nat.lt_succ_of_le ?_
  calc a k j ≤ base_p_expansion p (a k) := component_le_weight hp _ _
    _ ≤ ∑ k, base_p_expansion p (a k) :=
      Finset.single_le_sum (f := fun k => base_p_expansion p (a k)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
    _ = S := ha

private lemma product_exp_formula_witt_vector_filtration_2 (p m N : ℕ) (θ c : ℝ) (a : Fin N → Fin (m + 1) → ℕ) :
    ∏ k, vertex_weight_fn p m θ c (a k) =
      ENNReal.ofReal (Real.exp (-(c * ((∑ k, base_p_expansion p (a k) : ℕ) : ℝ) / (θ * p ^ m)))) := by
  have h : -(c * ((∑ k, base_p_expansion p (a k) : ℕ) : ℝ) / (θ * p ^ m)) =
      ∑ k, -(c * (base_p_expansion p (a k) : ℝ) / (θ * p ^ m)) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [h, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
    (f := fun k => Real.exp (-(c * (base_p_expansion p (a k) : ℝ) / (θ * p ^ m)))) fun _ _ =>
        (Real.exp_pos _).le]
  rfl

private lemma product_weight_equals_boltzmann (p m N : ℕ) (θ : ℝ) (a : Fin N → Fin (m + 1) → ℕ) :
    ∏ k, vertex_weight_fn p m θ 1 (a k) = boltzmann_weight p m θ (∑ k, base_p_expansion p (a k)) := by
  rw [product_exp_formula_witt_vector_filtration_2, boltzmann_weight]

private lemma sum_card_times_eval_eq_tsum {γ : Type*} (D : γ → ℕ) (P : γ → Prop) [DecidablePred P] (F : γ → ℝ≥0∞)
    (e : ℕ → ℝ≥0∞) (hF : ∀ a, F a = e (D a)) (V : ℕ) (hfin : ∀ S, {a | D a = S ∧ P a}.Finite) :
    ∑ S ∈ Finset.range (V + 1), e S * ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) =
      ∑' a, if D a ≤ V ∧ P a then F a else 0 := by
  calc ∑ S ∈ Finset.range (V + 1), e S * ({a | D a = S ∧ P a}.ncard : ℝ≥0∞) =
        ∑ S ∈ Finset.range (V + 1), ∑' a, if D a = S ∧ P a then F a else 0 :=
        Finset.sum_congr rfl fun S _ => by
          rw [ncard_as_tsum_indicator D P S (hfin S), ← ENNReal.tsum_mul_left]
          refine tsum_congr fun a => ?_
          split_ifs with h
          · rw [mul_one, hF, h.1]
          · rw [mul_zero]
    _ = ∑' a, ∑ S ∈ Finset.range (V + 1), if D a = S ∧ P a then F a else 0 :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ = ∑' a, if D a ≤ V ∧ P a then F a else 0 := tsum_congr fun a => by
        by_cases hP : P a
        · simp only [hP, and_true]
          rw [Finset.sum_ite_eq]
          simp [Finset.mem_range, Nat.lt_succ_iff]
        · simp [hP]

private lemma exp_inequality_split {x n d T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hd : d < n * (1 - x) * T) :
    Real.exp (-(1 * d / T)) ≤ Real.exp (x * (n * (1 - x))) * Real.exp (-((1 + x) * d / T)) := by
  have h : d / T ≤ n * (1 - x) := by
    rw [div_le_iff₀ hT]
    linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : (1 + x) * d / T = d / T + x * (d / T) := by ring
  rw [e, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h hx]

private lemma exp_inequality_convex_split {x s U T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hs : U ≤ s) :
    Real.exp (-(1 * s / T)) ≤ Real.exp (-(x * U / T)) * Real.exp (-((1 - x) * s / T)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : x * U / T ≤ x * s / T := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hx) hT.le
  have e : (1 - x) * s / T = s / T - x * s / T := by ring
  rw [e, one_mul]
  linarith

private lemma exp_bound_by_two_pow {x θ : ℝ} {m b : ℕ} (hx : 0 < x) (hx1 : x ≤ 1 / 16) (hθ : 8 ≤ θ)
    (hb : ((m : ℝ) + 1) * x ^ 2 = 2 * b) :
    Real.exp (x * (((m : ℝ) + 1) * (1 - x))) * (Real.exp (2 * (1 + x) / θ) / (1 + x) ^ (m + 1)) ≤
      2 / 2 ^ b := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x - 5 / 8 * x ^ 2 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  have hyx : y ≤ x := by rw [hy]; nlinarith
  have exp_nilpotent_intertiner : Real.exp y ≤ 1 + x := by
    have h := Real.exp_bound' (n := 3) hy0 (by linarith) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have h2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy0 hyx 2
    have h3 : y ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hy0 hyx 3
    have h4 : x ^ 3 ≤ x ^ 2 / 16 := by nlinarith
    nlinarith [sq_nonneg x]
  have house_pow_le_pow_house : Real.exp (((m : ℝ) + 1) * y) ≤ (1 + x) ^ (m + 1) := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos y).le exp_nilpotent_intertiner _
  have h_theta_2 : 2 * (1 + x) / θ ≤ 17 / 64 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have he1 : Real.exp (2 * (1 + x) / θ) ≤ 2 :=
    calc Real.exp (2 * (1 + x) / θ) ≤ Real.exp (17 / 64) := Real.exp_le_exp.mpr h_theta_2
      _ ≤ 1 / (1 - 17 / 64) := (Real.exp_bound_div_one_sub_of_interval' (by norm_num)
          (by norm_num)).le
      _ ≤ 2 := by norm_num
  have e2_intertwining : (2 : ℝ) ^ b ≤ Real.exp (3 / 4 * b) := by
    rw [mul_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    have := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
    norm_num at this ⊢
    linarith
  have h_ratio_bound_2 : Real.exp (-(3 / 4 * b)) ≤ 1 / 2 ^ b := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) e2_intertwining
  have hsub : x * (((m : ℝ) + 1) * (1 - x)) - ((m : ℝ) + 1) * y = -(3 / 4 * b) := by
    rw [hy]
    linear_combination (-3 / 8 : ℝ) * hb
  calc Real.exp (x * (((m : ℝ) + 1) * (1 - x))) * (Real.exp (2 * (1 + x) / θ) / (1 + x) ^ (m + 1)) =
        Real.exp (2 * (1 + x) / θ) * Real.exp
            (x * (((m : ℝ) + 1) * (1 - x))) / (1 + x) ^ (m + 1) := by
        ring
    _ ≤ Real.exp (2 * (1 + x) / θ) * Real.exp (x * (((m : ℝ) + 1) * (1 - x))) /
        Real.exp (((m : ℝ) + 1) * y) := div_le_div_of_nonneg_left (by positivity)
            (Real.exp_pos _) house_pow_le_pow_house
    _ = Real.exp (2 * (1 + x) / θ) * Real.exp (-(3 / 4 * b)) := by
        rw [mul_div_assoc, ← Real.exp_sub, hsub]
    _ ≤ 2 * (1 / 2 ^ b) := mul_le_mul he1 h_ratio_bound_2 (Real.exp_pos _).le (by norm_num)
    _ = 2 / 2 ^ b := by ring

private lemma n_power_exp_bound {x θ : ℝ} {m b N : ℕ} (hx : 0 < x) (hx1 : x ≤ 1 / 16) (hθ : 8 ≤ θ)
    (hb : ((m : ℝ) + 1) * x ^ 2 = 2 * b) (h_growth_bound_5 : 3 ≤ b) (hN : 1 ≤ N) :
    Real.exp (-(x * (N * ((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ^ N ≤ 1 / 4 := by
  have h1x : 0 < 1 - x := by linarith
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ (1 - x) * Real.exp (x + 16 / 15 * x ^ 2) := by
    have h := Real.add_one_le_exp (x / (1 - x))
    have hq : x / (1 - x) ≤ x + 16 / 15 * x ^ 2 := by
      rw [div_le_iff₀ h1x]
      nlinarith
    have e : (1 - x) * (x / (1 - x) + 1) = 1 := by field_simp; ring
    calc (1 : ℝ) = (1 - x) * (x / (1 - x) + 1) := e.symm
      _ ≤ (1 - x) * Real.exp (x / (1 - x)) := mul_le_mul_of_nonneg_left h h1x.le
      _ ≤ (1 - x) * Real.exp (x + 16 / 15 * x ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) h1x.le
  have hρ : Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1) ≤
      Real.exp (1 / 4) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2)) := by
    rw [div_le_iff₀ (pow_pos h1x _)]
    have house_pow_le_pow_house : 1 ≤ (1 - x) ^ (m + 1) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2)) := by
      rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
      exact one_le_pow₀ house_one_le_one_house_function_and_theta_polynomials
    have he : Real.exp (2 * (1 - x) / θ) ≤ Real.exp (1 / 4) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left house_pow_le_pow_house (Real.exp_pos (1 / 4)).le]
  have hA : Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ≤ 1 / 4 :=
    calc Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
          (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) ≤
          Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
            (Real.exp (1 / 4) * Real.exp (((m : ℝ) + 1) * (x + 16 / 15 * x ^ 2))) :=
          mul_le_mul_of_nonneg_left hρ (Real.exp_pos _).le
      _ = Real.exp (1 / 4 - 28 / 15 * b) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          linear_combination (-14 / 15 : ℝ) * hb
      _ ≤ Real.exp (-5) := by
          apply Real.exp_le_exp.mpr
          have : (3 : ℝ) ≤ b := by exact_mod_cast h_growth_bound_5
          linarith
      _ ≤ 1 / 4 := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 5])
  have h_poly_coeff_nonneg : 0 ≤ Real.exp (-(x * (((m : ℝ) + 1) * (1 + 2 * x)))) *
      (Real.exp (2 * (1 - x) / θ) / (1 - x) ^ (m + 1)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (pow_pos h1x _).le)
  rw [show -(x * (N * ((m : ℝ) + 1) * (1 + 2 * x))) =
      (N : ℝ) * -(x * (((m : ℝ) + 1) * (1 + 2 * x))) by ring,
    Real.exp_nat_mul, ← mul_pow]
  exact (pow_le_of_le_one h_poly_coeff_nonneg (by linarith) (by omega)).trans hA

private lemma finset_sum_distrib_c {ι κ : Type*} (s : Finset κ) (t : Finset ι) (e : κ → ℝ≥0∞) (c : ℝ≥0∞)
    (B : ι → κ → ℝ≥0∞) :
    ∑ S ∈ s, e S * (c * ∑ i ∈ t, B i S) = c * ∑ i ∈ t, ∑ S ∈ s, e S * B i S := by
  calc ∑ S ∈ s, e S * (c * ∑ i ∈ t, B i S) = ∑ S ∈ s, ∑ i ∈ t, c * (e S * B i S) :=
        Finset.sum_congr rfl fun S _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = c * ∑ i ∈ t, ∑ S ∈ s, e S * B i S := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]

private lemma single_component_bound_tsum (p m N : ℕ) (θ c L : ℝ) (K R : ℝ≥0∞) (i : Fin N)
    (hw : ∀ α : Fin (m + 1) → ℕ, (base_p_expansion p α : ℝ) < L → vertex_weight_fn p m θ 1 α ≤
        K * vertex_weight_fn p m θ c α)
    (combined_geometry_hyp : gaussian_sum_partition p m θ c ≤ R * gaussian_sum_partition p m θ 1) :
    ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if (base_p_expansion p (a i) : ℝ) < L then ∏ k, vertex_weight_fn p m θ 1 (a k) else 0) ≤
      K * R * gaussian_sum_partition p m θ 1 ^ N := by
  calc ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if (base_p_expansion p (a i) : ℝ) < L then ∏ k, vertex_weight_fn p m θ 1 (a k) else 0) ≤
      ∑' a : Fin N → Fin (m + 1) → ℕ,
        K * ∏ k, (if k = i then vertex_weight_fn p m θ c else vertex_weight_fn p m θ 1) (a k) :=
        ENNReal.tsum_le_tsum fun a => by
          split_ifs with h
          · calc ∏ k, vertex_weight_fn p m θ 1 (a k) ≤
                ∏ k, ((if k = i then K else 1) *
                  (if k = i then vertex_weight_fn p m θ c else vertex_weight_fn p m θ 1) (a k)) :=
                Finset.prod_le_prod fun k _ => by
                  split_ifs with hk
                  · subst hk
                    exact hw (a k) h
                  · rw [one_mul]
              _ = K * ∏ k, (if k = i then vertex_weight_fn p m θ c else vertex_weight_fn p m θ 1) (a k) := by
                rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i)]
          · simp
    _ = K * ∏ k, ∑' α, (if k = i then vertex_weight_fn p m θ c else vertex_weight_fn p m θ 1) α := by
        rw [ENNReal.tsum_mul_left, tsum_prod_eq_tsum_pow]
    _ ≤ K * ∏ k : Fin N, ((if k = i then R else 1) * gaussian_sum_partition p m θ 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod fun k _ => ?_) (by simp)
        split_ifs
        · exact combined_geometry_hyp
        · rw [one_mul]
          exact le_rfl
    _ = K * R * gaussian_sum_partition p m θ 1 ^ N := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i),
            Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, mul_assoc]

private lemma total_weight_bound_tsum (p m N V : ℕ) (θ c : ℝ) (K R : ℝ≥0∞)
    (hw : ∀ a : Fin N → Fin (m + 1) → ℕ, V < ∑ k, base_p_expansion p (a k) →
      ∏ k, vertex_weight_fn p m θ 1 (a k) ≤ K * ∏ k, vertex_weight_fn p m θ c (a k))
    (combined_geometry_hyp : gaussian_sum_partition p m θ c ≤ R * gaussian_sum_partition p m θ 1) :
    ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if ∑ k, base_p_expansion p (a k) ≤ V ∧ True then 0 else ∏ k, vertex_weight_fn p m θ 1 (a k)) ≤
      K * R ^ N * gaussian_sum_partition p m θ 1 ^ N := by
  calc ∑' a : Fin N → Fin (m + 1) → ℕ,
        (if ∑ k, base_p_expansion p (a k) ≤ V ∧ True then 0 else ∏ k, vertex_weight_fn p m θ 1 (a k)) ≤
      ∑' a : Fin N → Fin (m + 1) → ℕ, K * ∏ k, vertex_weight_fn p m θ c (a k) :=
        ENNReal.tsum_le_tsum fun a => by
          split_ifs with h
          · simp
          · exact hw a (by simpa using h)
    _ = K * gaussian_sum_partition p m θ c ^ N := by
        rw [ENNReal.tsum_mul_left, tsum_prod_eq_tsum_pow N (fun _ => vertex_weight_fn p m θ c), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rfl
    _ ≤ K * (R * gaussian_sum_partition p m θ 1) ^ N := by gcongr
    _ = K * R ^ N * gaussian_sum_partition p m θ 1 ^ N := by rw [mul_pow, mul_assoc]

private lemma fiber_sum_bound_by_K (p m N V : ℕ) (θ L : ℝ) (K : ℝ≥0∞) (hp : 0 < p) (i : Fin N)
    (h_log_cubed_eq_2 : ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (base_p_expansion p (a i) : ℝ) < L then ∏ k, vertex_weight_fn p m θ 1 (a k) else 0) ≤ K) :
    ∑ S ∈ Finset.range (V + 1), boltzmann_weight p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S ∧
            (base_p_expansion p (a i) : ℝ) < L}.ncard : ℝ≥0∞) ≤
      K := by
  have h := sum_card_times_eval_eq_tsum (γ := Fin N → Fin (m + 1) → ℕ) (fun a => ∑ k : Fin N, base_p_expansion p (a k))
    (fun a => (base_p_expansion p (a i) : ℝ) < L) (fun a => ∏ k : Fin N, vertex_weight_fn p m θ 1 (a k))
        (boltzmann_weight p m θ)
    (fun a => product_weight_equals_boltzmann p m N θ a) V fun S =>
        (polys_eval_finite_preimage p m N S hp).subset fun a ha => ha.1
  refine h.trans_le (le_trans (ENNReal.tsum_le_tsum fun a => ?_) h_log_cubed_eq_2)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · simp
  · exact le_rfl

private lemma cardinality_sum_bound (p m N q V : ℕ) (θ L : ℝ) (K : ℝ≥0∞) (hp : 0 < p)
    (hcon : ∀ S ≤ V, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S}.ncard ≤
      q * ∑ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S ∧
        (base_p_expansion p (a i) : ℝ) < L}.ncard)
    (h_log_cubed_eq_2 : ∀ i : Fin N, ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (base_p_expansion p (a i) : ℝ) < L then ∏ k, vertex_weight_fn p m θ 1 (a k) else 0) ≤ K) :
    ∑ S ∈ Finset.range (V + 1), boltzmann_weight p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S ∧ True}.ncard : ℝ≥0∞) ≤
      q * (N * K) := by
  have hF : ∀ a : Fin N → Fin (m + 1) → ℕ, ∏ k, vertex_weight_fn p m θ 1 (a k) =
      boltzmann_weight p m θ (∑ k, base_p_expansion p (a k)) := product_weight_equals_boltzmann p m N θ
  calc ∑ S ∈ Finset.range (V + 1), boltzmann_weight p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S ∧ True}.ncard : ℝ≥0∞) ≤
      ∑ S ∈ Finset.range (V + 1), boltzmann_weight p m θ S * ((q : ℝ≥0∞) * ∑ i : Fin N,
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S ∧
          (base_p_expansion p (a i) : ℝ) < L}.ncard : ℝ≥0∞)) := by
        refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (by simp)
        have h := hcon S (Nat.lt_succ_iff.mp (Finset.mem_range.mp hS))
        simp only [and_true]
        exact_mod_cast h
    _ = q * ∑ i : Fin N, ∑ S ∈ Finset.range (V + 1), boltzmann_weight p m θ S *
        ({a : Fin N → Fin (m + 1) → ℕ | ∑ k, base_p_expansion p (a k) = S ∧
          (base_p_expansion p (a i) : ℝ) < L}.ncard : ℝ≥0∞) := finset_sum_distrib_c _ _ _ _ _
    _ ≤ q * ∑ _i : Fin N, K :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            fiber_sum_bound_by_K p m N V θ L K hp i (h_log_cubed_eq_2 i)) (by simp)
    _ = q * (N * K) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem partition_implies_pigeonhole_digit_sum : partition_bound_implies_pigeonhole_digit_sum := by
  intro hM p N q b X m θ hp hN hb hX hm hθ
  have hp0 : 0 < p := by omega
  have h_has_fderiv_2 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have theta_scaled_eq : (8 : ℝ) ≤ θ := by nlinarith
  have h_siegel_exists : 0 < θ := by linarith
  have valuation_subring_integral_2 : 0 < θ * (p : ℝ) ^ m := mul_pos h_siegel_exists (pow_pos h_has_fderiv_2 m)
  have h_kappa_pow_bound : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have nonzero_on_ball : (X : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hx0 : (0 : ℝ) < 1 / (X : ℝ) := div_pos one_pos (by linarith)
  have hx1 : (1 : ℝ) / (X : ℝ) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h_kappa_pow_bound
  have main_result_assembled_ultrametric_germ_davenport : ((m : ℝ) + 1) * (1 / (X : ℝ)) ^ 2 = 2 * (b : ℝ) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hm
    push_cast at h
    rw [h]
    calc (X : ℝ) ^ 2 * (2 * (b : ℝ)) * (1 / (X : ℝ)) ^ 2 =
          2 * (b : ℝ) * ((X : ℝ) * (1 / (X : ℝ))) ^ 2 := by
          ring
      _ = 2 * (b : ℝ) := by rw [mul_one_div_cancel nonzero_on_ball, one_pow, mul_one]
  have h_growth_bound_5 : 3 ≤ b := by
    have z_sub_x_ne_zero : 8 ≤ 2 ^ b := le_trans (by nlinarith) hb
    by_contra h
    push_neg at h
    interval_cases b <;> norm_num at z_sub_x_ne_zero
  obtain ⟨omega1_relation, m_eq_n_mul_two_t, -⟩ := hM p m θ 1 hp h_siegel_exists one_pos
  have h_in_z_a := (hM p m θ (1 + 1 / (X : ℝ)) hp h_siegel_exists (by linarith)).2.2
  have h_le_submodule := (hM p m θ (1 - 1 / (X : ℝ)) hp h_siegel_exists (by linarith)).2.2
  by_contra hcon
  push_neg at hcon
  set U : ℝ := (N : ℝ) * ((m : ℝ) + 1) * (1 + 2 / (X : ℝ)) * θ * (p : ℝ) ^ m with hU
  set L : ℝ := ((m : ℝ) + 1) * (1 - 1 / (X : ℝ)) * θ * (p : ℝ) ^ m with hL
  have h_bound_24 : 0 ≤ U := by rw [hU]; positivity
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = ⌊U⌋₊ := ⟨_, rfl⟩
  obtain ⟨h_potential, cone_height_bound⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal
      (Real.exp (1 / (X : ℝ) * (((m : ℝ) + 1) * (1 - 1 / (X : ℝ))))) :=
    ⟨_, rfl⟩
  obtain ⟨KU, hKU⟩ : ∃ K : ℝ≥0∞, K = ENNReal.ofReal
      (Real.exp (-(1 / (X : ℝ) * U / (θ * (p : ℝ) ^ m)))) := ⟨_, rfl⟩
  obtain ⟨uniformly_expressible_family, hRA⟩ : ∃ R : ℝ≥0∞,
      R = ENNReal.ofReal (Real.exp (2 * (1 + 1 / (X : ℝ)) / θ) / (1 + 1 / (X : ℝ)) ^ (m + 1)) :=
          ⟨_, rfl⟩
  obtain ⟨group_assignment_family, hRT⟩ : ∃ R : ℝ≥0∞,
      R = ENNReal.ofReal (Real.exp (2 * (1 - 1 / (X : ℝ)) / θ) / (1 - 1 / (X : ℝ)) ^ (m + 1)) :=
          ⟨_, rfl⟩
  rw [← hRA] at h_in_z_a
  rw [← hRT] at h_le_submodule
  have h_log_cubed_eq_2 : ∀ i : Fin N, ∑' a : Fin N → Fin (m + 1) → ℕ,
      (if (base_p_expansion p (a i) : ℝ) < L then ∏ k, vertex_weight_fn p m θ 1 (a k) else 0) ≤
        h_potential * uniformly_expressible_family * gaussian_sum_partition p m θ 1 ^ N := by
    intro i
    refine single_component_bound_tsum p m N θ (1 + 1 / (X : ℝ)) L h_potential uniformly_expressible_family i (fun α h => ?_) h_in_z_a
    rw [cone_height_bound]
    unfold vertex_weight_fn
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (exp_inequality_split hx0.le valuation_subring_integral_2 (lt_of_lt_of_eq h (by rw [hL]; ring)))
  have htail := total_weight_bound_tsum p m N V θ (1 - 1 / (X : ℝ)) KU group_assignment_family (fun a h => by
      have algebra_map_prod : U ≤ ((∑ k, base_p_expansion p (a k) : ℕ) : ℝ) := by
        have h1 := Nat.lt_floor_add_one U
        have h2 : (V : ℝ) + 1 ≤ ((∑ k, base_p_expansion p (a k) : ℕ) : ℝ) := by
          have h3 := Nat.succ_le_of_lt h
          exact_mod_cast h3
        rw [← hV] at h1
        linarith
      rw [product_exp_formula_witt_vector_filtration_2, product_exp_formula_witt_vector_filtration_2, hKU, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (exp_inequality_convex_split hx0.le valuation_subring_integral_2 algebra_map_prod)) h_le_submodule
  have log_bound := cardinality_sum_bound p m N q V θ L (h_potential * uniformly_expressible_family * gaussian_sum_partition p m θ 1 ^ N) hp0
    (fun S hS => hcon S (by rw [hV] at hS; exact (Nat.le_floor_iff h_bound_24).mp hS)) h_log_cubed_eq_2
  have hsplit : gaussian_sum_partition p m θ 1 ^ N ≤ q * (N * (h_potential * uniformly_expressible_family * gaussian_sum_partition p m θ 1 ^ N)) +
      KU * group_assignment_family ^ N * gaussian_sum_partition p m θ 1 ^ N := by
    have h_sum_bound_5 : ∑' a : Fin N → Fin (m + 1) → ℕ, ∏ k, vertex_weight_fn p m θ 1 (a k) =
        gaussian_sum_partition p m θ 1 ^ N := by
      rw [tsum_prod_eq_tsum_pow N (fun _ => vertex_weight_fn p m θ 1), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rfl
    have last_component_2 := sum_card_times_eval_eq_tsum (fun a : Fin N → Fin (m + 1) → ℕ => ∑ k, base_p_expansion p (a k))
        (fun _ => True)
      (fun a => ∏ k, vertex_weight_fn p m θ 1 (a k)) (boltzmann_weight p m θ)
      (product_weight_equals_boltzmann p m N θ) V fun S => (polys_eval_finite_preimage p m N S hp0).subset fun a ha => ha.1
    rw [← h_sum_bound_5]
    calc ∑' a : Fin N → Fin (m + 1) → ℕ, ∏ k, vertex_weight_fn p m θ 1 (a k) =
        ∑' a : Fin N → Fin (m + 1) → ℕ,
          (if ∑ k, base_p_expansion p (a k) ≤ V ∧ True then ∏ k, vertex_weight_fn p m θ 1 (a k) else 0) +
        ∑' a : Fin N → Fin (m + 1) → ℕ,
          (if ∑ k, base_p_expansion p (a k) ≤ V ∧ True then 0 else ∏ k, vertex_weight_fn p m θ 1 (a k)) := by
          rw [← ENNReal.tsum_add]
          exact tsum_congr fun a => by split_ifs <;> simp
      _ ≤ _ := by
          rw [h_sum_bound_5]
          exact add_le_add (last_component_2.symm.le.trans log_bound) htail
  have measure_bound_2 : h_potential * uniformly_expressible_family ≤ ENNReal.ofReal (2 / 2 ^ b) := by
    rw [cone_height_bound, hRA, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (exp_bound_by_two_pow hx0 hx1 theta_scaled_eq main_result_assembled_ultrametric_germ_davenport)
  have hUT : 1 / (X : ℝ) * U / (θ * (p : ℝ) ^ m) =
      1 / (X : ℝ) * (N * ((m : ℝ) + 1) * (1 + 2 * (1 / (X : ℝ)))) := by
    rw [mul_div_assoc]
    congr 1
    rw [div_eq_iff valuation_subring_integral_2.ne', hU]
    ring
  have ku_pow_bound : KU * group_assignment_family ^ N ≤ ENNReal.ofReal (1 / 4) := by
    have h1x : (0 : ℝ) ≤ 1 - 1 / (X : ℝ) := by linarith
    rw [hKU, hRT, ← ENNReal.ofReal_pow (div_nonneg (Real.exp_pos _).le (pow_nonneg h1x _)),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, hUT]
    exact ENNReal.ofReal_le_ofReal (n_power_exp_bound hx0 hx1 theta_scaled_eq main_result_assembled_ultrametric_germ_davenport h_growth_bound_5 hN)
  have h_rat_between : (q : ℝ≥0∞) * N * (h_potential * uniformly_expressible_family) ≤ ENNReal.ofReal (1 / 4) := by
    have z_sub_x_ne_zero : (8 : ℝ) * (q + 1) * N ≤ 2 ^ b := by exact_mod_cast hb
    calc (q : ℝ≥0∞) * N * (h_potential * uniformly_expressible_family) ≤ (q : ℝ≥0∞) * N * ENNReal.ofReal (2 / 2 ^ b) := by gcongr
      _ = ENNReal.ofReal (q * N * (2 / 2 ^ b)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 4) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          have zero_character_bounded_denominator : (0 : ℝ) ≤ q := by positivity
          nlinarith
  have h_deg : (q : ℝ≥0∞) * N * (h_potential * uniformly_expressible_family) + KU * group_assignment_family ^ N < 1 := by
    calc (q : ℝ≥0∞) * N * (h_potential * uniformly_expressible_family) + KU * group_assignment_family ^ N ≤
          ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
          add_le_add h_rat_between ku_pow_bound
      _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  have h_gauss_sum_ne_zero : gaussian_sum_partition p m θ 1 ^ N ≠ 0 := pow_ne_zero _ omega1_relation
  have h_pow_ne_top : gaussian_sum_partition p m θ 1 ^ N ≠ ⊤ := ENNReal.pow_ne_top_iff.2 (.inl m_eq_n_mul_two_t)
  have hlt := ENNReal.mul_lt_mul_right h_gauss_sum_ne_zero h_pow_ne_top h_deg
  have heq : (q : ℝ≥0∞) * (N * (h_potential * uniformly_expressible_family * gaussian_sum_partition p m θ 1 ^ N)) + KU * group_assignment_family ^ N * gaussian_sum_partition p m
      θ 1 ^ N =
      ((q : ℝ≥0∞) * N * (h_potential * uniformly_expressible_family) + KU * group_assignment_family ^ N) * gaussian_sum_partition p m θ 1 ^ N := by ring
  rw [mul_one, mul_comm (gaussian_sum_partition p m θ 1 ^ N), ← heq] at hlt
  exact absurd (lt_of_le_of_lt hsplit hlt) (lt_irrefl _)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
