import Mathlib
set_option autoImplicit false

noncomputable section
namespace bounded_ackermann_dependence_framework.entropy_height_bounds
open Height Height.AdmissibleAbsValues MvPolynomial
variable {K κ : Type} [Field K] [Fintype κ] (w : κ → K) (v : AbsoluteValue K ℝ)
def max_valuation : ℝ := ∏ l, max (v (w l)) 1
theorem max_weight_product_ge_one : 1 ≤ max_valuation w v :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => le_max_right _ _
theorem rel_mul_pow_lift {P : MvPolynomial κ ℤ} {α : κ →₀ ℕ} (h : α ∈ P.support) : v (∏ l, w l ^ α l) ≤ max_valuation w v ^ P.totalDegree := by
  rw [map_prod, max_valuation, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l _ => ?_
  rw [map_pow]
  exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans (pow_le_pow_right₀ (le_max_right _ _)
    ((monomial_le_degreeOf l h).trans (degreeOf_le_totalDegree P l)))
theorem valuation_sum_le_card_times_bound {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (h : ∀ i ∈ s, v (f i) ≤ C) : v (∑ i ∈ s, f i) ≤ s.card * C :=
  (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))
theorem bounded_height_via_log_composition (n : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → K) {C : ℝ} (c : 0 ≤ C) (h : ∀ i ∈ s, v (f i) ≤ C) :
    v (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun x => v x ≤ C) (fun a b ha hb => (n a b).trans (max_le ha hb)) (by simpa using c) h
theorem valuation_of_integer_cast (m : ℤ) : v (Int.castRingHom K m) = v (∑ _i ∈ Finset.range m.natAbs, 1) := by
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg <;> simp
theorem eval_fst_map (P : MvPolynomial κ ℤ) :
    v (eval₂ (Int.castRingHom K) w P) ≤ (∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) * max_valuation w v ^ P.totalDegree := by
  rw [eval₂_eq', Nat.cast_sum, Finset.sum_mul]
  refine (v.sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
  rw [map_mul, valuation_of_integer_cast]
  exact mul_le_mul ((valuation_sum_le_card_times_bound v _ _ fun _ _ => (map_one v).le).trans_eq (by simp)) (rel_mul_pow_lift w v hα) (v.nonneg _) (Nat.cast_nonneg _)
theorem eval_snd_map (n : IsNonarchimedean v) (P : MvPolynomial κ ℤ) : v (eval₂ (Int.castRingHom K) w P) ≤ max_valuation w v ^ P.totalDegree := by
  rw [eval₂_eq']
  refine bounded_height_via_log_composition v n _ _ (pow_nonneg (zero_le_one.trans (max_weight_product_ge_one w v)) _) fun α hα => ?_
  rw [map_mul, valuation_of_integer_cast]
  exact (mul_le_of_le_one_left (v.nonneg _) (bounded_height_via_log_composition v n _ _ zero_le_one fun _ _ => (map_one v).le)).trans (rel_mul_pow_lift w v hα)
theorem complex_e_root {p : Polynomial K} {a : K} {N B : ℝ} (ha : p.eval a = 0) (hN : 1 ≤ N) (hB : ∀ i, v (p.coeff i) ≤ B)
    (hs : ∀ (f : ℕ → K) (C : ℝ), 0 ≤ C → (∀ i ∈ Finset.range p.natDegree, v (f i) ≤ C) →
      v (∑ i ∈ Finset.range p.natDegree, f i) ≤ N * C) : v p.leadingCoeff * max (v a) 1 ≤ N * B := by
  have e_base_sequence : 0 ≤ B := (v.nonneg _).trans (hB 0)
  rcases le_total (v a) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact (hB _).trans (le_mul_of_one_le_left e_base_sequence hN)
  rw [max_eq_left h]
  have a0 : 0 < v a := one_pos.trans_le h
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at ha
  have := hs (fun i => p.coeff i * a ^ i * a) (B * v a ^ p.natDegree) (by positivity) fun i hi => by
    rw [mul_assoc, ← pow_succ, map_mul, map_pow]
    exact mul_le_mul (hB i) (pow_le_pow_right₀ h (Finset.mem_range.1 hi)) (by positivity) e_base_sequence
  rw [← Finset.sum_mul, eq_neg_of_add_eq_zero_left ha, map_mul, v.map_neg, map_mul, map_pow] at this
  refine le_of_mul_le_mul_right ?_ (pow_pos a0 p.natDegree)
  rw [Polynomial.leadingCoeff]
  linarith
variable [AdmissibleAbsValues K]
variable (K) in
def finite_support_abs_val_submonoid : Submonoid (AbsoluteValue K ℝ → ℝ) where
  carrier := {f | (Function.mulSupport fun v : nonarchAbsVal (K := K) => f v.1).Finite}
  one_mem' := by simp
  mul_mem' a b := (a.union b).subset (Function.mulSupport_mul _ _)
def probability_x : finite_support_abs_val_submonoid K →* ℝ where
  toFun f := (archAbsVal.map fun v => f.1 v).prod * ∏ᶠ v : nonarchAbsVal (K := K), f.1 v.1
  map_one' := by simp
  map_mul' a b := by
    simp only [Submonoid.coe_mul, Pi.mul_apply]
    rw [finprod_mul_distrib a.2 b.2, Multiset.prod_map_mul]
    ring
theorem product_formula_inequality (f g : finite_support_abs_val_submonoid K) (C : ℝ) (h0 : ∀ v, 0 ≤ f.1 v) (h1 : ∀ v, f.1 v ≤ C * g.1 v) 
    (h2 : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → f.1 v ≤ g.1 v) :
    probability_x f ≤ C ^ totalWeight K * probability_x g := by
  have a := Multiset.prod_map_le_prod_map₀ (s := archAbsVal (K := K)) (fun v => f.1 v) (fun v => C * g.1 v) (fun v _ => h0 v) fun v _ => h1 v
  have b : ∏ᶠ v : nonarchAbsVal (K := K), f.1 v.1 ≤ ∏ᶠ v : nonarchAbsVal (K := K), g.1 v.1 :=
    finprod_le_finprod₀ f.2 (fun v => h0 v.1) g.2 fun v => h2 v.1 (isNonarchimedean v.1 v.2)
  have c := mul_le_mul a b (finprod_nonneg fun v => h0 v.1) ((Multiset.prod_map_nonneg fun v _ => h0 v).trans a)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_assoc] at c
  exact c
def elem_of_nonzero {c : K} (h : c ≠ 0) : finite_support_abs_val_submonoid K := ⟨fun v => v c, hasFiniteMulSupport h⟩
def elem_max_one (x : K) : finite_support_abs_val_submonoid K := ⟨fun v => max (v x) 1, by
  rcases eq_or_ne x 0 with rfl | h
  · simp [finite_support_abs_val_submonoid]
  · exact (elem_of_nonzero h).2.subset fun v a b => a (by simp only [elem_of_nonzero] at b; simp [b])⟩
theorem def_reindex_slice {c : K} (hc : c ≠ 0) (a : K) (e k : ℕ) (h1 : ∀ v : AbsoluteValue K ℝ, v c * max (v a) 1 ≤ 2 ^ k * max_valuation w v ^ e)
    (h2 : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → v c * max (v a) 1 ≤ max_valuation w v ^ e) :
    logHeight₁ a ≤ k * totalWeight K + e * ∑ l, logHeight₁ (w l) := by
  have q : ∀ v, ((∏ l, elem_max_one (w l)) ^ e : finite_support_abs_val_submonoid K).1 v = max_valuation w v ^ e := fun v => by simp [max_valuation, elem_max_one]
  have p : ∀ x : K, probability_x (elem_max_one x) = mulHeight₁ x := fun x => (mulHeight₁_eq x).symm
  have := product_formula_inequality (elem_of_nonzero hc * elem_max_one a) ((∏ l, elem_max_one (w l)) ^ e) (2 ^ k) (fun v => mul_nonneg (v.nonneg c) (zero_le_one.trans (le_max_right _ _)))
    (fun v => q v ▸ h1 v) fun v n => q v ▸ h2 v n
  rw [map_mul, map_pow, map_prod, show probability_x (elem_of_nonzero hc) = 1 from product_formula hc, one_mul] at this
  simp only [p] at this
  have z : ∀ l ∈ Finset.univ, mulHeight₁ (w l) ≠ 0 := fun l _ => (mulHeight₁_pos _).ne'
  have := Real.log_le_log (mulHeight₁_pos a) this
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 z)), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_prod z] at this
  have q_times_H1_times_exp_le_H1_pi : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  simp only [logHeight₁_eq_log_mulHeight₁]
  have : (totalWeight K : ℝ) * (k * Real.log 2) ≤ totalWeight K * (k * 1) := by gcongr
  linarith
end bounded_ackermann_dependence_framework.entropy_height_bounds
