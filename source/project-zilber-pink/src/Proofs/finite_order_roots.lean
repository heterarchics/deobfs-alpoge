import Proofs.mv_power_series_system

namespace multivariable_power_series_bounds

open MvPolynomial

variable {K : Type} [CommRing K] {m n : ℕ} {z w : K}

theorem is_sum_of_finite_order_roots.mono (h : is_sum_of_finite_order_roots m z) (hmn : m ≤ n) : is_sum_of_finite_order_roots n z := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hmn, h2, h3⟩

theorem is_sum_of_finite_order_roots.integrable_zero_2 : is_sum_of_finite_order_roots n (0 : K) := by
  exact ⟨0, by simp, by simp, by simp⟩

theorem is_sum_of_finite_order_roots.is_of_fin_order_one (h : IsOfFinOrder z) : is_sum_of_finite_order_roots 1 z := by
  exact ⟨{z}, by simp, by simpa using h, by simp⟩

theorem is_sum_of_finite_order_roots.val_int_int_cast (k : ℤ) : is_sum_of_finite_order_roots k.natAbs (k : K) := by
  have hneg : IsOfFinOrder (-1 : K) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by ring⟩
  obtain ⟨a, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨Multiset.replicate a 1, by simp,
      fun ζ hζ => Multiset.eq_of_mem_replicate hζ ▸ IsOfFinOrder.one, by simp⟩
  · exact ⟨Multiset.replicate a (-1), by simp,
      fun ζ hζ => Multiset.eq_of_mem_replicate hζ ▸ hneg, by simp⟩

theorem is_sum_of_finite_order_roots.add (hz : is_sum_of_finite_order_roots m z) (hw : is_sum_of_finite_order_roots n w) : is_sum_of_finite_order_roots (m + n) (z + w) := by
  obtain ⟨l, h1, h2, h3⟩ := hz
  obtain ⟨l', h_coeff_eq_15, h2', h_g3_fixed⟩ := hw
  refine ⟨l + l', by simpa using Nat.add_le_add h1 h_coeff_eq_15, fun ζ hζ => ?_, by simp [h3, h_g3_fixed]⟩
  rcases Multiset.mem_add.1 hζ with h | h
  exacts [h2 ζ h, h2' ζ h]

theorem is_sum_of_finite_order_roots.mul (hz : is_sum_of_finite_order_roots m z) (hw : is_sum_of_finite_order_roots n w) : is_sum_of_finite_order_roots (m * n) (z * w) := by
  obtain ⟨l, h1, h2, rfl⟩ := hz
  obtain ⟨l', h_coeff_eq_15, h2', rfl⟩ := hw
  refine ⟨l.bind fun x => l'.map fun y => x * y, ?_, fun ζ hζ => ?_, ?_⟩
  · simpa [Multiset.card_bind] using Nat.mul_le_mul h1 h_coeff_eq_15
  · obtain ⟨x, hx, hζ⟩ := Multiset.mem_bind.1 hζ
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hζ
    exact (h2 x hx).mul (h2' y hy)
  · rw [Multiset.sum_bind]
    simp only [Multiset.sum_map_mul_left (f := fun y : K => y), Multiset.map_id']
    rw [Multiset.sum_map_mul_right (f := fun y : K => y), Multiset.map_id']

theorem is_sum_of_finite_order_roots.neg_2 (hz : is_sum_of_finite_order_roots m z) : is_sum_of_finite_order_roots m (-z) := by
  have hneg : IsOfFinOrder (-1 : K) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by ring⟩
  simpa using (is_sum_of_finite_order_roots.is_of_fin_order_one hneg).mul hz

theorem is_sum_of_finite_order_roots.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {s : Finset ι} {z : ι → K} (h : ∀ i ∈ s, is_sum_of_finite_order_roots n (z i)) :
    is_sum_of_finite_order_roots (s.card * n) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using is_sum_of_finite_order_roots.integrable_zero_2
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm _ n]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem is_sum_of_finite_order_roots.divisibility_absolute_value_bound {K : Type} [Field K] {z : K} (h : is_sum_of_finite_order_roots n z) (v : AbsoluteValue K ℝ) :
    v z ≤ n ∧ (IsNonarchimedean v → v z ≤ 1) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  have house_one_le_one_house_function_and_theta_polynomials : ∀ ζ ∈ l, v ζ = 1 := fun ζ hζ => by
    obtain ⟨k, hk, h_pow_eq_one⟩ := isOfFinOrder_iff_pow_eq_one.1 (h2 ζ hζ)
    have : v ζ ^ k = 1 := by rw [← map_pow, h_pow_eq_one, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg ζ) hk.ne').1 this
  have key : v l.sum ≤ l.card ∧ (IsNonarchimedean v → v l.sum ≤ 1) := by
    clear h1 h2
    induction l using Multiset.induction_on with
    | empty => simp
    | cons x l ih =>
      obtain ⟨ih1, ih2⟩ := ih fun ζ hζ => house_one_le_one_house_function_and_theta_polynomials ζ (Multiset.mem_cons_of_mem hζ)
      have hx := house_one_le_one_house_function_and_theta_polynomials x (Multiset.mem_cons_self x l)
      rw [Multiset.sum_cons, Multiset.card_cons]
      refine ⟨?_, fun boolean_component_weight => (boolean_component_weight x l.sum).trans (max_le hx.le (ih2 boolean_component_weight))⟩
      have := v.add_le x l.sum
      push_cast
      linarith
  exact ⟨key.1.trans (by exact_mod_cast h1), key.2⟩

variable {σ : Type} [Fintype σ] {A B : ℕ}

private theorem antidiagonal_card_bound [DecidableEq σ] (d : σ →₀ ℕ) :
    (Finset.HasAntidiagonal.antidiagonal d).card ≤ (d.degree + 2) ^ Fintype.card σ := by
  have h : (Finset.HasAntidiagonal.antidiagonal d).card ≤
      (Fintype.piFinset fun _ : σ => Finset.range (d.degree + 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⇑p.1) (fun p hp => ?_) fun p hp q hq hpq => ?_
    · have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_)
      have h1 : p.1 j + p.2 j = d j := by rw [← hp', Finsupp.add_apply]
      have h2 : d j ≤ d.degree := Finsupp.le_degree j d
      show p.1 j < d.degree + 2
      omega
    · have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have hq' : q.1 + q.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h1 : p.1 = q.1 := DFunLike.coe_injective hpq
      exact Prod.ext h1 (add_left_cancel (a := q.1) (by rw [hq', ← h1, hp']))
  simpa using h

theorem mv_power_series_product_divisibility {a b : MvPowerSeries σ ℂ}
    (ha : ∀ d, is_sum_of_finite_order_roots ((d.degree + 2) ^ A) (MvPowerSeries.coeff d a))
    (hb : ∀ d, is_sum_of_finite_order_roots ((d.degree + 2) ^ B) (MvPowerSeries.coeff d b)) (d : σ →₀ ℕ) :
    is_sum_of_finite_order_roots ((d.degree + 2) ^ (A + B + Fintype.card σ)) (MvPowerSeries.coeff d (a * b)) := by
  classical
  rw [MvPowerSeries.coeff_mul]
  have log_height_bound_2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal d, is_sum_of_finite_order_roots ((d.degree + 2) ^ (A + B))
      (MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff p.2 b) := fun p hp => by
    have hd : p.1.degree + p.2.degree = d.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    refine ((ha p.1).mul (hb p.2)).mono ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  refine (is_sum_of_finite_order_roots.height_sum_le_bounded_arithmetic_instances_3 log_height_bound_2).mono ?_
  rw [pow_add _ (A + B), mul_comm]
  exact Nat.mul_le_mul_left _ (antidiagonal_card_bound d)

theorem mv_power_series_aeval_divisibility {ι : Type} {a : ι → MvPowerSeries σ ℂ}
    (ha : ∀ i d, is_sum_of_finite_order_roots ((d.degree + 2) ^ B) (MvPowerSeries.coeff d (a i))) (e : ι →₀ ℕ) (d : σ →₀ ℕ) :
    is_sum_of_finite_order_roots ((d.degree + 2) ^ (e.degree * (B + Fintype.card σ)))
      (MvPowerSeries.coeff d (aeval a (monomial e (1 : ℂ)))) := by
  classical
  induction hk : e.degree generalizing e d with
  | zero =>
    obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).1 hk
    have h1 : aeval a (monomial (0 : ι →₀ ℕ) (1 : ℂ)) = 1 := map_one _
    rw [h1, MvPowerSeries.coeff_one, zero_mul, pow_zero]
    split_ifs
    exacts [is_sum_of_finite_order_roots.is_of_fin_order_one IsOfFinOrder.one, is_sum_of_finite_order_roots.integrable_zero_2]
  | succ k ih =>
    have he : e ≠ 0 := by
      rintro rfl
      simp at hk
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 he
    have hle : Finsupp.single i 1 ≤ e :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    obtain ⟨e', rfl⟩ := exists_add_of_le hle
    have hk' : e'.degree = k := by
      rw [map_add, Finsupp.degree_single] at hk
      omega
    have h1 : aeval a (monomial (Finsupp.single i 1 + e') (1 : ℂ)) = a i * aeval a (monomial e' (1 : ℂ)) := by
      rw [monomial_single_add, map_mul, pow_one, aeval_X]
    rw [h1]
    refine (mv_power_series_product_divisibility (ha i) (fun d => ih e' d hk') d).mono (le_of_eq ?_)
    congr 1
    ring

end multivariable_power_series_bounds
