import Proofs.wronskian_homogenization_setup

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

namespace weighted_degree_bound_root_height_bound_homogenization_3
variable {K : Type} [Field K] {a : ℕ}

theorem zero_2 (n : ℤ) : weighted_degree_bound_root_height_bound_homogenization_3 a n (0 : K[X][X]) := by
  intro i h
  simp at h

theorem mul {n m : ℤ} {u v : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) (boolean_component_weight : weighted_degree_bound_root_height_bound_homogenization_3 a m v) :
    weighted_degree_bound_root_height_bound_homogenization_3 a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2 ≠ 0 →
      ((u.coeff y.1 * v.coeff y.2).natDegree + a * k : ℤ) ≤ n + m := by
    intro y hy hy0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have h1 := hu y.1 (left_ne_zero_of_mul hy0)
    have h2 := boolean_component_weight y.2 (right_ne_zero_of_mul hy0)
    have h3 : ((u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
        (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast natDegree_mul_le
    rw [← hy]
    push_cast
    linarith
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k :=
    Int.toNat_of_nonneg
      (by linarith [key x hx hx0, Int.natCast_nonneg (u.coeff x.1 * v.coeff x.2).natDegree])
  have hle := natDegree_sum_le_of_forall_le (Finset.HasAntidiagonal.antidiagonal k)
    (fun y ↦ u.coeff y.1 * v.coeff y.2) (n := (n + m - a * k).toNat) fun y hy ↦ by
      by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
      · simp [hy0]
      · have := key y hy hy0
        zify
        linarith
  zify at hle
  linarith

theorem add {n : ℤ} {u v : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) (boolean_component_weight : weighted_degree_bound_root_height_bound_homogenization_3 a n v) :
    weighted_degree_bound_root_height_bound_homogenization_3 a n (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact boolean_component_weight i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have h := natDegree_add_le (u.coeff i) (v.coeff i)
  rw [max_def] at h
  split_ifs at h <;> zify at h <;> linarith [hu i h1, boolean_component_weight i h2]

theorem tag_negate {n : ℤ} {u : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) : weighted_degree_bound_root_height_bound_homogenization_3 a n (-u) := by
  intro i hi
  rw [coeff_neg, neg_ne_zero] at hi
  rw [coeff_neg, natDegree_neg]
  exact hu i hi

theorem sub_2 {n : ℤ} {u v : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) (boolean_component_weight : weighted_degree_bound_root_height_bound_homogenization_3 a n v) :
    weighted_degree_bound_root_height_bound_homogenization_3 a n (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add boolean_component_weight.tag_negate

theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) : weighted_degree_bound_root_height_bound_homogenization_3 a m u :=
  fun i hi ↦ (hu i hi).trans h

private theorem derivative_coeff_eq (u : K[X][X]) (i : ℕ) :
    (formal_derivative_x u).coeff i = derivative (u.coeff i) := by
  rw [formal_derivative_x, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem valuation_derivative {n : ℤ} {u : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) :
    weighted_degree_bound_root_height_bound_homogenization_3 a (n - 1) (formal_derivative_x u) := by
  intro i hi
  rw [derivative_coeff_eq] at hi ⊢
  have hd : (u.coeff i).natDegree ≠ 0 := fun hd ↦ hi (derivative_of_natDegree_zero hd)
  have h1 := hu i fun h ↦ hi (by rw [h, derivative_zero])
  have h2 := natDegree_derivative_lt hd
  zify at h2
  linarith

theorem valuation_derivative_shifted {n : ℤ} {u : K[X][X]} (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) :
    weighted_degree_bound_root_height_bound_homogenization_3 a (n - a) (derivative u) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have h1 := hu (i + 1) (left_ne_zero_of_mul hi)
  have h2 : (u.coeff (i + 1) * (i + 1)).natDegree ≤ (u.coeff (i + 1)).natDegree :=
    natDegree_mul_le.trans (by rw [← Nat.cast_succ, natDegree_natCast, add_zero])
  zify at h2
  push_cast at h1
  linarith

theorem valuation_const_mul_iff_valuation_properties_3 {n : ℤ} {h : K[X]} {u : K[X][X]} (hh : h ≠ 0) :
    weighted_degree_bound_root_height_bound_homogenization_3 a (n + h.natDegree) (C h * u) ↔ weighted_degree_bound_root_height_bound_homogenization_3 a n u := by
  refine forall_congr' fun i ↦ ?_
  rw [coeff_C_mul, mul_ne_zero_iff, and_iff_right hh]
  refine imp_congr_right fun hi ↦ ?_
  rw [natDegree_mul hh hi]
  push_cast
  constructor <;> intro <;> linarith

theorem valuation_monomial_valuation_properties_3 (j e : ℕ) : weighted_degree_bound_root_height_bound_homogenization_3 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h
    simp
  · exact absurd rfl hi

private theorem val_div_mod_exists {N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N) G) (k : ℕ) :
    ∀ (n : ℤ) (u : K[X][X]), u.natDegree = k → weighted_degree_bound_root_height_bound_homogenization_3 a n u →
      ∃ f r : K[X][X], weighted_degree_bound_root_height_bound_homogenization_3 a (n - a * N) f ∧ weighted_degree_bound_root_height_bound_homogenization_3 a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, zero_2 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_cast_left : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h_min_spec : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact h_min_spec (degree_eq_bot.mp (le_bot_iff.mp (degree_zero (R := K[X]) ▸ hb)))
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with h_w_def_2
  have hz_2 : weighted_degree_bound_root_height_bound_homogenization_3 a (n - a * N) w := by
    intro i hi
    rw [h_w_def_2, coeff_C_mul_X_pow] at hi ⊢
    split_ifs at hi ⊢ with h
    · subst h
      have := hu k hlc
      rw [Nat.cast_sub h_cast_left]
      linarith
    · exact absurd rfl hi
  have h_weight_sub : weighted_degree_bound_root_height_bound_homogenization_3 a n (u - w * G) := hu.sub_2 (by simpa using hz_2.mul hw)
  by_cases hu' : u - w * G = 0
  · refine ⟨w, 0, hz_2, zero_2 _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]
      exact h_min_spec
    · linear_combination (-1 : K[X][X]) * hu'
  have total_coeff_degree : (w * G).degree = u.degree := by
    rw [hG.degree_mul, h_w_def_2, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_min_spec,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_cast_left]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_w_def_2, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt_left total_coeff_degree.symm hu0 hlead
  obtain ⟨f, r, hf, hr, hrd, he⟩ :=
    ih _ (hk ▸ natDegree_lt_natDegree hu' hlt) n (u - w * G) rfl h_weight_sub
  exact ⟨f + w, r, hf.add hz_2, hr, hrd, by linear_combination he⟩

theorem valuation_mod_div {N : ℕ} {n : ℤ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : weighted_degree_bound_root_height_bound_homogenization_3 a (a * N) G) (hu : weighted_degree_bound_root_height_bound_homogenization_3 a n u) :
    weighted_degree_bound_root_height_bound_homogenization_3 a n (u %ₘ G) ∧ weighted_degree_bound_root_height_bound_homogenization_3 a (n - a * N) (u /ₘ G) := by
  obtain ⟨f, r, hf, hr, hrd, he⟩ := val_div_mod_exists hG hN hw _ n u rfl hu
  obtain ⟨hq, hm⟩ := div_modByMonic_unique f r hG ⟨he, hrd⟩
  rw [hq, hm]
  exact ⟨hr, hf⟩

end weighted_degree_bound_root_height_bound_homogenization_3

theorem valuation_axioms_established : valuation_axioms_root_height_bound_homogenization := fun _ _ _ ↦
  ⟨fun _ _ _ _ ↦ weighted_degree_bound_root_height_bound_homogenization_3.mul, fun _ _ _ hu boolean_component_weight ↦ ⟨hu.add boolean_component_weight, hu.sub_2 boolean_component_weight⟩,
    fun _ _ _ h hu ↦ hu.mono h, fun _ _ hu ↦ hu.valuation_derivative, fun _ _ hu ↦ hu.valuation_derivative_shifted,
    fun _ _ _ _ hG hN hw hu ↦ weighted_degree_bound_root_height_bound_homogenization_3.valuation_mod_div hG hN hw hu,
    fun _ _ _ hh ↦ weighted_degree_bound_root_height_bound_homogenization_3.valuation_const_mul_iff_valuation_properties_3 hh, fun j e ↦ weighted_degree_bound_root_height_bound_homogenization_3.valuation_monomial_valuation_properties_3 j e⟩

end multivariate_polynomial_homogeneous.heights_valuations_kahler
