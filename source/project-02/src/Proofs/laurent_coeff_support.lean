import Proofs.seminorm_closure_implications

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds

variable {L : Type} [Field L]

private def coeff_support_bounded (a b : ℤ) (y : LaurentSeries L) : Prop :=
  ∀ n, y.coeff n ≠ 0 → a ≤ n ∧ n ≤ b

private theorem coeff_support_bounded_zero (a b : ℤ) : coeff_support_bounded a b (0 : LaurentSeries L) := fun n hn => by
  simp at hn

private theorem coeff_support_bounded.add {a b : ℤ} {x y : LaurentSeries L} (hx : coeff_support_bounded a b x)
    (hy : coeff_support_bounded a b y) : coeff_support_bounded a b (x + y) := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h : x.coeff n = 0
  · rw [h, zero_add] at hn
    exact hy n hn
  · exact hx n h

private theorem coeff_support_bounded.neg_mem_2 {a b : ℤ} {x : LaurentSeries L} (hx : coeff_support_bounded a b x) :
    coeff_support_bounded a b (-x) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact hx n hn

private theorem coeff_support_bounded.mul {a b c d : ℤ} {x y : LaurentSeries L} (hx : coeff_support_bounded a b x)
    (hy : coeff_support_bounded c d y) : coeff_support_bounded (a + c) (b + d) (x * y) := by
  intro n hn
  obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hn)
  have h1 := hx p hp
  have h2 := hy q hq
  constructor <;> omega

private theorem coeff_support_bounded_finset_sum {α : Type} (s : Finset α) (f : α → LaurentSeries L) {a b : ℤ}
    (h : ∀ i ∈ s, coeff_support_bounded a b (f i)) : coeff_support_bounded a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_support_bounded_zero a b
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem coeff_support_bounded_finset_prod {α : Type} (s : Finset α) (f : α → LaurentSeries L) (a b : α → ℤ)
    (h : ∀ i ∈ s, coeff_support_bounded (a i) (b i) (f i)) :
    coeff_support_bounded (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    rw [Finset.prod_empty, HahnSeries.coeff_one] at hn
    rw [Finset.sum_empty, Finset.sum_empty]
    split_ifs at hn with h0
    · omega
    · exact absurd rfl hn
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem det_coeff_support_bounded {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (LaurentSeries L)) (w : ι → ℕ) (e : ℕ)
    (hA : ∀ i j, coeff_support_bounded ((w j : ℤ) - w i - e) 0 (A i j)) (s : Finset ι) :
    coeff_support_bounded (-((s.card : ℤ) * e)) 0 (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  rw [Matrix.det_apply]
  refine coeff_support_bounded_finset_sum _ _ fun σ _ => ?_
  have hp := coeff_support_bounded_finset_prod Finset.univ
    (fun i : s => A.submatrix (Subtype.val : s → ι) Subtype.val (σ i) i)
    (fun i : s => (w (i : ι) : ℤ) - w (σ i : ι) - e) (fun _ => 0) fun i _ => hA _ _
  have hsum : ∑ i : s, ((w (i : ι) : ℤ) - w (σ i : ι) - e) = -((s.card : ℤ) * e) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp σ (fun i : s => (w (i : ι) : ℤ))]
    simp
  rw [hsum, Finset.sum_const_zero] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> rw [hσ]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact hp.neg_mem_2

private theorem charpoly_coeff_support_bounded {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (LaurentSeries L)) (w : ι → ℕ) (e : ℕ)
    (hA : ∀ i j, coeff_support_bounded ((w j : ℤ) - w i - e) 0 (A i j)) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    coeff_support_bounded (-((k : ℤ) * e)) 0 (A.charpoly.coeff (Fintype.card ι - k)) := by
  rw [Matrix.charpoly_coeff_eq_sum_minors A k hk]
  have hs : coeff_support_bounded (-((k : ℤ) * e)) 0 (∑ s ∈ Finset.univ.powersetCard k,
      (A.submatrix (Subtype.val : s → ι) Subtype.val).det) := by
    refine coeff_support_bounded_finset_sum _ _ fun s hs => ?_
    have := det_coeff_support_bounded A w e hA s
    rwa [(Finset.mem_powersetCard.mp hs).2] at this
  rcases neg_one_pow_eq_or (LaurentSeries L) k with h | h <;> rw [h]
  · rwa [one_mul]
  · rw [neg_one_mul]
    exact hs.neg_mem_2

private theorem coeff_support_bounded.coeff_support_bounded_order {a b : ℤ} {x : LaurentSeries L} (hx : coeff_support_bounded a b x) (h0 : x ≠ 0) :
    a ≤ x.order ∧ x.order ≤ b :=
  hx _ (mt HahnSeries.coeff_order_eq_zero.mp h0)

theorem order_bound_from_weighted_matrix_hahn_series_coefficient_bounds : zero_factorization_log_deriv := by
  intro L ι _ _ m w h e A hm hrel hA
  classical
  have coeff_support_bound : ∀ i j, coeff_support_bounded ((w j : ℤ) - w i - e) 0 (A i j) := fun i j n hn => hA i j n hn
  have det_bound_divisibility : (Matrix.scalar ι h - A).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨m, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hm
      exact hi (congrFun h0 i)
    · funext i
      rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Matrix.scalar_apply,
        Matrix.mulVec_diagonal, hrel i]
      rfl
  have heval : A.charpoly.eval h = 0 := by
    rw [Matrix.eval_charpoly]
    exact det_bound_divisibility
  by_cases hh : h = 0
  · rw [hh, HahnSeries.order_zero]
    positivity
  by_contra hlt
  push Not at hlt
  set N := Fintype.card ι
  set v := h.order with frame_derivative_formula
  set c := fun k => A.charpoly.coeff k
  have total_coeff_degree : A.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim A
  have pow_le_house_pow : c N = 1 := by
    have := (Matrix.charpoly_monic A).coeff_natDegree
    rwa [total_coeff_degree] at this
  have hbound : ∀ k ≤ N, c k ≠ 0 → -(((N - k : ℕ) : ℤ) * e) ≤ (c k).order ∧ (c k).order ≤ 0 :=
    fun k hk h_pair_elim => by
      have := charpoly_coeff_support_bounded A w e coeff_support_bound (N - k) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hk] at this
      exact this.coeff_support_bounded_order h_pair_elim
  have hex : ∃ k, c k ≠ 0 := ⟨N, by rw [pow_le_house_pow]; exact one_ne_zero⟩
  set j := Nat.find hex with hj
  have hcj : c j ≠ 0 := Nat.find_spec hex
  have h_power_eq_3 : j ≤ N := Nat.find_min' hex (by rw [pow_le_house_pow]; exact one_ne_zero)
  have log_height_bound : c j * h ^ j ≠ 0 := mul_ne_zero hcj (pow_ne_zero _ hh)
  have h_j_bound_result : (c j * h ^ j).order = (c j).order + j * v := by
    rw [HahnSeries.order_mul hcj (pow_ne_zero _ hh), HahnSeries.order_pow, nsmul_eq_mul]
  have hsum : ∑ k ∈ Finset.range (N + 1), c k * h ^ k = 0 := by
    rw [← total_coeff_degree, ← Polynomial.eval_eq_sum_range]
    exact heval
  have hcoeff := congrArg (fun y : LaurentSeries L => y.coeff (c j * h ^ j).order) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · exact log_height_bound (HahnSeries.coeff_order_eq_zero.mp hcoeff)
  · intro k hk hkj
    have transition_bound : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases lt_or_gt_of_ne hkj with hlt' | hgt
    · have : c k = 0 := by
        by_contra kernel_nonzero
        exact Nat.find_min hex hlt' kernel_nonzero
      rw [this, zero_mul, HahnSeries.coeff_zero]
    · by_cases h_pair_elim : c k = 0
      · rw [h_pair_elim, zero_mul, HahnSeries.coeff_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul h_pair_elim (pow_ne_zero _ hh), HahnSeries.order_pow, nsmul_eq_mul, h_j_bound_result]
      have h1 := (hbound k transition_bound h_pair_elim).1
      have h2 := (hbound j h_power_eq_3 hcj).2
      have cons_le_sum_pairs : (N : ℤ) * e < v := by exact_mod_cast hlt
      have he : (0 : ℤ) ≤ e := by positivity
      have hkj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hgt
      have h_cast_left : ((N - k : ℕ) : ℤ) = N - k := by push_cast [transition_bound]; ring
      rw [h_cast_left] at h1
      have hv1 : ((j : ℤ) + 1) * v ≤ k * v :=
        mul_le_mul_of_nonneg_right hkj' (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) N) he])
      have val_transform_under_rational_map : (0 : ℤ) ≤ k * e := by positivity
      rw [← frame_derivative_formula]
      linarith
  · intro hj'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h_power_eq_3)) hj'

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
