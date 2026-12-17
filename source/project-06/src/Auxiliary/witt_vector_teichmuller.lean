module
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : step_function_structure_entropy_decomposition_determinant S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

namespace witt_verschiebung_teichmuller

def witt_vector_iterated_verschiebung (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] (i : ℕ) (x : S) : WittVector p S :=
  (⇑(WittVector.verschiebung (p := p) (R := S)))^[i] (WittVector.teichmuller p x)

theorem witt_vector_iterated_verschiebung_coeff (i : ℕ) (x : S) (j : ℕ) : (witt_vector_iterated_verschiebung p i x).coeff j = if j = i then x else 0 := by
  unfold witt_vector_iterated_verschiebung
  rcases lt_trichotomy j i with h | h | h
  · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, if_neg h.ne]
  · subst h
    have := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) j 0
    rw [zero_add] at this
    rw [this, if_pos rfl, WittVector.teichmuller_coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, j = (k + 1) + i := ⟨j - i - 1, by omega⟩
    rw [WittVector.iterate_verschiebung_coeff, if_neg (by omega)]
    exact WittVector.teichmuller_coeff_pos (p := p) x (k + 1) (Nat.succ_pos k)

theorem witt_vector_partial_sum_truncation (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, witt_vector_iterated_verschiebung p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hd : ∀ n, (∑ i ∈ Finset.range k, witt_vector_iterated_verschiebung p i (a.coeff i)).coeff n = 0 ∨
        (witt_vector_iterated_verschiebung p k (a.coeff k)).coeff n = 0 := by
      intro n
      rw [ih, witt_vector_iterated_verschiebung_coeff]
      by_cases hn : n < k
      · right; rw [if_neg (by omega)]
      · left; rw [if_neg hn]
    rw [Finset.sum_range_succ, WittVector.coeff_add_of_disjoint (h := hd), ih, witt_vector_iterated_verschiebung_coeff]
    rcases lt_trichotomy j k with h | h | h
    · rw [if_pos h, if_neg (by omega), if_pos (by omega), add_zero]
    · subst h; rw [if_neg (by omega), if_pos rfl, if_pos (by omega), zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem witt_vector_truncate_as_partial_sum (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), witt_vector_iterated_verschiebung p i (a.coeff i)) := by
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, witt_vector_partial_sum_truncation, if_pos i.isLt]

theorem frobenius_iterate_teichmuller_witt_verschiebung_teichmuller_2 [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, ← pow_mul, pow_succ]

theorem teichmuller_mul_commute [CharP S p] (i l : ℕ) (u w : S) :
    witt_vector_iterated_verschiebung p i u * witt_vector_iterated_verschiebung p l w = witt_vector_iterated_verschiebung p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold witt_vector_iterated_verschiebung
  rw [WittVector.iterate_verschiebung_mul, frobenius_iterate_teichmuller_witt_verschiebung_teichmuller_2, frobenius_iterate_teichmuller_witt_verschiebung_teichmuller_2, map_mul]

theorem teichmuller_satisfies_bound {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : coeff_in_filter_shifted Φ γ m (witt_vector_iterated_verschiebung p i x) := by
  intro j _
  rw [witt_vector_iterated_verschiebung_coeff]
  split_ifs with h
  · subst h; exact hx
  · exact zero_mem _

theorem bound_truncate_congruence (ha : coeff_in_filter_shifted Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : coeff_in_filter_shifted Φ γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]; exact ha j hj

def Z (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

theorem Z.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : Z i x) (hy : Z l y) :
    Z (i + l) (x * y) := by
  intro j hj
  have ex := WittVector.eq_iterate_verschiebung hx
  have eval_mv_poly_map := WittVector.eq_iterate_verschiebung hy
  rw [ex, eval_mv_poly_map, WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

theorem teichmuller_pow_frobenius_minus_one_vanishes [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : Z (k + 1) (a ^ p ^ k - 1) := by
  have hc : ∀ r : ℕ, WittVector.constantCoeff (a ^ r) = 1 := fun r => by
    rw [map_pow, show WittVector.constantCoeff a = 1 from h, one_pow]
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    show WittVector.constantCoeff (a ^ p ^ 0 - 1) = 0
    rw [map_sub, hc, map_one, sub_self]
  | succ k ih =>
    have hg : Z 1 (∑ r ∈ Finset.range p, (a ^ p ^ k) ^ r) := by
      intro j hj
      obtain rfl : j = 0 := by omega
      show WittVector.constantCoeff _ = 0
      rw [map_sum]
      simp_rw [← pow_mul, hc]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
    have := Z.mul ih hg
    rw [mul_geom_sum, ← pow_mul, ← pow_succ] at this
    exact this

end witt_verschiebung_teichmuller

theorem coeff_in_filter_scaled.toR (hm : Monotone Φ.F) (ha : coeff_in_filter_scaled Φ γ m a) : coeff_in_filter_shifted Φ γ m a := fun j hj =>
  hm (by
    rw [add_mul]
    have : (0 : ℤ) ≤ (j : ℤ) * (p : ℤ) ^ j := by positivity
    linarith) (ha j hj)
theorem coeff_in_filter_shifted.toI (hm : Monotone Φ.F) (ha : coeff_in_filter_shifted Φ γ m a) : coeff_in_filter_scaled Φ (γ + m) m a := fun j hj =>
  hm (mul_le_mul_of_nonneg_right (by
    have : (j : ℤ) ≤ m := by exact_mod_cast hj
    linarith) (by positivity)) (ha j hj)
theorem coeff_in_filter_shifted.add (hm : Monotone Φ.F) (ha : coeff_in_filter_shifted Φ γ m a) (hb : coeff_in_filter_shifted Φ γ m b) : coeff_in_filter_shifted Φ γ m (a + b) := by
  intro j hj
  have key : ∀ {c : WittVector p S}, coeff_in_filter_shifted Φ γ m c → coeff_in_filter_scaled Φ (γ + j) j c := fun hc i hi =>
    hm (mul_le_mul_of_nonneg_right (by
      have : (i : ℤ) ≤ j := by exact_mod_cast hi
      linarith) (by positivity)) (hc i (hi.trans hj))
  exact (coeff_in_filter_scaled.add (key ha) (key hb)) j le_rfl
theorem coeff_in_filter_shifted.eval_finset_sum_valuation_height_bounds_5 (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, coeff_in_filter_shifted Φ γ m (c i)) : coeff_in_filter_shifted Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro j _; rw [Finset.sum_empty, WittVector.zero_coeff]; exact zero_mem _
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact coeff_in_filter_shifted.add hm (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem coeff_in_filter_shifted.mul [CharP S p] (hm : Monotone Φ.F) (ha : coeff_in_filter_shifted Φ γ m a) (hb : coeff_in_filter_shifted Φ δ m b) :
    coeff_in_filter_shifted Φ (γ + δ) m (a * b) := by
  refine witt_verschiebung_teichmuller.bound_truncate_congruence (a := (∑ i ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine coeff_in_filter_shifted.eval_finset_sum_valuation_height_bounds_5 hm fun i hi => coeff_in_filter_shifted.eval_finset_sum_valuation_height_bounds_5 hm fun l hl => ?_
    rw [witt_verschiebung_teichmuller.teichmuller_mul_commute]
    apply witt_verschiebung_teichmuller.teichmuller_satisfies_bound
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast; ring
  · rw [map_mul, map_mul, ← witt_verschiebung_teichmuller.witt_vector_truncate_as_partial_sum, ← witt_verschiebung_teichmuller.witt_vector_truncate_as_partial_sum]
theorem coeff_in_filter_shifted.pow [CharP S p] (hm : Monotone Φ.F) (ha : coeff_in_filter_shifted Φ 0 m a) (r : ℕ) : coeff_in_filter_shifted Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact coeff_in_filter_scaled.toR hm coeff_in_filter_scaled.one_2
  | succ r ih => rw [pow_succ]; simpa using coeff_in_filter_shifted.mul hm ih ha
theorem coeff_in_filter_shifted.base_tag_true [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, coeff_in_filter_shifted Φ γ m (z i)) (i : Fin n) :
    coeff_in_filter_shifted Φ γ m (base_tag_true B z i) := by
  simp only [valuation_weight_filtration.base_tag_true, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact coeff_in_filter_shifted.eval_finset_sum_valuation_height_bounds_5 hm fun j _ => by simpa using coeff_in_filter_shifted.mul hm ((coeff_in_filter_scaled.card_le_pow_self hk (B i j)).toR hm) (hz j)
theorem unit_witt_vector_frobenius_truncation [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := witt_verschiebung_teichmuller.teichmuller_pow_frobenius_minus_one_vanishes h m
  have : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, hz i i.isLt, TruncatedWittVector.coeff_zero]
  rwa [map_sub, map_one, sub_eq_zero] at this

end valuation_weight_filtration
