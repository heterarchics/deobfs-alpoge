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

theorem witt_vector_v_coeff (i : ℕ) (x : S) (j : ℕ) : (witt_vector_iterated_verschiebung p i x).coeff j = if j = i then x else 0 := by
  unfold witt_vector_iterated_verschiebung
  rcases lt_trichotomy j i with h | h | h
  · rw [if_neg h.ne]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ h
  · rw [if_pos h, h]
    have e := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) i 0
    rwa [zero_add, WittVector.teichmuller_coeff_zero] at e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [if_neg (by omega), show i + k + 1 = k + 1 + i by omega,
      WittVector.iterate_verschiebung_coeff, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]
theorem witt_partial_sum_coeff (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, witt_vector_iterated_verschiebung p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  rw [WittVector.sum_coeff_eq_coeff_sum]
  · simp [witt_vector_v_coeff, Finset.mem_range]
  · refine fun n => ⟨?_⟩
    rintro ⟨r, -, hr⟩ ⟨s, -, hs⟩
    rw [witt_vector_v_coeff] at hr hs
    split_ifs at hr hs <;> simp_all
theorem witt_truncate_as_partial_sum (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), witt_vector_iterated_verschiebung p i (a.coeff i)) :=
  witt_truncate_eq_iff.2 fun j hj => by rw [witt_partial_sum_coeff, if_pos (by omega)]
theorem frobenius_iterate_teichmuller_witt_verschiebung_teichmuller_3 [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  refine WittVector.ext fun k => ?_
  rcases k with _ | k <;> simp [WittVector.iterate_frobenius_coeff,
    WittVector.teichmuller_coeff_pos, (Fact.out : p.Prime).ne_zero, -map_pow]
theorem frobenius_twist_mul [CharP S p] (i l : ℕ) (u w : S) :
    witt_vector_iterated_verschiebung p i u * witt_vector_iterated_verschiebung p l w = witt_vector_iterated_verschiebung p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold witt_vector_iterated_verschiebung
  rw [WittVector.iterate_verschiebung_mul, frobenius_iterate_teichmuller_witt_verschiebung_teichmuller_3, frobenius_iterate_teichmuller_witt_verschiebung_teichmuller_3, ← map_mul]
theorem mem_F_implies_congruence {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : coeff_in_filter_shifted Φ γ m (witt_vector_iterated_verschiebung p i x) := by
  intro j _
  rw [witt_vector_v_coeff]
  split_ifs with h
  · rw [h]; exact hx
  · exact zero_mem _
theorem congruence_truncate_eq (ha : coeff_in_filter_shifted Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : coeff_in_filter_shifted Φ γ m b := by
  intro j hj
  rw [← witt_truncate_eq_iff.1 h j hj]
  exact ha j hj
def Z (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

private theorem Z.Z_mul_right {n : ℕ} {x : WittVector p S} (hx : Z n x) (y : WittVector p S) :
    Z n (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

theorem Z.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : Z i x) (hy : Z l y) :
    Z (i + l) (x * y) := by
  intro j hj
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj
theorem Z_frobenius_pow_minus_one [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : Z (k + 1) (a ^ p ^ k - 1) := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [← WittVector.constantCoeff_apply, map_sub, map_pow, map_one,
      WittVector.constantCoeff_apply, h, one_pow, sub_self]
  | succ k ih =>
    rw [pow_succ p k, pow_mul]
    generalize a ^ p ^ k = b at ih ⊢
    have hp : Z 1 (p : WittVector p S) := fun j hj => by
      obtain rfl : j = 0 := by omega
      exact WittVector.coeff_p_zero p S
    have e : b ^ p - 1 = (b - 1) * ∑ i ∈ Finset.range p, (b ^ i - 1) + (b - 1) * p := by
      rw [Finset.sum_sub_distrib, ← mul_geom_sum b p]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [e]
    refine (matroid_isomorphism.coeff_add_trunc (j := k + 1 + 1) ?_ (ih.mul hp)).1
    exact fun j hj => ih.mul (Finset.sum_induction (fun i => b ^ i - 1) (Z (k + 1))
      (fun _ _ x y => (matroid_isomorphism.coeff_add_trunc x y).1) (fun _ _ => by simp)
      fun i _ => by simpa only [mul_geom_sum] using ih.Z_mul_right (∑ j ∈ Finset.range i, b ^ j))
      j (by omega)
end witt_verschiebung_teichmuller

theorem coeff_in_filter_scaled.toR (hm : Monotone Φ.F) (ha : coeff_in_filter_scaled Φ γ m a) : coeff_in_filter_shifted Φ γ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)
theorem coeff_in_filter_shifted.toI (hm : Monotone Φ.F) (ha : coeff_in_filter_shifted Φ γ m a) : coeff_in_filter_scaled Φ (γ + m) m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha j hj)

private theorem coeff_in_filter_shifted.predicate_monotone_in_radius_v2 (hm : Monotone Φ.F) (ha : coeff_in_filter_shifted Φ γ m a) {j : ℕ} (hj : j ≤ m) :
    coeff_in_filter_scaled Φ (γ + j) j a :=
  fun i hi => hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (ha i (hi.trans hj))

theorem coeff_in_filter_shifted.add (hm : Monotone Φ.F) (ha : coeff_in_filter_shifted Φ γ m a) (hb : coeff_in_filter_shifted Φ γ m b) : coeff_in_filter_shifted Φ γ m (a + b) :=
  fun j hj => (coeff_in_filter_scaled.add (coeff_in_filter_shifted.predicate_monotone_in_radius_v2 hm ha hj) (coeff_in_filter_shifted.predicate_monotone_in_radius_v2 hm hb hj)) j le_rfl
theorem coeff_in_filter_shifted.height_sum_le_bounded_arithmetic_instances_3 (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, coeff_in_filter_shifted Φ γ m (c i)) : coeff_in_filter_shifted Φ γ m (∑ i ∈ t, c i) :=
  fun j hj => (coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun i hi => coeff_in_filter_shifted.predicate_monotone_in_radius_v2 hm (h i hi) hj) j le_rfl
theorem coeff_in_filter_shifted.mul [CharP S p] (hm : Monotone Φ.F) (ha : coeff_in_filter_shifted Φ γ m a) (hb : coeff_in_filter_shifted Φ δ m b) :
    coeff_in_filter_shifted Φ (γ + δ) m (a * b) := by
  refine witt_verschiebung_teichmuller.congruence_truncate_eq (a := (∑ i ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p i (a.coeff i)) *
    ∑ l ∈ Finset.range (m + 1), witt_verschiebung_teichmuller.witt_vector_iterated_verschiebung p l (b.coeff l)) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine coeff_in_filter_shifted.height_sum_le_bounded_arithmetic_instances_3 hm fun i hi => coeff_in_filter_shifted.height_sum_le_bounded_arithmetic_instances_3 hm fun l hl => ?_
    have hi' := Finset.mem_range.1 hi
    have hl' := Finset.mem_range.1 hl
    rw [witt_verschiebung_teichmuller.frobenius_twist_mul]
    refine witt_verschiebung_teichmuller.mem_F_implies_congruence ?_
    have hx := Φ.pow (ha i (by omega)) (p ^ l)
    have hy := Φ.pow (hb l (by omega)) (p ^ i)
    convert Φ.mul hx hy using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← witt_verschiebung_teichmuller.witt_truncate_as_partial_sum a m, ← witt_verschiebung_teichmuller.witt_truncate_as_partial_sum b m]
theorem coeff_in_filter_shifted.pow [CharP S p] (hm : Monotone Φ.F) (ha : coeff_in_filter_shifted Φ 0 m a) (r : ℕ) : coeff_in_filter_shifted Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact coeff_in_filter_scaled.one_2.toR hm
  | succ r ih =>
    rw [pow_succ]
    have e := coeff_in_filter_shifted.mul hm ih ha
    rwa [add_zero] at e
theorem coeff_in_filter_shifted.multiplicative_action_instance [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, coeff_in_filter_shifted Φ γ m (z i)) (i : Fin n) :
    coeff_in_filter_shifted Φ γ m (multiplicative_action_instance B z i) := by
  show coeff_in_filter_shifted Φ γ m (∑ j, (B.map (ring_hom_agreement_on_vanishing_elements p k S)) i j * z j)
  refine coeff_in_filter_shifted.height_sum_le_bounded_arithmetic_instances_3 hm fun j _ => ?_
  have e := coeff_in_filter_shifted.mul hm ((coeff_in_filter_scaled.ring_hom_agreement_on_vanishing_elements hk (B i j)).toR hm) (hz j)
  rwa [zero_add] at e
theorem frobenius_pow_truncate_one [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := witt_verschiebung_teichmuller.Z_frobenius_pow_minus_one h m
  have e : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = WittVector.truncate (m + 1) 0 :=
    witt_truncate_eq_iff.2 fun j hj => by rw [WittVector.zero_coeff]; exact hz j (by omega)
  rwa [map_sub, map_one, map_zero, sub_eq_zero] at e
end valuation_weight_filtration
