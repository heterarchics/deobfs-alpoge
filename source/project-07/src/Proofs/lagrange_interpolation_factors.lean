module

public import Proofs.poly_degree_bounds_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
namespace lagrange_interpolation

open Polynomial degree_constraint_predicates Finset

variable {L α : Type} [Field L] [DecidableEq α] (s : Finset α) (a w : α → L)

def prod_linear_factors_lagrange_interpolation : L[X] := ∏ p ∈ s, (X - C (a p))

def prod_linear_factors_erase_lagrange_interpolation (p : α) : L[X] := ∏ q ∈ s.erase p, (X - C (a q))

def lagrange_numerator_lagrange_interpolation : L[X] := ∑ p ∈ s, C (w p) * prod_linear_factors_erase_lagrange_interpolation s a p

def power_sum_x (j : ℕ) : L := ∑ p ∈ s, w p * a p ^ j

omit [DecidableEq α] in
theorem prod_linear_factors_degree : (prod_linear_factors_lagrange_interpolation s a).natDegree = s.card := by
  rw [prod_linear_factors_lagrange_interpolation, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

omit [DecidableEq α] in
theorem prod_linear_factors_monic_lagrange_interpolation : (prod_linear_factors_lagrange_interpolation s a).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem factor_erase_decomposition {p : α} (hp : p ∈ s) : (X - C (a p)) * prod_linear_factors_erase_lagrange_interpolation s a p = prod_linear_factors_lagrange_interpolation s a :=
  mul_prod_erase s (fun q => X - C (a q)) hp

theorem scaled_factor_divisibility {p : α} (hp : p ∈ s) (c : L) : tendsto_cubic_bound (C c * prod_linear_factors_erase_lagrange_interpolation s a p) 1 s.card := by
  right
  have h1 : (prod_linear_factors_erase_lagrange_interpolation s a p).natDegree = s.card - 1 := by
    rw [prod_linear_factors_erase_lagrange_interpolation, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [card_erase_of_mem hp]
  have h2 := natDegree_C_mul_le c (prod_linear_factors_erase_lagrange_interpolation s a p)
  have h3 := card_pos.2 ⟨p, hp⟩
  omega

theorem lagrange_numerator_divisibility : tendsto_cubic_bound (lagrange_numerator_lagrange_interpolation s a w) 1 s.card :=
  tendsto_cubic_bound.finsum_x _ _ fun _ hp => scaled_factor_divisibility s a hp _

theorem power_mul_lagrange_identity (J : ℕ) : X ^ J * lagrange_numerator_lagrange_interpolation s a w =
    prod_linear_factors_lagrange_interpolation s a * ∑ i ∈ range J, C (power_sum_x s a w (J - 1 - i)) * X ^ i +
      lagrange_numerator_lagrange_interpolation s a (fun p => w p * a p ^ J) := by
  have hg : ∀ p ∈ s, X ^ J * (C (w p) * prod_linear_factors_erase_lagrange_interpolation s a p) = prod_linear_factors_lagrange_interpolation s a *
      (C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i)) + C (w p * a p ^ J) * prod_linear_factors_erase_lagrange_interpolation s a p := by
    intro p hp
    have e := Commute.geom_sum₂_mul (Commute.all (X : L[X]) (C (a p))) J
    rw [← factor_erase_decomposition s a hp, map_mul, map_pow]
    linear_combination (-(C (w p) * prod_linear_factors_erase_lagrange_interpolation s a p)) * e
  have hsum : ∑ p ∈ s, C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i) =
      ∑ i ∈ range J, C (power_sum_x s a w (J - 1 - i)) * X ^ i := by
    simp only [power_sum_x, mul_sum, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [map_mul, map_pow]
    ring
  rw [lagrange_numerator_lagrange_interpolation, mul_sum, sum_congr rfl hg, sum_add_distrib, ← mul_sum, hsum, lagrange_numerator_lagrange_interpolation]

theorem divisibility_shift_by_power {F : L[X]} {J d n : ℕ} (h : tendsto_cubic_bound F (J + d) n) : tendsto_cubic_bound (X ^ J * F) d n := by
  rcases h with rfl | h
  · simp [degree_le_or_zero_zero_poly]
  · right
    have := natDegree_mul_le (p := (X : L[X]) ^ J) (q := F)
    rw [natDegree_X_pow] at this
    omega

theorem vanishing_power_sums_implies_divisibility (d : ℕ) (h : ∀ j, j + 1 < d → power_sum_x s a w j = 0) :
    tendsto_cubic_bound (lagrange_numerator_lagrange_interpolation s a w) d s.card := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · exact (lagrange_numerator_divisibility s a w).mono (by omega) le_rfl
  have e := power_mul_lagrange_identity s a w (d - 1)
  rw [sum_eq_zero fun i hi => by rw [h _ (by simp at hi; omega), map_zero, zero_mul], mul_zero, zero_add] at e
  rcases eq_or_ne (lagrange_numerator_lagrange_interpolation s a w) 0 with h0 | h0
  · exact Or.inl h0
  right
  rcases lagrange_numerator_divisibility s a (fun p => w p * a p ^ (d - 1)) with h1 | h1
  · exact absurd (e.trans h1) (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0)
  · rw [← e, natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow] at h1
    omega

theorem divisibility_implies_vanishing_power_sums (d : ℕ) (hF : tendsto_cubic_bound (lagrange_numerator_lagrange_interpolation s a w) d s.card) (j : ℕ) (hj : j + 1 < d) :
    power_sum_x s a w j = 0 := by
  set J := d - 1
  set G : L[X] := ∑ i ∈ range J, C (power_sum_x s a w (J - 1 - i)) * X ^ i
  have e := power_mul_lagrange_identity s a w J
  have h_good_regime : tendsto_cubic_bound (prod_linear_factors_lagrange_interpolation s a * G) 1 s.card := by
    rw [eq_sub_of_add_eq e.symm]
    exact (divisibility_shift_by_power (hF.mono (by omega) le_rfl)).sub_2 (lagrange_numerator_divisibility s a _)
  have hG : G = 0 := by
    by_contra hG
    rcases h_good_regime with h | h
    · exact mul_ne_zero (prod_linear_factors_monic_lagrange_interpolation s a).ne_zero hG h
    · rw [natDegree_mul (prod_linear_factors_monic_lagrange_interpolation s a).ne_zero hG, prod_linear_factors_degree] at h
      omega
  have hc := congrArg (fun q => coeff q (J - 1 - j)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [sum_eq_single (J - 1 - j) (fun b _ hb => if_neg (Ne.symm hb)) (fun hn => by simp at hn; omega),
    if_pos rfl] at hc
  rwa [show J - 1 - (J - 1 - j) = j by omega] at hc

end lagrange_interpolation
end valuation_height_bounds_4.heights_valuations_kahler
