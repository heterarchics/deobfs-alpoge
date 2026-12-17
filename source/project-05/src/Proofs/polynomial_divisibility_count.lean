module
public import Proofs.squarefree_value_density_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

private theorem polynomial_divisibility_periodic (f : ℤ[X]) (n : ℕ) :
    Function.Periodic (fun m : ℕ => (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)) n := by
  intro m
  have h := Polynomial.sub_dvd_eval_sub ((m + n : ℕ) : ℤ) ((m : ℕ) : ℤ) f
  rw [show ((m + n : ℕ) : ℤ) - ((m : ℕ) : ℤ) = n by push_cast; ring] at h
  exact propext (dvd_iff_dvd_of_dvd_sub h)

private theorem polynomial_divisibility_count_per_period (f : ℤ[X]) (n a : ℕ) :
    {m ∈ Finset.Ico a (a + n) | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card = count_roots_mod_n f n := by
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ (polynomial_divisibility_periodic f n), count_roots_mod_n,
    Nat.count_eq_card_filter_range]

private theorem polynomial_divisibility_count_additive_step (f : ℤ[X]) (n X : ℕ) :
    count_divisibility_in_range f n (X + n) = count_divisibility_in_range f n X + count_roots_mod_n f n := by
  have hI : ∀ Y : ℕ, Finset.Icc 1 Y = Finset.Ico 1 (Y + 1) := fun Y => (Finset.Ico_add_one_right_eq_Icc 1 Y).symm
  rw [count_divisibility_in_range, count_divisibility_in_range, hI, hI, ← polynomial_divisibility_count_per_period f n (X + 1),
    show X + n + 1 = X + 1 + n by ring,
    ← Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ X + 1) (by omega : X + 1 ≤ X + 1 + n),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private theorem polynomial_divisibility_count_quotient_remainder (f : ℤ[X]) (n Q R : ℕ) :
    count_divisibility_in_range f n (n * Q + R) = Q * count_roots_mod_n f n + count_divisibility_in_range f n R := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show n * (Q + 1) + R = n * Q + R + n by ring, polynomial_divisibility_count_additive_step, ih]
    ring

private theorem polynomial_divisibility_count_partial_bound (f : ℤ[X]) (n X : ℕ) (hX : X ≤ n) : count_divisibility_in_range f n X ≤ count_roots_mod_n f n := by
  have h := polynomial_divisibility_count_quotient_remainder f n 1 0
  simp only [mul_one, add_zero, one_mul] at h
  have h0 : count_divisibility_in_range f n 0 = 0 := by simp [count_divisibility_in_range]
  rw [h0, add_zero] at h
  rw [← h]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hX))

theorem main_result_approximation_error_bound : approximation_error_bound_squarefree_value_density_3 := by
  intro f n X hn
  have hX := (Nat.div_add_mod X n).symm
  set Q := X / n
  set R := X % n
  have hR : R ≤ n := (Nat.mod_lt X (by omega)).le
  have hD := polynomial_divisibility_count_partial_bound f n R hR
  have hc : count_divisibility_in_range f n X = Q * count_roots_mod_n f n + count_divisibility_in_range f n R := by
    rw [hX]; exact polynomial_divisibility_count_quotient_remainder f n Q R
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have x_le_shift : (X : ℝ) = n * Q + R := by exact_mod_cast hX
  have hsplit : (X : ℝ) * count_roots_mod_n f n / n = Q * count_roots_mod_n f n + R * count_roots_mod_n f n / n := by
    rw [x_le_shift]; field_simp
  have hρ : (0 : ℝ) ≤ count_roots_mod_n f n := by positivity
  have h_integrally_closed : (R : ℝ) * count_roots_mod_n f n / n ≤ count_roots_mod_n f n := by
    rw [div_le_iff₀ hn', mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR) hρ
  have r_nonneg : (0 : ℝ) ≤ R * count_roots_mod_n f n / n := by positivity
  have hD' : (count_divisibility_in_range f n R : ℝ) ≤ count_roots_mod_n f n := by exact_mod_cast hD
  rw [hc, hsplit]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg (count_divisibility_in_range f n R) : (0 : ℝ) ≤ _)]

end bounded_height_framework.squarefree_value_density_3
