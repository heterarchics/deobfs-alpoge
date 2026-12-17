module
public import Mathlib

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def divisibility_condition_artin_hasse_witt_product (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem divisibility_condition_artin_hasse_witt_product.congr (h : divisibility_condition_artin_hasse_witt_product N F L) (hL : X ^ N ∣ L - L') : divisibility_condition_artin_hasse_witt_product N F L' := by
  have e : X * derivative F - F * L' = (X * derivative F - F * L) + F * (L - L') := by ring
  rw [divisibility_condition_artin_hasse_witt_product, e]
  exact dvd_add h (hL.mul_left F)

theorem divisibility_condition_artin_hasse_witt_product.multiset_nil : divisibility_condition_artin_hasse_witt_product N (1 : T[X]) 0 := by simp [divisibility_condition_artin_hasse_witt_product]

theorem divisibility_condition_artin_hasse_witt_product.mul (h : divisibility_condition_artin_hasse_witt_product N F L) (h' : divisibility_condition_artin_hasse_witt_product N G L') : divisibility_condition_artin_hasse_witt_product N (F * G) (L + L') := by
  have e : X * derivative (F * G) - F * G * (L + L') =
      G * (X * derivative F - F * L) + F * (X * derivative G - G * L') := by
    rw [derivative_mul]; ring
  rw [divisibility_condition_artin_hasse_witt_product, e]
  exact dvd_add (Dvd.dvd.mul_left h G) (Dvd.dvd.mul_left h' F)

theorem divisibility_condition_artin_hasse_witt_product.finset_prod_x {ι : Type*} (s : Finset ι) {F L : ι → T[X]} (h : ∀ i ∈ s, divisibility_condition_artin_hasse_witt_product N (F i) (L i)) :
    divisibility_condition_artin_hasse_witt_product N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using divisibility_condition_artin_hasse_witt_product.multiset_nil
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem divisibility_condition_artin_hasse_witt_product.pow (h : divisibility_condition_artin_hasse_witt_product N F L) (m : ℕ) : divisibility_condition_artin_hasse_witt_product N (F ^ m) (m * L) := by
  simpa using divisibility_condition_artin_hasse_witt_product.finset_prod_x (Finset.range m) (F := fun _ => F) (L := fun _ => L) fun _ _ => h

theorem divisibility_condition_artin_hasse_witt_product.map (h : divisibility_condition_artin_hasse_witt_product N F L) (f : T →+* T') : divisibility_condition_artin_hasse_witt_product N (F.map f) (L.map f) := by
  simpa [divisibility_condition_artin_hasse_witt_product, derivative_map] using Polynomial.map_dvd f h

theorem divisibility_condition_artin_hasse_witt_product.ultrafilter_limit_map_single (f : T →+* T') (hf : Function.Injective f) (h : divisibility_condition_artin_hasse_witt_product N (F.map f) (L.map f)) :
    divisibility_condition_artin_hasse_witt_product N F L := by
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [← coeff_map, map_zero]
  simpa [derivative_map] using X_pow_dvd_iff.1 h m hm

theorem divisibility_condition_artin_hasse_witt_product.comp (h : divisibility_condition_artin_hasse_witt_product N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    divisibility_condition_artin_hasse_witt_product N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨D, hD⟩ := h
  have h1 := congrArg (fun P : T[X] => P.comp (C c * X ^ (r + 1))) hD
  simp only [sub_comp, mul_comp, pow_comp, X_comp] at h1
  refine ⟨((r : T[X]) + 1) * (C c * X ^ r) ^ N * D.comp (C c * X ^ (r + 1)), ?_⟩
  have h2 : (C c * X ^ (r + 1) : T[X]) ^ N = X ^ N * (C c * X ^ r) ^ N := by ring
  rw [h2] at h1
  rw [derivative_comp, derivative_C_mul, derivative_X_pow_succ, map_add, map_natCast, map_one]
  push_cast
  linear_combination ((r : T[X]) + 1) * h1

theorem coeff_mul_X_derivative (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem divisibility_condition_artin_hasse_witt_product.unique_2 [NoZeroDivisors T] [CharZero T] (h : divisibility_condition_artin_hasse_witt_product N F L) (h' : divisibility_condition_artin_hasse_witt_product N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hD : X ^ N ∣ X * derivative (F - G) - (F - G) * L := by
    have e : X * derivative (F - G) - (F - G) * L =
        (X * derivative F - F * L) - (X * derivative G - G * L) := by rw [derivative_sub]; ring
    rw [e]
    exact dvd_sub h h'
  suffices H : ∀ m ≤ N, X ^ m ∣ F - G from H N le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    have h1 : X ^ (m + 1) ∣ (F - G) * L := by
      rw [pow_succ]
      exact mul_dvd_mul ih (X_dvd_iff.2 hL)
    have h2 : X ^ (m + 1) ∣ X * derivative (F - G) := by
      simpa using dvd_add ((pow_dvd_pow X hm).trans hD) h1
    have h3 : (m : T) * (F - G).coeff m = 0 := by
      rw [← coeff_mul_X_derivative]
      exact X_pow_dvd_iff.1 h2 m (Nat.lt_succ_self m)
    have h4 : (F - G).coeff m = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · obtain rfl : m = 0 := by exact_mod_cast h5
        rw [coeff_sub, h0, sub_self]
      · exact h5
    refine X_pow_dvd_iff.2 fun d hd => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
    · exact X_pow_dvd_iff.1 ih d hd
    · exact h4

def step_indicator_diff_orthogonal_pair_lattice_steps (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem trunc_poly_coeff (a : ℕ → T) {m : ℕ} (hm : m < N) : (step_indicator_diff_orthogonal_pair_lattice_steps a N).coeff m = a m := by
  simp [step_indicator_diff_orthogonal_pair_lattice_steps, coeff_X_pow, hm]

theorem trunc_poly_map (a : ℕ → T) (f : T →+* T') : (step_indicator_diff_orthogonal_pair_lattice_steps a N).map f = step_indicator_diff_orthogonal_pair_lattice_steps (fun i => f (a i)) N := by
  simp [step_indicator_diff_orthogonal_pair_lattice_steps, Polynomial.map_sum]

theorem trunc_poly_succ (a : ℕ → T) : step_indicator_diff_orthogonal_pair_lattice_steps a (N + 1) = step_indicator_diff_orthogonal_pair_lattice_steps a N + C (a N) * X ^ N := Finset.sum_range_succ _ _

theorem trunc_poly_has_trunc_witt_polys {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ nat_log_eval ∈ Finset.HasAntidiagonal.antidiagonal m, a nat_log_eval.1 * L.coeff nat_log_eval.2) :
    divisibility_condition_artin_hasse_witt_product N (step_indicator_diff_orthogonal_pair_lattice_steps a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, coeff_mul_X_derivative, trunc_poly_coeff a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun nat_log_eval hij => ?_
  rw [trunc_poly_coeff a (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; omega)]

variable {p : ℕ}

variable (p) in
def artin_hasse_polynomial (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem artin_hasse_map (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (artin_hasse_polynomial p w J).map f = artin_hasse_polynomial p (fun j => f (w j)) J := by
  simp [artin_hasse_polynomial, Polynomial.map_sum]

theorem trunc_coeff_zero_eq_zero (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (artin_hasse_polynomial p w J).coeff 0 = 0 := by
  have (j : ℕ) : 0 ≠ p ^ j := (pow_ne_zero j hp).symm
  simp [artin_hasse_polynomial, coeff_X_pow, this]

theorem trunc_diff_divisible_by_X_pow_N (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (left_kernel_of_one_minus_eps : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ artin_hasse_polynomial p w J - artin_hasse_polynomial p w J' := by
  wlog hle : J' ≤ J generalizing J J'
  · rw [← dvd_neg, neg_sub]
    exact this hJ' left_kernel_of_one_minus_eps (by omega)
  rw [artin_hasse_polynomial, artin_hasse_polynomial, Finset.sum_range_sub_sum_range hle]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X (hJ'.trans ?_)) _
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_filter.1 hj).2

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
