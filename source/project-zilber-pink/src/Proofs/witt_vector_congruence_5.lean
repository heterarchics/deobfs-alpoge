module
public import Mathlib

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def divisibility_condition_artin_hasse_witt_product (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem divisibility_condition_artin_hasse_witt_product.congr (h : divisibility_condition_artin_hasse_witt_product N F L) (hL : X ^ N ∣ L - L') : divisibility_condition_artin_hasse_witt_product N F L' := by
  unfold divisibility_condition_artin_hasse_witt_product at *; convert dvd_add h (dvd_mul_of_dvd_right hL F) using 1; ring

theorem divisibility_condition_artin_hasse_witt_product.one_2 : divisibility_condition_artin_hasse_witt_product N (1 : T[X]) 0 := ⟨0, by simp⟩

theorem divisibility_condition_artin_hasse_witt_product.mul (h : divisibility_condition_artin_hasse_witt_product N F L) (h' : divisibility_condition_artin_hasse_witt_product N G L') : divisibility_condition_artin_hasse_witt_product N (F * G) (L + L') := by
  unfold divisibility_condition_artin_hasse_witt_product at *; rw [derivative_mul]
  convert dvd_add (dvd_mul_of_dvd_right h G) (dvd_mul_of_dvd_right h' F) using 1; ring

theorem divisibility_condition_artin_hasse_witt_product.height_prod_le {ι : Type*} (s : Finset ι) {F L : ι → T[X]}
    (h : ∀ i ∈ s, divisibility_condition_artin_hasse_witt_product N (F i) (L i)) :
    divisibility_condition_artin_hasse_witt_product N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact divisibility_condition_artin_hasse_witt_product.one_2
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem divisibility_condition_artin_hasse_witt_product.pow (h : divisibility_condition_artin_hasse_witt_product N F L) (m : ℕ) : divisibility_condition_artin_hasse_witt_product N (F ^ m) (m * L) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact divisibility_condition_artin_hasse_witt_product.one_2
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul h

private theorem witt_derivative_map_aux (f : T →+* T') :
    X * derivative (F.map f) - F.map f * L.map f = (X * derivative F - F * L).map f := by
  simp [derivative_map]

theorem divisibility_condition_artin_hasse_witt_product.map (h : divisibility_condition_artin_hasse_witt_product N F L) (f : T →+* T') : divisibility_condition_artin_hasse_witt_product N (F.map f) (L.map f) := by
  rw [divisibility_condition_artin_hasse_witt_product, witt_derivative_map_aux]
  simpa using Polynomial.map_dvd f h

theorem divisibility_condition_artin_hasse_witt_product.of_injective_map (f : T →+* T') (hf : Function.Injective f)
    (h : divisibility_condition_artin_hasse_witt_product N (F.map f) (L.map f)) : divisibility_condition_artin_hasse_witt_product N F L := by
  rw [divisibility_condition_artin_hasse_witt_product, witt_derivative_map_aux] at h
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [map_zero, ← coeff_map]; exact X_pow_dvd_iff.1 h m hm

theorem divisibility_condition_artin_hasse_witt_product.comp (h : divisibility_condition_artin_hasse_witt_product N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    divisibility_condition_artin_hasse_witt_product N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq
  set S : T[X] := C c * X ^ (r + 1) with hS
  have h_step_cond : X * derivative S = ((r + 1 : ℕ) : T[X]) * S := by
    rw [hS, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
    ring
  have e : X * derivative (F.comp S) - F.comp S * (((r + 1 : ℕ) : T[X]) * L.comp S) =
      ((r + 1 : ℕ) : T[X]) * (X * derivative F - F * L).comp S := by
    simp only [derivative_comp, sub_comp, mul_comp, X_comp]
    linear_combination (derivative F).comp S * h_step_cond
  rw [divisibility_condition_artin_hasse_witt_product, e, hD, mul_comp, pow_comp, X_comp]
  have hX : X ∣ S := dvd_mul_of_dvd_right (dvd_pow_self X hq) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX N) _) _

theorem coeff_x_mul_derivative (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; exact mul_comm _ _

theorem divisibility_condition_artin_hasse_witt_product.lift_ae_eq_implies_eq [NoZeroDivisors T] [CharZero T] (h : divisibility_condition_artin_hasse_witt_product N F L) (h' : divisibility_condition_artin_hasse_witt_product N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hE : divisibility_condition_artin_hasse_witt_product N (F - G) L := by
    unfold divisibility_condition_artin_hasse_witt_product at *; rw [derivative_sub]; convert dvd_sub h h' using 1; ring
  refine X_pow_dvd_iff.2 fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hs : ((F - G) * L).coeff m = 0 := by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases Nat.eq_zero_or_pos nat_log_eval.2 with h2 | h2
    · rw [h2, hL, mul_zero]
    · rw [ih nat_log_eval.1 (by omega) (by omega), zero_mul]
  have hc := X_pow_dvd_iff.1 hE m hm
  rw [coeff_sub, coeff_x_mul_derivative, hs, sub_zero] at hc
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [coeff_sub, h0, sub_self]
  · exact (mul_eq_zero.1 hc).resolve_left (Nat.cast_ne_zero.2 hpos.ne')

def predicate_monotone_in_radius_v2 (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem trunc_coeff_below_N (a : ℕ → T) {m : ℕ} (hm : m < N) : (predicate_monotone_in_radius_v2 a N).coeff m = a m := by
  rw [predicate_monotone_in_radius_v2, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [hm]

theorem trunc_map_ring_hom_artin_hasse_witt_product (a : ℕ → T) (f : T →+* T') : (predicate_monotone_in_radius_v2 a N).map f = predicate_monotone_in_radius_v2 (fun i => f (a i)) N := by
  simp only [predicate_monotone_in_radius_v2, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem trunc_succ_decompose (a : ℕ → T) : predicate_monotone_in_radius_v2 a (N + 1) = predicate_monotone_in_radius_v2 a N + C (a N) * X ^ N := by
  simp only [predicate_monotone_in_radius_v2, Finset.sum_range_succ]

theorem trunc_satisfies_recurrence {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ nat_log_eval ∈ Finset.HasAntidiagonal.antidiagonal m, a nat_log_eval.1 * L.coeff nat_log_eval.2) :
    divisibility_condition_artin_hasse_witt_product N (predicate_monotone_in_radius_v2 a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, coeff_x_mul_derivative, trunc_coeff_below_N a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun nat_log_eval hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij; rw [trunc_coeff_below_N a (by omega)]

variable {p : ℕ}

variable (p) in
def artin_hasse_polynomial (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem witt_map_ring_hom (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (artin_hasse_polynomial p w J).map f = artin_hasse_polynomial p (fun j => f (w j)) J := by
  simp only [artin_hasse_polynomial, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem witt_poly_coeff_zero_eq_zero (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (artin_hasse_polynomial p w J).coeff 0 = 0 := by
  rw [artin_hasse_polynomial, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow]; simp [hp, (pow_ne_zero j hp).symm]

theorem witt_poly_congruent_mod_x_pow_N (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (left_kernel_of_one_minus_eps : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ artin_hasse_polynomial p w J - artin_hasse_polynomial p w J' := by
  have key : ∀ {A B : ℕ}, N ≤ p ^ A → A ≤ B → X ^ N ∣ artin_hasse_polynomial p w B - artin_hasse_polynomial p w A := by
    intro A B hA hAB
    rw [artin_hasse_polynomial, artin_hasse_polynomial, ← Finset.sum_range_add_sum_Ico _ hAB, add_sub_cancel_left]
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (pow_dvd_pow X ?_) _
    exact hA.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_Ico.1 hj).1)
  rcases le_total J J' with hle | hle
  · rw [← neg_sub, dvd_neg]; exact key left_kernel_of_one_minus_eps hle
  · exact key hJ' hle

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.artin_hasse_witt_product
