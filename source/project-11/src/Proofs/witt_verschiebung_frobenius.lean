import Mathlib

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_arithmetic

open Polynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem verschiebung_iterate_coeff_zero (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem verschiebung_iterate_coeff_diagonal (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem verschiebung_frobenius_commute (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply _ j d, ih, Function.iterate_succ_apply' (⇑WittVector.frobenius),
      Function.iterate_succ_apply (⇑WittVector.verschiebung), mul_comm _ d,
      WittVector.verschiebung_mul_frobenius, mul_comm]

theorem frobenius_iterate_coeff_zero_witt_vector_arithmetic [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def trunc_lt (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def trunc_ge (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem trunc_lt_add_trunc_ge_eq_self (a : WittVector p S) (j : ℕ) : trunc_lt a j + trunc_ge a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [trunc_lt, trunc_ge, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [trunc_lt, trunc_ge, WittVector.coeff_mk]; split_ifs <;> simp

theorem trunc_ge_verschiebung_shift (a : WittVector p S) (j : ℕ) :
    trunc_ge a j = (⇑WittVector.verschiebung)^[j] ((trunc_ge a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [trunc_ge, WittVector.coeff_mk, hi]

theorem witt_verschiebung_coeff (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      trunc_lt y j + (⇑WittVector.verschiebung)^[j] ((trunc_ge y j).shift j + e) := by
    rw [iterate_map_add, ← trunc_ge_verschiebung_shift, ← add_assoc, trunc_lt_add_trunc_ge_eq_self]
  rw [hsum, WittVector.coeff_add_of_disjoint, verschiebung_iterate_coeff_diagonal,
    WittVector.add_coeff_zero, WittVector.shift_coeff]
  · simp [trunc_lt, trunc_ge, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (verschiebung_iterate_coeff_zero _ hi)
    · exact Or.inl (by simp [trunc_lt, WittVector.coeff_mk, hi])

theorem eval_const_coeff_commutes (g : (WittVector p S)[X]) (x : WittVector p S) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [eval_map]
  exact (eval₂_hom WittVector.constantCoeff x).symm

theorem eval_coeff_zero_depends_on_coeff_zero_witt_vector_arithmetic (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) : (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  rw [eval_const_coeff_commutes, eval_const_coeff_commutes, h]

theorem eval_coeff_j_decomposition [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (trunc_lt θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  obtain ⟨k, hk⟩ := binomExpansion g (trunc_lt θ j) (trunc_ge θ j)
  have key : g.eval θ = g.eval (trunc_lt θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (trunc_lt θ j) + k * trunc_ge θ j) *
        (trunc_ge θ j).shift j) := by
    rw [← verschiebung_frobenius_commute, ← trunc_ge_verschiebung_shift]
    conv_lhs => rw [← trunc_lt_add_trunc_ge_eq_self θ j]
    rw [hk]
    ring
  have hw : ((derivative g).eval (trunc_lt θ j) + k * trunc_ge θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    have h0 : (trunc_ge θ j).coeff 0 = 0 := by simp [trunc_ge, WittVector.coeff_mk, hj]
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h0, mul_zero, add_zero]
    exact eval_coeff_zero_depends_on_coeff_zero_witt_vector_arithmetic _ (by simp [trunc_lt, WittVector.coeff_mk, hj])
  rw [key, witt_verschiebung_coeff, WittVector.mul_coeff_zero, frobenius_iterate_coeff_zero_witt_vector_arithmetic,
    hw, WittVector.shift_coeff]
  simp [trunc_ge, WittVector.coeff_mk]

end multivariate_polynomial_homogeneous.witt_vector_arithmetic
