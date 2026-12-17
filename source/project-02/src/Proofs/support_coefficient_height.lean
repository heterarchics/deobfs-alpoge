module
public import Proofs.recursive_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_l1_norm_polynomial_l1_norm_height)
open Fintype (card)

namespace size_and_coefficient_bounds

theorem natAbs_bound_by_exp {c : ℤ} {m : ℕ} {J : ℝ} (hm : 0 < m) (h : (m : ℝ) * bounded_height_framework.negation_vector c ≤ J) :
    c.natAbs ≤ ⌈Real.exp (J / m)⌉₊ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have nonvanishing_log_representation : Real.log (max 1 |(c : ℝ)|) ≤ J / m := by
    rw [le_div_iff₀ hm', mul_comm]; exact h
  have hpos : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have exp_nilpotent_intertiner : max 1 |(c : ℝ)| ≤ Real.exp (J / m) := (Real.log_le_iff_le_exp hpos).1 nonvanishing_log_representation
  have habs : ((c.natAbs : ℕ) : ℝ) ≤ Real.exp (J / m) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; exact (le_max_right _ _).trans exp_nilpotent_intertiner
  exact_mod_cast habs.trans (Nat.le_ceil _)

theorem support_card_le_pow_height {ι : Type} [Fintype ι] (H : MvPolynomial ι ℤ) {D : ℕ} (hD : H.totalDegree ≤ D) :
    H.support.card ≤ (D + 1) ^ card ι := by
  classical
  have hle : ∀ s ∈ H.support, ∀ i, s i < D + 1 := fun s hs i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans hD))
  calc H.support.card ≤ (Finset.univ : Finset (ι → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun s i => Fin.ofNat (D + 1) (s i))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro s hs t ht hst
        ext i
        have := congrArg (fun f : ι → Fin (D + 1) => (f i : ℕ)) hst
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (hle s hs i), Nat.mod_eq_of_lt (hle t ht i)] using this
    _ = (D + 1) ^ card ι := by simp

theorem height_bound_by_coeff_bound {ι : Type} (H : MvPolynomial ι ℤ) {E : ℕ} (hE : ∀ s, (H.coeff s).natAbs ≤ E) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height H ≤ H.support.card * E := by
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  simpa [smul_eq_mul] using Finset.sum_le_card_nsmul H.support _ E (fun s _ => hE s)

theorem size_succ_succ_eq_pow4 (ℓ : ℕ) : size (ℓ + 2) = size ℓ ^ 4 := by
  unfold size
  rw [← pow_mul, pow_add]
  norm_num

theorem size_lower_bound_size_and_coefficient_bounds (ℓ : ℕ) : 2 ≤ size ℓ ∧ ℓ ≤ size ℓ := by
  have h1 : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
  have h2 : 2 ^ ℓ < 2 ^ 2 ^ ℓ := Nat.lt_two_pow_self
  unfold size
  refine ⟨?_, by omega⟩
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

end size_and_coefficient_bounds

open size_and_coefficient_bounds in
theorem main_result_229 : size_and_coefficient_bounds := by
  intro ι _ a ℓ m X J H hι ha hm hX hH
  obtain ⟨local_cont_diff_congruence_2, h_coeff_bound_11⟩ := size_lower_bound_size_and_coefficient_bounds ℓ
  set D := size ℓ
  set Y := max X ⌈Real.exp (J / m)⌉₊
  have h_bound_plus_kappa : 2 ≤ Y := hX.trans (le_max_left _ _)
  have hcoeff : ∀ s, (H.coeff s).natAbs ≤ Y := fun s =>
    (natAbs_bound_by_exp hm (hH.2 s)).trans (le_max_right _ _)
  have l_ne_one : mv_polynomial_l1_norm_polynomial_l1_norm_height H ≤ (D + 1) ^ card ι * Y :=
    (height_bound_by_coeff_bound H hcoeff).trans (Nat.mul_le_mul_right _ (support_card_le_pow_height H hH.1))
  have hk : card ι ≤ D := by omega
  have h_d_le_pow : D ≤ Y ^ D := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left h_bound_plus_kappa D)
  have hD1 : D + 1 ≤ D ^ 2 := by nlinarith
  have exp_nilpotent_intertiner : 3 * D ^ 2 + 1 ≤ D ^ 4 := by nlinarith
  calc D ^ D * mv_polynomial_l1_norm_polynomial_l1_norm_height H ≤ D ^ D * ((D + 1) ^ card ι * Y) := Nat.mul_le_mul_left _ l_ne_one
    _ ≤ D ^ D * ((D ^ 2) ^ D * Y) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
        exact (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by positivity) hk)
    _ = D ^ (3 * D) * Y := by ring
    _ ≤ (Y ^ D) ^ (3 * D) * Y := by gcongr
    _ = Y ^ (3 * D ^ 2 + 1) := by ring
    _ ≤ Y ^ D ^ 4 := Nat.pow_le_pow_right (by omega) exp_nilpotent_intertiner
    _ = Y ^ size (ℓ + 2) := by rw [size_succ_succ_eq_pow4]

end bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
