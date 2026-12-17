module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Algebra.CharZero.Defs

@[expose] public section

namespace derivation_lift_etale_smooth

open MvPolynomial

private theorem finsupp_sum_single_add_one {ι : Type*} (m : ι →₀ ℕ) (i : ι) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem pderiv_total_degree_bound_pderiv_degree_vanishing {k ι : Type*} [Field k] (p : MvPolynomial ι k) (i : ι)
    (hp : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) < p.totalDegree := by
    intro m hm
    have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
      intro h
      rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
      exact hm rfl
    have := le_totalDegree (mem_support_iff.mpr hc)
    rw [finsupp_sum_single_add_one] at this
    omega
  obtain ⟨m, hm⟩ := (support_nonempty (p := pderiv i p)).mpr hp
  have hpos : 0 < p.totalDegree := lt_of_le_of_lt (Nat.zero_le _) (key m hm)
  exact (Finset.sup_lt_iff (α := ℕ) hpos).mpr key

theorem pderiv_closed_ideal_is_top {k ι : Type*} [Field k] [CharZero k] (J : Ideal (MvPolynomial ι k))
    (left_kernel_of_one_minus_eps : ∀ i, ∀ p ∈ J, MvPolynomial.pderiv i p ∈ J) (h0 : J ≠ ⊥) : J = ⊤ := by
  classical
  obtain ⟨p, h_hp_exists, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  suffices H : ∀ n, ∀ p ∈ J, p ≠ 0 → p.totalDegree = n → J = ⊤ from H _ p h_hp_exists hp0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p h_hp_exists hp0 hn
  by_cases hd : p.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C] at hd
    have hc : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [hd, h, map_zero])
    rw [hd] at h_hp_exists
    exact Ideal.eq_top_of_isUnit_mem _ h_hp_exists (hc.isUnit.map C)
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support
      ((support_nonempty (p := p)).mpr hp0) fun s => s.sum fun _ e => e
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hd (by rw [totalDegree, hmax, Finsupp.sum_zero_index])
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    have hd' : pderiv i p ≠ 0 := by
      intro h
      have := congrArg (fun q => q.coeff (m - Finsupp.single i 1)) h
      rw [coeff_pderiv, tsub_add_cancel_of_le hle] at this
      exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _) (this.trans (by simp))
    exact ih _ (hn ▸ pderiv_total_degree_bound_pderiv_degree_vanishing p i hd') _ (left_kernel_of_one_minus_eps i p h_hp_exists) hd' rfl

end derivation_lift_etale_smooth
