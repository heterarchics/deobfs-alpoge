import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

theorem zero_sum_matrix_kernel_trivial {X : Type*} [Fintype X] (A : X → X → ℝ)
    (hA : ∀ i j, i ≠ j → A i j < 0) (hcol : ∀ j, ∑ i, A i j = 0) (x : X → ℝ)
    (hx : ∑ j, x j = 0) (hAx : ∀ i, ∑ j, A i j * x j = 0) : x = 0 := by
  classical
  by_contra kernel_nonzero_2
  have hex : ∃ j, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero_2 (funext h)
  have h_ideal_neq : ∃ p, 0 < x p := by
    by_contra h
    push Not at h
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => h j)).1 hx
    obtain ⟨j, hj⟩ := hex
    exact hj (h0 j (Finset.mem_univ j))
  obtain ⟨p, hp⟩ := h_ideal_neq
  have h_q_ne_bot : ∃ q, x q ≤ 0 := by
    by_contra h
    push Not at h
    have h0 : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => h j) ⟨p, Finset.mem_univ p⟩
    linarith
  obtain ⟨q, hq⟩ := h_q_ne_bot
  have hsum : ∑ j, x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j = 0 := by
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), ∑ j, A i j * x j = 0 :=
      Finset.sum_eq_zero (fun i _ => hAx i)
    rw [Finset.sum_comm] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hcpos : ∀ j, 0 < x j → 0 < ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j := by
    intro j hj
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < x i) (fun i => A i j)
    rw [hcol j] at h1
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < x i), A i j < 0 := by
      apply Finset.sum_neg
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hA i j (fun h => hi (by rw [h]; exact hj))
      · exact ⟨q, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_lt.2 hq⟩
    linarith
  have hc_neg : ∀ j, ¬ 0 < x j → ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j < 0 := by
    intro j hj
    apply Finset.sum_neg
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hA i j (fun h => hj (by rw [← h]; exact hi))
    · exact ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp⟩
  have log_height_bound : ∀ j, 0 ≤ x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j := by
    intro j
    by_cases hj : 0 < x j
    · exact le_of_lt (mul_pos hj (hcpos j hj))
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hj) (le_of_lt (hc_neg j hj))
  have hpos : 0 < ∑ j, x j * ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), A i j :=
    Finset.sum_pos' (fun j _ => log_height_bound j) ⟨p, Finset.mem_univ p, mul_pos hp (hcpos p hp)⟩
  linarith

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
