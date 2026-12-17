module
public import Proofs.recursive_height_bound_2

@[expose] public section

namespace bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain

namespace ambient_scheme_bounds

theorem tower_height_reduction {a A : ℕ} (hA : threshold_power a 3 ≤ A) : threshold_power a 1 + 3 ≤ A := by
  have hc : 1000 ≤ threshold_power a 1 := by
    unfold threshold_power
    simp only [pow_one]
    omega
  have h3 : threshold_power a 3 = threshold_power a 1 ^ 3 := by
    unfold threshold_power
    rw [pow_one]
  have h_poly_ineq_2 : threshold_power a 1 + 3 ≤ threshold_power a 1 ^ 3 := by
    rw [show threshold_power a 1 ^ 3 = threshold_power a 1 * threshold_power a 1 * threshold_power a 1 by ring]
    nlinarith [Nat.mul_le_mul hc hc]
  omega

theorem seq_lower_bound_and_monotone {a A L : ℕ} (hA : 1 ≤ A) :
    ∀ i, L ≤ step_three a A L i ∧ step_three a A L i ≤ step_three a A L (i + 1) := by
  intro i
  have step : ∀ j, step_three a A L j ≤ step_three a A L (j + 1) := by
    intro j
    show step_three a A L j ≤ A * (step_three a A L j + threshold_power a 1) + 2
    nlinarith
  refine ⟨?_, step i⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (step i)

theorem seq_upper_bound_ambient_scheme_bounds {a A L : ℕ} (hA : threshold_power a 3 ≤ A) (hL : 0 < L) :
    ∀ i, step_three a A L i + threshold_power a 1 ≤ A ^ (2 * i + 1) * L := by
  have h3 := tower_height_reduction hA
  intro i
  induction i with
  | zero =>
    show L + threshold_power a 1 ≤ A ^ (2 * 0 + 1) * L
    rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
    nlinarith
  | succ i ih =>
    show A * (step_three a A L i + threshold_power a 1) + 2 + threshold_power a 1 ≤ A ^ (2 * (i + 1) + 1) * L
    have hB : 1 ≤ A ^ (2 * i + 2) * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    have e1 : A * (A ^ (2 * i + 1) * L) = A ^ (2 * i + 2) * L := by ring
    have e2 : A ^ (2 * (i + 1) + 1) * L = A * (A ^ (2 * i + 2) * L) := by ring
    have hmul : A * (step_three a A L i + threshold_power a 1) ≤ A * (A ^ (2 * i + 1) * L) :=
      Nat.mul_le_mul_left A ih
    rw [e2]
    rw [e1] at hmul
    nlinarith

end ambient_scheme_bounds

theorem sum_abs_finset : ambient_scheme_bounds := by
  intro a A L i hA hL
  have h1 : 1 ≤ A := by have := ambient_scheme_bounds.tower_height_reduction hA; omega
  exact ⟨(ambient_scheme_bounds.seq_lower_bound_and_monotone h1 i).1, (ambient_scheme_bounds.seq_lower_bound_and_monotone h1 i).2, ambient_scheme_bounds.seq_upper_bound_ambient_scheme_bounds hA hL i⟩

end bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain
