import Proofs.charpoly_trace_height_bound

namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2

open Module
open scoped Pointwise

variable {F E : Type} [Field F] [Field E] [Algebra F E]

private theorem submodule_power_one_le {M : Submodule F E} (h1 : 1 ≤ M) (k : ℕ) : 1 ≤ M ^ k := by
  induction k with
  | zero => rw [pow_zero]
  | succ k ih =>
    rw [pow_succ, ← mul_one (1 : Submodule F E)]
    exact mul_le_mul' ih h1

private theorem submodule_power_monotone_height_bound_main_3 {M : Submodule F E} (h1 : 1 ≤ M) {i j : ℕ} (hij : i ≤ j) :
    M ^ i ≤ M ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  calc M ^ i = M ^ i * 1 := (mul_one _).symm
    _ ≤ M ^ i * M ^ k := mul_le_mul' le_rfl (submodule_power_one_le h1 k)

theorem adjoin_power_span_bound_consequence : adjoin_power_span_bound := by
  intro F E _ _ _ _ _ y N hN
  set M := Submodule.span F ((insert 1 y : Finset E) : Set E)
  rw [Finset.coe_pow, ← Submodule.span_pow]
  have h1 : (1 : Submodule F E) ≤ M := by
    rw [Submodule.one_eq_span]
    exact Submodule.span_mono (by simp)
  have hstab : ∃ k < N, M ^ k = M ^ (k + 1) := by
    by_contra hcon
    push Not at hcon
    have size_bound_3 : ∀ k ≤ N, k + 1 ≤ finrank F ↥(M ^ k) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [Submodule.one_eq_span]
      | succ k ih =>
        intro hk
        have hlt : M ^ k < M ^ (k + 1) :=
          lt_of_le_of_ne (submodule_power_monotone_height_bound_main_3 h1 (by omega)) (hcon k (by omega))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have := size_bound_3 N le_rfl
    have := Submodule.finrank_le (M ^ N)
    omega
  obtain ⟨k, hk, stability_witness⟩ := hstab
  have cubic_diophantine_bound_for_helper_fn : ∀ j, k ≤ j → M ^ j = M ^ k := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [pow_succ, ih, ← pow_succ, ← stability_witness]
  have hle : ∀ j, M ^ j ≤ M ^ N := fun j => by
    rcases le_total j N with h | h
    · exact submodule_power_monotone_height_bound_main_3 h1 h
    · rw [cubic_diophantine_bound_for_helper_fn j (by omega)]
      exact submodule_power_monotone_height_bound_main_3 h1 hk.le
  have hmul : ∀ a b, a ∈ M ^ N → b ∈ M ^ N → a * b ∈ M ^ N := fun a b ha hb => by
    have := Submodule.mul_mem_mul ha hb
    rw [← pow_add] at this
    exact hle _ this
  have house_one_le_one_house_function_and_theta_polynomials : (1 : E) ∈ M ^ N := hle 0 (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)
  have hA : Algebra.adjoin F (y : Set E) ≤ (M ^ N).toSubalgebra house_one_le_one_house_function_and_theta_polynomials hmul :=
    Algebra.adjoin_le fun x hx => hle 1 (by rw [pow_one]; exact Submodule.subset_span (by simp [hx]))
  exact fun x hx => hA hx

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
