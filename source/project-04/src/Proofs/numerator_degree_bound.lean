import Proofs.valuation_covering_conditions
import Proofs.algebraic_dependence_degree
set_option autoImplicit false

namespace transcendence_main_conjectures.prime_field_extension.W
open transcendence_main_conjectures.W ChevalleyThm.MvPolynomialC

theorem iterate_F_R (K d : ℕ) (h : d + 1 ≤ K) (i : ℕ) : bounded_by_m 6 (4 * i) K (numBound K (fun _ => d + 1) i) ∧ bounded_by_m 6 (4 * i) K (degBound K (fun _ => d + 1) i) := by
  induction i with
  | zero =>
    rw [numBound_zero, degBound_zero]
    exact ⟨.le_of_le_R, .le_of_le_R⟩
  | succ i ih =>
    have a : bounded_by_m 6 (4 * i + 1 + 1) K (numBound K (fun _ => d + 1) (i + 1)) := by
      rw [numBound_succ]
      exact (ih.1.mul ih.2).mul (.le_of_le_R h)
    refine ⟨a.mono (by omega), ?_⟩
    rw [degBound_succ]
    exact ((a.pow a).mul (ih.2.mono (by omega))).mono (by omega)

theorem rel : transcendence_main_conjectures.W.multivariate_polynomial_vanishing_condition := by
  refine ⟨fun σ => (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1), fun σ => ?_,
    fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => transcendence_main_conjectures.degree_bound_algebraic_dependence.rank_bound_induction hN X L ξ a b c h ha hb⟩
  have a : bounded_by_m (6 + 1) 4 σ ((σ + 1) ^ σ + 1 + (σ + 1)) := bounded_by_m.add (j := 3) (.step_succ (j := 2) (.pow (j := 1) (.step_succ (j := 0) .le_of_le_R) .le_of_le_R)) (.step_succ (j := 2) .le_of_le_R)
  have b : bounded_by_m (6 + 1) 4 σ (4 * (σ + 1)) := bounded_by_m.mul (j := 3) (.le_of_le_default (j := 2)) (.step_succ (j := 2) .le_of_le_R)
  have c := bounded_by_m.cross_level (iterate_F_R ((σ + 1) ^ σ + 1 + (σ + 1)) (σ + 1) (Nat.add_comm 1 (σ + 1) ▸ Nat.add_le_add_right (Nat.le_add_left 1 _) (σ + 1)) (σ + 1)).2 a b
  exact (bounded_by_m.mul (j := 6) (.step_succ (j := 5) .le_of_le_R) c).mono
end transcendence_main_conjectures.prime_field_extension.W
