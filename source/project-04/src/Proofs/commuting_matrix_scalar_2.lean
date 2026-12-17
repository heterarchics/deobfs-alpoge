module
public import Proofs.weierstrass_eisenstein_invariants

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem commuting_matrix_is_scalar {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (period_pair_from_tau τ).lattice, α * ω ∈ (period_pair_from_tau τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : perm_preserves_agreement_sets X τ τ) : ∃ n : ℤ, X = n • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨-, hc⟩ := hX
  set α : ℂ := (X 1 0 : ℂ) * τ + X 1 1 with hα
  have h_pair_in_s_2 : α ∈ (period_pair_from_tau τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 1 1, X 1 0, by simp [period_pair_from_tau, hα]; ring⟩
  have pair_in_set : α * (τ : ℂ) ∈ (period_pair_from_tau τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 0 1, X 0 0, by simp [period_pair_from_tau, ← hc]; ring⟩
  obtain ⟨n, hn⟩ := hτ α fun ω hω => by
    obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hω
    have e : α * ((a : ℂ) * (period_pair_from_tau τ).ω₁ + b * (period_pair_from_tau τ).ω₂) =
        a • α + b • (α * (τ : ℂ)) := by simp [period_pair_from_tau]; ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ h_pair_in_s_2) (Submodule.smul_mem _ _ pair_in_set)
  have eval_sum_result : X 1 0 = 0 := by
    have := congrArg Complex.im hn
    simp [hα] at this
    exact this.resolve_right τ.im_pos.ne'
  have hd_one_one : X 1 1 = n := by
    have := congrArg Complex.re hn
    simp [hα, eval_sum_result] at this
    exact_mod_cast this
  rw [hn] at hc
  have h_val_bound_13 : X 0 0 = n := by
    have := congrArg Complex.im hc
    simp at this
    exact this.resolve_right τ.im_pos.ne'
  have height_zero_one_bound : X 0 1 = 0 := by
    have := congrArg Complex.re hc
    simp [h_val_bound_13] at this
    exact_mod_cast this
  refine ⟨n, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_val_bound_13, height_zero_one_bound, eval_sum_result, hd_one_one]

end valuation_height_bounds_4
