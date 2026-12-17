module

public import Proofs.modular_action_finiteness
public import Proofs.empty_module_17
import Proofs.submodule_construction_lipschitz

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem normalization_structure.lattice_point_counting_bound_entropy_decomposition_determinant (Z : normalization_structure) (D : ∀ ℓ : Nat.Primes, Z.modular_action_structure ℓ) {ρ : Type} [Fintype ρ]
    [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.instance_construction_modular_action_jacobian.step_family) (h0 : S 0 = matrix_step_filtration_foundations.singletons_iInf U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, doubly_stochastic_support (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => finite_strict_complete_distance.theta_log_map (U j)) fun i : Fin n => finite_strict_complete_distance.theta_log_map (S (i + 1)) - finite_strict_complete_distance.theta_log_map (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n,
        (D ℓ).R.T.rel ((D ℓ).T_structure_bundle.conjugate_tau (S (i + 1)))
        ((D ℓ).T_structure_bundle.conjugate_tau (S i) ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (entropy_like_sum (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx hxb using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext hxb
  have run : filtration_discrepancy_bounds.filtration_structure_filtration_discrepancy_bounds (fun j => Z.F (x j)) b v S :=
    ⟨h0.trans (filtration_discrepancy_bounds.eq_span_identity _), hS, hn⟩
  obtain ⟨w, hw, hd⟩ := filtration_discrepancy_bounds.existence_of_zero_shift (run.sum_steps_eq_card Z.rep.mass).le
    (fun a : Finset Nat.Primes × ℝ => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) *
      filtration_discrepancy_bounds.matrix_discrepancy_sum (D ℓ) v S (Real.exp a.2))
    fun a _ hε => filtration_discrepancy_bounds.prime_sum_bound_existence hx run (Real.exp_pos _) D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun P => le_of_tendsto' (tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul
    ((filtration_discrepancy_bounds.main_sum_tendsto_limit (D ℓ)).comp Real.tendsto_exp_atTop) (.inr ENNReal.ofReal_ne_top))
    fun t => hd (P, t)
end entropy_decomposition_determinant
