module

public import Proofs.modular_action_structure
public import Proofs.empty_module_14
import Proofs.configuration_tail_error

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem valuation_filter_convergence_property.sieve_bound_inequality (Z : valuation_filter_convergence_property) (D : ∀ ℓ : Nat.Primes, Z.modular_action_structure ℓ) {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ)
    (U : ρ → Z.M.Sub Unit) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ)
    (hU : ∀ j, U j ∈ Z.instance_construction_modular_action_jacobian.step_family) (h0 : S 0 = matrix_step_filtration_foundations.singletons_iInf U)
    (hS : ∀ i : Fin n, S (i + 1) = S i ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun j => (v j i : ℚ)) ⊤) (hn : S n = ⊤) :
    ∃ w, doubly_stochastic_support (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => finite_strict_complete_distance.neg_log (U j)) fun i : Fin n => finite_strict_complete_distance.neg_log (S (i + 1)) - finite_strict_complete_distance.neg_log (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (D ℓ).R.T.rel ((D ℓ).T_structure_bundle.map_stab (S (i + 1)))
        ((D ℓ).T_structure_bundle.map_stab (S i) ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun j => v j i) (D ℓ).R.T.o) ≤
      ENNReal.ofReal (entropy_like_sum (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) := by
  choose x b hx e using hU
  obtain rfl : U = fun j => (Z.F (x j)).step (b j) := funext e
  have h : filtration_discrepancy_bounds.filtration_structure_filtration_discrepancy_bounds (fun j => Z.F (x j)) b v S := ⟨h0.trans (filtration_discrepancy_bounds.eq_identity_column_span _), hS, hn⟩
  obtain ⟨w, hw, le⟩ := filtration_discrepancy_bounds.exists_sharpener_witness (A := Finset Nat.Primes × Set.Ioi (0 : ℝ))
    (h.sum_decomposition_by_index Z.rep.mass).le
    (fun a => ∑ ℓ ∈ a.1, ENNReal.ofReal (Real.log ℓ) * filtration_discrepancy_bounds.matrix_discrepancy_sum (D ℓ) v S a.2)
    fun a ε hε => filtration_discrepancy_bounds.prime_sum_bound_filtration_discrepancy_bounds hx h a.2.2 D a.1 hε
  refine ⟨w, hw, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun P => le_of_tendsto (tendsto_finsetSum P fun ℓ _ =>
    ENNReal.Tendsto.const_mul (filtration_discrepancy_bounds.matrix_discrepancy_limit (D ℓ)) (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [eventually_gt_atTop 0] with ϑ h_threshold_pos using le (P, ⟨ϑ, h_threshold_pos⟩)

end entropy_decomposition_determinant
