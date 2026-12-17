module
public import Proofs.dense_approximation_lattice
import Proofs.three_way_shifted_sum
import Proofs.measure_independent_decomposition
import Proofs.convex_midpoint_identities

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_function_structure D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace zeta_function_structure

private theorem gauss_lemma_power_divisibility (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j' + i) with le | lt
    · exact (ih hj' le).mul p
    · have mid : j' + 1 ≤ n := by omega
      have step : cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ 1) (S.G γ n (j' + 1)) (S.G γ n j') :=
        S.sh γ n (j' + 1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact shifted_sum_trilinear.compose_relations_mul (S.S_G_is hγ hj) (S.S_G_is hγ mid) (S.S_G_is hγ hj').eqv (ih mid (by omega)) step

theorem gauss_lemma_power_times_chi (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') := (S.gauss_lemma_power_divisibility hγ hj hj' h).mul χ

theorem gauss_sum_composition_identity (hγ : approximation_transfer_3 p γ) (hj : j + 1 ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    proj_onto_config_range (submodule_transfer_map p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have sieve_bound : j ≤ n := j.le_succ.trans hj
  have hL : uniform_random_variable (submodule_transfer_map p (j + 1) ∘ E) := hE.comp (lift_map_is_injective hj)
  have low : submodule_transfer_map p j ∘ submodule_transfer_map p (j + 1) ∘ E = submodule_transfer_map p j ∘ E := funext fun ω => cast_zmod_transitive j.le_succ hj _
  have upper := shifted_sum_trilinear.measure_bound_recursive_step (D := D) (fun _ => hγ.1) hL ((S.Z_equiv γ (j + 1) hγ).eqv.holds_operator_norm_indicator_properties hL) (S.of_target γ _ _ hγ hL)
  rw [low, ← (S.of_target γ j _ hγ (hE.comp (lift_map_is_injective sieve_bound))).C_measure_equals.2.1] at upper
  have lower := (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed _).1 (config_range_nonempty_closed _).2 (S.G γ n (j + 1) E)).2.2.1 _ (S.S_G_in_truncation_image hγ sieve_bound hE)
  have sq := S.gram γ γ n _ _ E hγ hγ sieve_bound sieve_bound hE
  rw [min_self, inner_self_eq_norm_sq_normed_cone_structure_2] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj sieve_bound hE, min_eq_right j.le_succ, ← sq] at lower
  exact sc_butterfly_convolution.norm_eq_of_inequality upper lower

end zeta_function_structure
end entropy_decomposition_determinant.module_map_teichmuller
