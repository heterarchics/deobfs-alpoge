module
public import Proofs.filtration_complement_evaluation
import Proofs.shifted_sum_associativity
import Proofs.entropy_frobenius_decomposition
import Proofs.convex_set_binary_op

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace zeta_measure_structure

private theorem gauss_lemma_divisibility_pure_power (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => simpa using S.sh γ n j j' 0 hγ hj hj' (by simpa using h)
  | succ i ih =>
    have hk : min (j' + 1) n ≤ n := min_le_right _ _
    have low := ih hk (by omega)
    rw [pow_succ]
    exact shifted_sum_trilinear.transitivity_of_relation (S.G_satisfies_property hγ hj) (S.G_satisfies_property hγ hk) (S.G_satisfies_property hγ hj').eqv low
      (by simpa using S.sh γ n _ j' 1 hγ hk hj' (by simp))

theorem gauss_lemma_divisibility_general (hγ : approximation_transfer_3 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') :=
  (S.gauss_lemma_divisibility_pure_power hγ hj hj' h).mul χ

theorem gauss_lemma_precomposition (hγ : approximation_transfer_3 p γ) (hj : j + 1 ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    preserves_truncation (residual_map p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hL : uniform_random_variable (residual_map p (j + 1) ∘ E) := hE.comp (reduction_injective_probabilistic_independence_bounds hj)
  have ideal_restriction_norm_bound : residual_map p j ∘ (residual_map p (j + 1) ∘ E) = residual_map p j ∘ E :=
    funext fun ω => reduction_transitive_probabilistic_independence_bounds j.le_succ hj (E ω)
  have le := shifted_sum_trilinear.height_inequality_bound_shifted_sum_trilinear (D := D) (γ := fun _ => γ) (fun _ => hγ.1) hL
    ((S.output_satisfies γ (j + 1) hγ).eqv.span_implies hL) (S.Z_satisfies_relation γ (j + 1) _ hγ hL)
  rw [ideal_restriction_norm_bound, ← (S.Z_satisfies_relation γ j _ hγ (hE.comp (reduction_injective_probabilistic_independence_bounds (by omega)))).pushforward_measure.2.1] at le
  have ge := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (residual_map p j ∘ E)).1 (fixed_set_of_cocycle_nonempty_closed _).2
    (S.G γ n (j + 1) E)).2.2.1 _ (S.g_is_in_cone hγ (by omega) hE)
  have gram := S.gram γ γ n (j + 1) j E hγ hγ hj (by omega) hE
  have sq := S.gram γ γ n j j E hγ hγ (by omega) (by omega) hE
  rw [min_eq_right j.le_succ] at gram
  exact sc_butterfly_convolution.eq_of_norm_sum_le_inner le (by rw [← norm_sq_eq_sq_norm, sq, min_self, ← gram]; exact ge)

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
