module
public import Proofs.filtration_complement_element
import Proofs.shifted_sum_associativity_2
import Proofs.entropy_independence
import Proofs.finset_sum_binary_operation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace zeta_measure_structure

private theorem gauss_lemma_divisibility_pure_power (hγ : polynomial_function_family p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => simpa using S.sh γ n j j' 0 hγ hj hj' (by simpa using h)
  | succ i ih =>
    have hk : min (j' + 1) n ≤ n := min_le_right _ _
    have low := ih hk (by omega)
    rw [pow_succ]
    exact shifted_sum_trilinear.transitivity_of_relation (S.G_satisfies_property hγ hj) (S.G_satisfies_property hγ hk) (S.G_satisfies_property hγ hj').eqv low
      (by simpa using S.sh γ n _ j' 1 hγ hk hj' (by simp))

theorem gauss_lemma_divisibility_general (hγ : polynomial_function_family p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') :=
  (S.gauss_lemma_divisibility_pure_power hγ hj hj' h).mul χ

theorem gauss_lemma_precomposition (hγ : polynomial_function_family p γ) (hj : j + 1 ≤ n) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    preserves_truncation (truncated_composition_in_kernel p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hL : proper_analytic_action_data (truncated_composition_in_kernel p (j + 1) ∘ E) := hE.comp (reduction_injective_probabilistic_independence_bounds hj)
  have diag_conjugator_low_eigenvalue : truncated_composition_in_kernel p j ∘ (truncated_composition_in_kernel p (j + 1) ∘ E) = truncated_composition_in_kernel p j ∘ E :=
    funext fun ω => reduction_transitive_probabilistic_independence_bounds j.le_succ hj (E ω)
  have le := shifted_sum_trilinear.height_inequality_bound_shifted_sum_trilinear (D := D) (γ := fun _ => γ) (fun _ => hγ.1) hL
    ((S.Z_is_equivalence γ (j + 1) hγ).eqv.span_implies hL) (S.Z_satisfies_relation γ (j + 1) _ hγ hL)
  rw [diag_conjugator_low_eigenvalue, ← (S.Z_satisfies_relation γ j _ hγ (hE.comp (reduction_injective_probabilistic_independence_bounds (by omega)))).measure_m_equals_opaque_constant.2.1] at le
  have ge := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (truncated_composition_in_kernel p j ∘ E)).1 (fixed_set_of_cocycle_nonempty_closed _).2
    (S.G γ n (j + 1) E)).2.2.1 _ (S.g_is_in_cone hγ (by omega) hE)
  have gram := S.gram γ γ n (j + 1) j E hγ hγ hj (by omega) hE
  have sq := S.gram γ γ n j j E hγ hγ (by omega) (by omega) hE
  rw [min_eq_right j.le_succ] at gram
  exact sc_butterfly_convolution.norm_equality_from_bound le (by rw [← norm_sq_eq_sq_norm, sq, min_self, ← gram]; exact ge)

end zeta_measure_structure
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller
