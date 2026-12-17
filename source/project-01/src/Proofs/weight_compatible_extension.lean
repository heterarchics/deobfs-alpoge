module

public import Proofs.probabilistic_independence_bounds_3
import Proofs.ultrafilter_limit_section

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (alg_closure p)} {Γ : Type} [Group Γ]

theorem fixed_point_free_extension_with_weight_compatibility (a : group_action_on_matroid Γ M) (V : M.F) (h : ∀ g, a.to_module_map g V = V) :
    ∃ (N : finite_strict_complete_distance.{0} (alg_closure p)) (d : finite_strict_complete_distance.submodule_morphism M N) (V' : N.F) (b : group_action_on_matroid Γ N), finite_strict_complete_distance.isometric_submodule_morphism d V V' ∧
      (∀ g, b.to_module_map g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (d.subring_of_pairs ι S) = d.subring_of_pairs ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        inner_product_def V (map_fiber_function p C z s) ≤ ∑ v ∈ C, inner_product_def V (z v) → d.to_module_map (map_fiber_function p C z s) = map_fiber_function p C (fun v => d.to_module_map (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, subring_of_pairs, r_equivariance_under_sl2z, fix, -⟩ := M.ultraproduct_invariant_subspace_preservation V (quotient_measure_bounds.toF a) h
  exact ⟨N, _, V', quotient_measure_bounds.mk_pair_from_sigma b, subring_of_pairs, fix, fun g ι _ S => (r_equivariance_under_sl2z g ι S).symm, fun C z s hz =>
    quotient_measure_bounds.ultrafilter_map_commutes_with_section C z s D U hD hz⟩
theorem weight_compatible_extension_exists (V : M.F) :
    ∃ (N : finite_strict_complete_distance.{0} (alg_closure p)) (d : finite_strict_complete_distance.submodule_morphism M N) (V' : N.F), finite_strict_complete_distance.isometric_submodule_morphism d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        inner_product_def V (map_fiber_function p C z s) ≤ ∑ v ∈ C, inner_product_def V (z v) → d.to_module_map (map_fiber_function p C z s) = map_fiber_function p C (fun v => d.to_module_map (z v)) s := by
  obtain ⟨N, d, V', -, subring_of_pairs, -, -, bot⟩ := fixed_point_free_extension_with_weight_compatibility (quotient_measure_bounds.mk_pair_from_sigma (finite_strict_complete_distance.group_action_on_matroid.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', subring_of_pairs, bot⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
