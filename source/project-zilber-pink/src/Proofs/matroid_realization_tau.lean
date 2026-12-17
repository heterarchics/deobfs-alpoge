module
public import Proofs.matroid_realization_struct
import Proofs.submodule_span_approximation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace rank_function_structure_entropy_decomposition_determinant_2
variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T)

theorem tau_nonnegativity (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  tau_r_rank_valuation.tau_nonnegativity τ φ v l

theorem integer_matroid_realization_nonempty : Nonempty τ.integer_matroid_realization := by
  classical
  choose M U mono val using fun i : Finset T × ℝ => tau_r_rank_valuation.exists_monotone_submodule_relation τ i.1 i.2
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℝ))
  have tower_one_lower_bound : ∀ a, ∀ᶠ i in (𝒰 : Filter (Finset T × ℝ)), a ≤ i := fun a =>
    Ultrafilter.of_le _ (eventually_ge_atTop a)
  obtain ⟨N, ψ, -, lim⟩ := finite_strict_complete_distance.nonprincipal_ultraproduct_surjective_rel_tendsto 𝒰 (fun i => (M i).todistance_structure_entropy_decomposition_determinant)
    ⟨fun k : ℕ => {i | (k : ℝ) ≤ i.2}, fun k => (tower_one_lower_bound (∅, k)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun i hi => (exists_nat_gt i.2).elim fun k hk =>
        absurd (Set.mem_iInter.1 hi k) (not_le.2 hk)⟩
  refine ⟨⟨N, fun t => ψ.app Unit (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule fun i => U i t),
    fun a b h => ψ.mono (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_order_iff.2 fun i => mono i h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← tau_r_rank_valuation.span_map_hom_commute ψ v (fun k => matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule fun i => U i (l k)), tau_r_rank_valuation.span_commutes_with_pi, ← ψ.hom_map_pow,
    tau_r_rank_valuation.pi_pow_commutes]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  refine (tower_one_lower_bound (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), φ)).mono fun i h => ?_
  have hs : _ ⊆ i.1 := h.1
  refine (val i φ h.2 v l (hs (Finset.mem_insert_self _ _)) fun k => hs ?_).symm
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem l (Finset.mem_univ k))
end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
