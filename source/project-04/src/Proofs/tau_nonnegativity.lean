module

public import Proofs.matroid_realization_struct
import Proofs.span_module_homomorphisms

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

theorem tau_type_nonempty : Nonempty τ.integer_matroid_realization := by
  classical
  choose M U mono level using fun p : Finset T × ℕ => tau_r_rank_valuation.exists_monotone_span_relation_rank τ p.1 p.2
  let 𝒰 : Ultrafilter (Finset T × ℕ) := Ultrafilter.of atTop
  have final : ∀ p, ∀ᶠ q in (𝒰 : Filter (Finset T × ℕ)), p ≤ q := fun p =>
    Ultrafilter.of_le atTop (eventually_ge_atTop p)
  obtain ⟨N, ψ, -, lim⟩ := finite_strict_complete_distance.exists_limit_preserving_relations_nonempty_intersection 𝒰 (fun p => (M p).todistance_structure_entropy_decomposition_determinant)
    ⟨fun n => {p | n ≤ p.2}, fun n => (final (∅, n)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_self _ (Set.mem_iInter.1 hp (p.2 + 1))⟩
  refine ⟨⟨N, fun l => ψ.app Unit (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule fun p => U p l),
    fun l l' h => ψ.mono (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_order_preserving_iff.2 fun p => mono p h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← tau_r_rank_valuation.span_commutes_with_hom, ← ψ.hom_commutes_with_pow, tau_r_rank_valuation.span_commutes_with_pi_lift, tau_r_rank_valuation.pi_lift_pow_commutes]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [final (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), ⌈φ⌉₊)] with p hp
  refine (level p φ ((Nat.le_ceil φ).trans (Nat.cast_le.2 hp.2)) v l (hp.1 ?_) fun i => hp.1 ?_).symm <;> simp
end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
