import Proofs.valuation_implication_chain_2
import Proofs.frobenius_derivation_stop
import Proofs.frobenius_transfer_monomial

set_option autoImplicit false
namespace valuation_derivation_bounds_2.nonvanishing_rank_stop
open derivation_approximation_framework
theorem opaque_subnamespace_nonvanishing_rank_result : valuation_derivation_bounds_2.nonvanishing_and_finite_rank_condition := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c
  refine ⟨fun η eta_pos => ?_, fun W V K ρ J perm_invariant_family_pointwise r h_vanishing_cardinality ch cl => ?_⟩
  · obtain ⟨h, e⟩ := c.gen η
    obtain ⟨β, hβ⟩ : ∃ β, h β ≠ 0 := by
      by_contra! z
      exact eta_pos (e.trans (Finset.sum_eq_zero fun α _ => by rw [z, zero_pow pp.ne_zero, zero_mul]))
    have := c.basis_enum h β
    rw [← e] at this
    refine ⟨∏ l, t l ^ (β (.inl l)).rev.1, fun i => (β (.inr i)).rev, fun z => hβ (this.symm.trans (Eq.trans (congrArg C ?_) z))⟩
    simp only [Fintype.prod_sum_type, Algebra.smul_def, map_prod, map_pow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨-, -, h4, h5, reduction_coordinate_height_dichotomy⟩ := is_fourier_type.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((transcendence_bounded_freeness.dual_pair_separation.J.chain_property f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨n, l, h⟩ := stop c.lin (fun a => D (.inl a)) h4 h5 reduction_coordinate_height_dichotomy perm_invariant_family_pointwise r h_vanishing_cardinality ch cl
  exact ⟨n, l, is_fourier_type.image_submodule_under_C c.lin _, fun _ ⟨g, m, e⟩ => e ▸ cl n l g m, fun g m => ⟨g, m, rfl⟩, (is_fourier_type.lead c.lin).2 h⟩
end valuation_derivation_bounds_2.nonvanishing_rank_stop
