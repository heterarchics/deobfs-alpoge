import Proofs.dedekind_kernel_principal
import Proofs.hahn_series_ring_hom_5

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

theorem dedekind_domain_from_integrally_closed (c : pair_with_step_bound) {k : Type} [Field k] {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations k g} (hC : C.good_hypotheses)
    (hn : IsIntegrallyClosed C.ring) : IsDedekindDomain C.ring ∧ Algebra.FiniteType k C.ring := by
  let y : C.ring := ⟨C.f (2 * g + 1), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have hfin := (((c.height_with_iff.h_order_valuation k g C.ring).2 C hC rfl).2.2 (2 * g + 1) y
    ((c.height_with_iff.ring_span_char k g C hC).2.1 _ (Nat.le_succ _)) (Nat.succ_pos _)).1
  have hs : Function.Surjective (Polynomial.aeval (R := k) y).rangeRestrict := AlgHom.rangeRestrict_surjective _
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hfin
  have : IsPrincipalIdealRing (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have : Algebra.FiniteType k (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have hft : Algebra.FiniteType k C.ring := .trans this inferInstance
  exact ⟨(isDedekindDomain_iff _ (FractionRing C.ring)).2 ⟨inferInstance, Algebra.FiniteType.isNoetherianRing k _,
    .of_isIntegral (Polynomial.aeval (R := k) y).range _, (isIntegrallyClosed_iff _).1 hn⟩, hft⟩

theorem main_theorem_51 : prop_f_tensor_product_domain_implication := by
  intro c k _ _ g C hC hn L _ _ ρ
  obtain ⟨hV, -, -, hmem, -⟩ := (c.height_with_iff.ring_span_char k g C hC).2.2.2.2.2.1 L ρ
  obtain ⟨_, _⟩ := dedekind_domain_from_integrally_closed c hC hn
  refine iff_of_true ⟨(), by simp⟩ (((c.ideal_integral_closure_2 g).1 L _ hV).1.2 fun χ => ?_)
  let ι : C.ring →+* (C.map ρ).ring :=
    ((power_series_map_add_monoid_hom ρ).comp C.ring.val.toRingHom).codRestrict _ fun y => hmem y.1 y.2
  by_cases h : ∃ u ≠ 0, χ (ι u) = 0
  · refine dedekind_kernel_principal_mod_square ρ ι (fun a => Subtype.ext ?_) (top_le_iff.1 ?_) χ h
    · change (algebraMap k k⸨X⸩ a).map ρ = algebraMap L L⸨X⸩ (ρ a)
      rw [hahn_algebra_map_single_zero, hahn_algebra_map_single_zero]
      exact HahnSeries.map_single (ρ : ZeroHom k L)
    · refine (Algebra.adjoin_adjoin_coe_preimage (R := L) (s := Set.range (C.map ρ).f)).ge.trans
        (Algebra.adjoin_mono ?_)
      rintro x ⟨j, hj⟩
      exact ⟨⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, Subtype.ext hj⟩
  · refine kernel_principal_modulo_square c hC ρ χ fun u hu v frame_derivative_formula h0 => by_contra fun kernel_nonzero => h ⟨⟨u, hu⟩, ?_, ?_⟩
    · exact fun e => kernel_nonzero (congrArg Subtype.val e)
    · exact (congrArg χ (Subtype.ext frame_derivative_formula.symm)).trans h0

end bounded_height_framework.height_bound_conjectures_2.Field
