import Proofs.bounded_height_approximation
import Proofs.splitting_polynomial_conjecture

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

theorem implication_prop_b_asserted : degree_bounded_extension_from_main_hypotheses := by
  intro hL
  refine ⟨fun p => p.1 * p.2.factorial, by fun_prop, fun d s => ⟨d * s.factorial, rfl, ?_⟩⟩
  intro F _ _ _ hd b hb
  classical
  set S : Finset dual_algebraic_closure_Q := Finset.univ.image b with h_s_def_3
  have hS : ∀ (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q), ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj⟩ := hb.upper_range_set_is_closed γ i
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩
  obtain ⟨p, hp⟩ := main_result_130.ghost_is_polynomial_aeval hL.plain S hS
  have hsplit : (p.map (algebraMap F dual_algebraic_closure_Q)).Splits := IsAlgClosed.splits _
  set K : IntermediateField F dual_algebraic_closure_Q := IntermediateField.adjoin F (p.rootSet dual_algebraic_closure_Q) with hK
  have : Polynomial.IsSplittingField F K p :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F K := Normal.of_isSplittingField p
  have : FiniteDimensional F K := Polynomial.IsSplittingField.finiteDimensional K p
  have hroots : p.rootSet dual_algebraic_closure_Q = S := by
    rw [Polynomial.rootSet_def, Polynomial.aroots_def, hp, Polynomial.roots_prod_X_sub_C S]
    simp
  have zero_character_bounded_denominator : (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a).ne_zero
  have hsep : p.Separable := by
    rw [← Polynomial.separable_map (algebraMap F dual_algebraic_closure_Q), hp]
    refine (Polynomial.nodup_roots_iff_of_splits zero_character_bounded_denominator (IsAlgClosed.splits _)).1 ?_
    rw [Polynomial.roots_prod_X_sub_C S]
    exact S.nodup
  have : Fact (p.map (algebraMap F dual_algebraic_closure_Q)).Splits := ⟨hsplit⟩
  have total_coeff_degree : Module.finrank F K ≤ s.factorial := by
    rw [(Polynomial.IsSplittingField.algEquiv K p).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable hsep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p dual_algebraic_closure_Q)).trans ?_
    rw [Nat.card_perm]
    apply Nat.factorial_le
    rw [Nat.card_eq_card_toFinset, Set.toFinset_congr hroots, Finset.toFinset_coe]
    exact Finset.card_image_le.trans (by simp)
  have : FiniteDimensional ℚ K := Module.Finite.trans F K
  have : NumberField K := ⟨⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [← Module.finrank_mul_finrank ℚ F K]
    exact Nat.mul_le_mul hd total_coeff_degree
  · rintro a ⟨c, rfl⟩
    exact ⟨algebraMap F K c, (IsScalarTower.algebraMap_apply F K dual_algebraic_closure_Q c).symm⟩
  · intro i
    refine ⟨⟨b i, IntermediateField.subset_adjoin F _ ?_⟩, rfl⟩
    rw [hroots]
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  · intro γ
    refine ⟨((γ.restrictNormal K : K ≃ₐ[F] K) : K →+* K), fun a => ?_⟩
    exact AlgEquiv.restrictNormal_commutes γ K a

end bounded_height_framework.algebraic_independence_bounding
