import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.galois_unit_homomorphism

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

variable {M : Type} [Field M] [NumberField M]

private noncomputable def divisor_group_equiv_additive : Additive (𝓞 M)ˣ ≃+ Additive (image_of_oeM_units M) :=
  MulEquiv.toAdditive (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M))
    (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)))

private instance divisor_group_finite_rank : Module.Finite ℤ (Additive (image_of_oeM_units M)) :=
  Module.Finite.equiv (divisor_group_equiv_additive (M := M)).toIntLinearEquiv

private theorem divisor_group_rank_formula :
    Module.finrank ℤ (Additive (image_of_oeM_units M)) = Fintype.card (InfinitePlace M) - 1 := by
  rw [← (divisor_group_equiv_additive (M := M)).toIntLinearEquiv.finrank_eq, NumberField.Units.finrank_eq]
  rfl

theorem divisor_group_torsion_finite : Finite (AddCommGroup.torsion (Additive (image_of_oeM_units M))) := by
  refine Finite.of_injective (β := NumberField.Units.torsion M)
    (fun x => ⟨Additive.toMul ((divisor_group_equiv_additive (M := M)).symm x.1), ?_⟩) ?_
  · have h0 : IsOfFinAddOrder x.1 := x.2
    have h : IsOfFinAddOrder ((divisor_group_equiv_additive (M := M)).symm x.1) :=
      (divisor_group_equiv_additive (M := M)).symm.toAddMonoidHom.isOfFinAddOrder h0
    exact isOfFinAddOrder_ofMul_iff.mp h
  · intro x y hxy
    have h := congrArg (fun z : NumberField.Units.torsion M => Additive.ofMul z.1) hxy
    simp only [ofMul_toMul] at h
    exact Subtype.ext ((divisor_group_equiv_additive (M := M)).symm.injective h)

private theorem free_abelian_group_rank (W : Type) [Fintype W] [Nonempty W] :
    Module.finrank ℤ (degree_zero_divisors W) = Fintype.card W - 1 := by
  classical
  let s : (W → ℤ) →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun f : W → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).toIntLinearMap
  have hs : Function.Surjective s := by
    intro n
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨Pi.single w n, ?_⟩
    simp [s]
  have h1 := (LinearMap.ker s).finrank_quotient_add_finrank
  rw [(s.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  have hk : (LinearMap.ker s).toAddSubgroup = degree_zero_divisors W := by
    ext f
    simp [s, degree_zero_divisors]
  have e : degree_zero_divisors W ≃+ LinearMap.ker s := AddEquiv.addSubgroupCongr hk.symm
  rw [e.toIntLinearEquiv.finrank_eq]
  omega

theorem divisor_group_finite_index_range (ψ : degree_zero_divisors (InfinitePlace M) →+ Additive (image_of_oeM_units M))
    (hψ : ∀ f, IsOfFinAddOrder (ψ f) → f = 0) :
    (ψ.range ⊔ AddCommGroup.torsion (Additive (image_of_oeM_units M))).FiniteIndex := by
  have hinj : Function.Injective ψ.toIntLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact hψ f (by simp only [AddMonoidHom.coe_toIntLinearMap] at hf; rw [hf]; exact IsOfFinAddOrder.zero)
  let N := LinearMap.range ψ.toIntLinearMap
  have hN : Module.finrank ℤ N = Module.finrank ℤ (Additive (image_of_oeM_units M)) := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, free_abelian_group_rank, divisor_group_rank_formula]
  have hq := N.finrank_quotient_add_finrank
  rw [hN] at hq
  have zero_character_bounded_denominator : Module.finrank ℤ (Additive (image_of_oeM_units M) ⧸ N) = 0 := by omega
  have hfin : Finite (Additive (image_of_oeM_units M) ⧸ N) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp zero_character_bounded_denominator)
  have hR : N.toAddSubgroup = ψ.range := by
    ext x
    simp [N]
  have h_frobenius : Finite (Additive (image_of_oeM_units M) ⧸ N.toAddSubgroup) := hfin
  rw [hR] at h_frobenius
  have : ψ.range.FiniteIndex := (AddSubgroup.finiteIndex_iff_finite_quotient).mpr h_frobenius
  exact AddSubgroup.finiteIndex_of_le le_sup_left

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
