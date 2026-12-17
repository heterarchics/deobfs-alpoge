import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.exact_sequence_invariants
import Proofs.galois_unit_homomorphism
import Proofs.galois_unit_group_bounds
import Proofs.galois_rep_determinant
import Proofs.galois_valuation_equivariance

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem galois_ideal_factorization_formula (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    finite_kernel_image_at_n (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (galAction_preserves_S_unit_group S σ)) (Module.finrank K M) ∧
      rational_cardinality_ratio (endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (galAction_preserves_S_unit_group S σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / fiber_cardinality_over_ideal K M p : ℕ) : ℚ) * 2 ^ (complex_places_filter K M).card /
          Module.finrank K M := by
  classical
  have nonunit_preservation : σ ^ Module.finrank K M = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hle := minkowski_bound_le_norm_set (K := K) (M := M) S
  set σA := endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (image_of_oeM_units M) (galAction_preserves_integral_units σ) with h_sigma_2
  set alg_equiv_2 := endomorphism_on_additive_subgroup (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (galAction_preserves_S_unit_group S σ) with sigma_b_ne_zero
  set local_branch_valid := endomorphism_on_additive_quotient (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (image_of_oeM_units M) (galAction_preserves_S_unit_group S σ)
    (galAction_preserves_integral_units σ) with witt_vector_prop_2
  let f : Additive (image_of_oeM_units M) →+ Additive (unit_group_avoiding_ideals K M S) :=
    MonoidHom.toAdditive (Subgroup.inclusion hle)
  let g : Additive (unit_group_avoiding_ideals K M S) →+
      Additive (unit_group_avoiding_ideals K M S ⧸ (image_of_oeM_units M).subgroupOf (unit_group_avoiding_ideals K M S)) :=
    MonoidHom.toAdditive (QuotientGroup.mk' _)
  have hf : Function.Injective f := fun a b h => Subgroup.inclusion_injective hle h
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul y)
    exact ⟨Additive.ofMul b, hb⟩
  have hfg : Function.Exact f g := by
    intro y
    change QuotientGroup.mk' _ (Additive.toMul y) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      exact ⟨Additive.ofMul ⟨_, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (Additive.toMul a).2
  have hfσ : ∀ a, f (σA a) = alg_equiv_2 (f a) := fun a => rfl
  have h_succ_embedding : ∀ b, g (alg_equiv_2 b) = local_branch_valid (g b) := fun b => rfl
  have tower_growth_result : ∀ (k : ℕ) (b : Additive (unit_group_avoiding_ideals K M S)),
      ((Additive.toMul ((⇑alg_equiv_2)^[k] b) : unit_group_avoiding_ideals K M S) : Mˣ) =
        galois_unit_homomorphism K M (σ ^ k) (Additive.toMul b : unit_group_avoiding_ideals K M S) := by
    intro k b
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change galois_unit_homomorphism K M σ ((Additive.toMul ((⇑alg_equiv_2)^[k] b) : unit_group_avoiding_ideals K M S) : Mˣ) = _
      rw [ih]
      rfl
  have hB : alg_equiv_2 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun b => ?_
    change (⇑alg_equiv_2)^[Module.finrank K M] b = b
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [tower_growth_result, nonunit_preservation]
    rfl
  have hA : σA ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun a => hf ?_
    change f ((⇑σA)^[Module.finrank K M] a) = f a
    rw [(Function.Semiconj.iterate_right (f := f) hfσ (Module.finrank K M)) a]
    change (alg_equiv_2 ^ Module.finrank K M) (f a) = f a
    rw [hB]
    rfl
  have hC : local_branch_valid ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    change (⇑local_branch_valid)^[Module.finrank K M] (g b) = g b
    rw [← (Function.Semiconj.iterate_right (f := g) h_succ_embedding (Module.finrank K M)) b]
    change g ((alg_equiv_2 ^ Module.finrank K M) b) = g b
    rw [hB]
    rfl
  obtain ⟨h_good_sequence, h_a_le_bound⟩ := galois_rep_order_and_determinant σ hσ
  obtain ⟨hCf, quotient_group_bound⟩ := product_formula_finrank σ hσ S hS
  obtain ⟨hBf, h_b_ne_zero⟩ :=
    (short_exact_sequence_invariant_product σA alg_equiv_2 local_branch_valid (Module.finrank K M) f g hf hg hfg hfσ h_succ_embedding hA hB hC).1 h_good_sequence hCf
  refine ⟨hBf, h_b_ne_zero.trans ?_⟩
  rw [show rational_cardinality_ratio σA (Module.finrank K M) = _ from h_a_le_bound,
    show rational_cardinality_ratio local_branch_valid (Module.finrank K M) = _ from quotient_group_bound]
  ring

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
