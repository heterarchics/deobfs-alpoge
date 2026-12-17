import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module
open scoped Classical NNReal

theorem lattice_reduction_to_dimension_formula : implication_prop_a_b_to_c := by
  intro cl sk ev L _ S ε E γ T hε hγ hT h1 h2
  obtain ⟨t, ht, ho, hp, hc⟩ := group_weight_difference S.H_dominates_image S.count_in_N (fun β h => S.action_membership_equiv.2 h) (fun β _ => S.involution_is_identity β)
    (fun β h => S.mem_onepoint_image_iff.1 h) (fun β => β.1 ∉ T) fun β h => (em (β.1 ∈ T)).symm.imp_right (hT β h)
  have reg : ∀ β ∈ S.count_in_N, ∀ q : bounded_element_submodule L (E β.1), β.2.upper_tail_sup 0 (q.1 * γ β) := fun β h q => by
    simpa using β.2.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ((cl.valuation_ring_membership _ _ _ _).1 q.2 β.2) (Or.inr (hγ β h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (∀ i, bounded_element_submodule L (E i)) →ₗ[L] t → L, ∀ q β,
      Φ q β = β.1.2.val (q β.1.1 * γ β) - ε * (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1 * γ (S.H_dominates_image β)) := ⟨
    { toFun := fun q β => β.1.2.val (q β.1.1 * γ β) - ε * (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1 * γ (S.H_dominates_image β))
      map_add' := fun q q' => funext fun β => by
        have a := fun δ h => valuation_subring_data_reduced_basis_valuation.val_add_height_bound_valuation_framework _ cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx (reg δ h (q _)) (reg δ h (q' _))
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, a _ (ht β.2), a _ (S.action_membership_equiv.2 (ht β.2))]
        ring
      map_smul' := fun c q => funext fun β => by
        have a := fun δ h => valuation_subring_data_reduced_basis_valuation.smul_fst_commutes _ cl c (reg δ h (q _))
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_mul_assoc, a _ (ht β.2), a _ (S.action_membership_equiv.2 (ht β.2)),
          RingHom.id_apply, smul_eq_mul]
        ring }, fun _ _ => rfl⟩
  let ι : (∀ i, bounded_element_submodule L (E i)) →ₗ[L] ∀ i, S.K i := .pi fun i => (bounded_element_submodule L (E i)).subtype ∘ₗ .proj i
  have inj : Function.Injective ι := fun q q' h => funext fun i => Subtype.ext (congrFun h i)
  have ker : S.affine_line_cover_data ε E γ = (LinearMap.ker Φ).map ι := by
    ext q
    refine ⟨fun h => ⟨fun i => ⟨q i, h.1 i⟩, funext fun β => (hΦ _ _).trans (sub_eq_zero.2 (h.2 β (ht β.2))), rfl⟩,
      ?_⟩
    rintro ⟨q, hq, rfl⟩
    have h0 : ∀ β ∈ t, β.2.val (q β.1 * γ β) = ε * (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1 * γ (S.H_dominates_image β)) := fun β c =>
      sub_eq_zero.1 ((hΦ q ⟨β, c⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
    refine ⟨fun i => (q i).2, fun β hβ => ?_⟩
    change β.2.val (q β.1 * γ β) = ε * (S.H_dominates_image β).2.val (q (S.H_dominates_image β).1 * γ (S.H_dominates_image β))
    by_cases c : β ∈ t
    · exact h0 β c
    · rw [h0 (S.H_dominates_image β) (by simpa [c] using ho β hβ), S.involution_is_identity, ← mul_assoc, hε, one_mul]
  have on : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun c => by
    have : ∀ i, ∃ q ∈ bounded_element_submodule L (E i), ∀ P, ⟨i, P⟩ ∈ S.count_in_N →
        P.val (q * γ ⟨i, P⟩) = if h : (⟨i, P⟩ : S.dependent_pair_type) ∈ t then c ⟨_, h⟩ else 0 := fun i => by
      by_cases hi : i ∈ T
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [dif_neg fun h => hp _ h hi, zero_mul, P.val_eq_zero_iff_nonunit cl (P.zero_base_valuation_arithmetic_laurent_series 0)]
        exact P.zero_base_valuation_arithmetic_laurent_series 1
      · obtain ⟨Z, morphism_evaluation_at_points, cd⟩ : ∃ Z : Finset (valuation_subring_data_reduced_basis_valuation L (S.K i)), (∀ P, P ∈ Z ↔ ⟨i, P⟩ ∈ S.count_in_N) ∧ Z.card = S.val i := by
          refine ⟨S.count_in_N.preimage (@Sigma.mk _ (fun i => valuation_subring_data_reduced_basis_valuation L (S.K i)) i) sigma_mk_injective.injOn,
            fun P => Finset.mem_preimage, ?_⟩
          rw [Finset.card_preimage, galois_frame_structure.val]
          exact congrArg Finset.card (Finset.ext fun β => by simp [Set.range_sigmaMk])
        have eval_one_neg_three_sum_twelve := (sk L S).1 i
        have eval_one_plus_three_sum_twelve := h2 i hi
        obtain ⟨q, hq, h⟩ := ev L _ (E i) Z (fun P => γ ⟨i, P⟩)
          (fun P => if h : (⟨i, P⟩ : S.dependent_pair_type) ∈ t then c ⟨_, h⟩ else 0) (fun P h => hγ ⟨i, P⟩ ((morphism_evaluation_at_points P).1 h)) (by omega)
        exact ⟨q, hq, fun P hP => h P ((morphism_evaluation_at_points P).2 hP)⟩
    choose q hq h using this
    refine ⟨fun i => ⟨q i, hq i⟩, funext fun β => ?_⟩
    rw [hΦ, h _ _ (ht β.2), h _ _ (S.action_membership_equiv.2 (ht β.2)), dif_pos β.2, dif_neg ((ho _ (ht β.2)).1 β.2), mul_zero,
      sub_zero]
  have := fun i => cl.h_finite_dim_7 L _ (E i)
  have e1 := Φ.finrank_range_add_finrank_ker
  rw [on, finrank_top, finrank_pi, Fintype.card_coe, finrank_pi_fintype] at e1
  rw [ker, Submodule.span_eq, ← (Submodule.equivMapOfInjective ι inj _).finrank_eq]
  have e2 : ∀ i, 2 * (E i).degree_2 - S.d i = 2 * finrank L (bounded_element_submodule L (E i)) - S.val i := fun i => by
    have eval_one_neg_three_sum_twelve := (sk L S).1 i
    rw [cl.finrank_degree L _ (E i) ((em (i ∈ T)).elim (h1 i) fun h => by have := h2 i h; omega)]
    omega
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    S.sum_vals_eq_card]
  omega

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
