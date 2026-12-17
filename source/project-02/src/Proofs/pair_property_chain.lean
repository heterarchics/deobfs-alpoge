import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module
open scoped Classical NNReal

theorem pair_property_chain_to_ac : prop_chain_to_ac := by
  intro grothendieck_group K product_gaussian_measure reindex_multiset_element valuation_subalgebra_aeval L Ω F _ _ _ _ _ _ t ht X b S M hP s G T Z y hs hG hT hg hn hy
  have cl := grothendieck_group.def_X
  have index_three : ∀ β ∈ S.count_in_N, M.map_stab s G β ≠ 0 := fun β hβ => by
    have : M.v β.1 ((s β.1)⁻¹ • G β) = 1 := by
      rw [hP.tocompatible_valuation_axioms.val_smul_valuation_order_reduction, (hG β hβ).2, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
    exact (hP.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one this.le).1 this
  have ex : ∀ i, ∃ E : divisor_data L (S.K i), (∀ P, ⟨i, P⟩ ∈ S.count_in_N → E P = P.to_fin_conversion (M.map_stab s G ⟨i, P⟩)) ∧
      (∀ P, ⟨i, P⟩ ∉ S.count_in_N → (i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0) ∧ P.upper_tail_sup (-E P) (y i)) ∧
      (i ∉ T → S.d i < E.degree_2) := fun i => by
    obtain ⟨E, hE⟩ : ∃ E : divisor_data L (S.K i), ∀ P, E P =
        if ⟨i, P⟩ ∈ S.count_in_N then P.to_fin_conversion (M.map_stab s G ⟨i, P⟩) else max 0 (-P.to_fin_conversion (y i)) := by
      have fin : {P : valuation_subring_data_reduced_basis_valuation L (S.K i) | P.to_fin_conversion (y i) ≠ 0}.Finite := by
        by_cases h : y i = 0
        · simp [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero]
        · exact cl.valuation_finite_support_3 _ _ _ h
      refine ⟨_, divisor_data.finite_support_sum_eval _ ((fin.union (S.count_in_N.finite_toSet.preimage
        (sigma_mk_injective (β := fun i => valuation_subring_data_reduced_basis_valuation L (S.K i)) (i := i)).injOn)).subset fun P hP => ?_)⟩
      rw [Function.mem_support] at hP
      split_ifs at hP with c
      exacts [Or.inr c, Or.inl fun h => hP (by simp [h])]
    have z : ∀ P, ⟨i, P⟩ ∉ S.count_in_N → i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0 := fun P h h' => by
      rw [hE, if_neg h]
      rcases hy _ h h' with c | c
      · simp [show y i = 0 from c, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero]
      · exact max_eq_left (neg_nonpos.2 c)
    by_cases hi : i ∈ T
    · refine ⟨E, fun P h => by rw [hE, if_pos h], fun P h => ⟨z P h, Or.inr ?_⟩, fun h => absurd hi h⟩
      rw [hE, if_neg h]
      omega
    obtain ⟨Q, hQ, hQ'⟩ := (S.non_ramified_polynomials_infinite cl.infinitely_many_valuations_2 i).exists_notMem_finite
      (Z.finite_toSet.preimage (sigma_mk_injective (β := fun i => valuation_subring_data_reduced_basis_valuation L (S.K i)) (i := i)).injOn)
    refine ⟨E + Finsupp.single Q (|S.d i - E.degree_2| + 1), fun P h => ?_, fun P h => ⟨fun h' => ?_, Or.inr ?_⟩,
      fun _ => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ (c ▸ h), hE, if_pos h, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ' (c ▸ h'.resolve_left hi), z P h h', add_zero]
    · have := abs_nonneg (S.d i - E.degree_2)
      rw [Finsupp.add_apply, hE, if_neg h, Finsupp.single_apply]
      split_ifs <;> omega
    · have := le_abs_self (S.d i - E.degree_2)
      rw [divisor_data.add_is_additive, divisor_data.degree_2.eq_1 (Finsupp.single _ _), Finsupp.sum_single_index rfl]
      omega
  choose E weighted_finsupp_sum_def E2 lie_adjugation_intertwining using ex
  obtain ⟨D, d1, d2, d3, two_le_W3_two_pow_2⟩ := valuation_subalgebra_aeval L Ω F t ht X b S M hP s G E hs fun β hβ =>
    ⟨(hG β hβ).1, (hG β hβ).2, (weighted_finsupp_sum_def _ _ hβ).symm⟩
  have e1 := product_gaussian_measure L S 1 E (M.map_stab s G) T (one_mul 1) (fun β hβ => ⟨index_three β hβ, (weighted_finsupp_sum_def _ _ hβ).symm⟩) hT (fun i hi => by
    convert hg i hi
    rw [divisor_data.degree_2, Finsupp.sum_of_support_subset _ (s := S.count_in_N.preimage (Sigma.mk i) sigma_mk_injective.injOn)
      (fun P h => Finset.mem_preimage.2 (by_contra fun c => Finsupp.mem_support_iff.1 h ((E2 i P c).1 (Or.inl hi))))
      _ (by simp), Finset.sum_congr rfl fun P h => weighted_finsupp_sum_def i P (Finset.mem_preimage.1 h),
      Finset.sum_preimage' (Sigma.mk i) _ _ fun β : S.dependent_pair_type => β.2.to_fin_conversion (M.map_stab s G β)]
    congr 1
    ext β
    simp [Set.range_sigmaMk]) lie_adjugation_intertwining
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← d1, K.degree L Ω F t ht X b S M hP] at e1
  have e2 := cl.linear_dim_growth Ω F X D
  have smul_2 : ∀ (q : F) i, q * algebraMap Ω F (s i) = s i • q := fun q i => by rw [mul_comm, Algebra.smul_def]
  have fin : Module.Finite L (Submodule.span L (S.affine_line_cover_data 1 E (M.map_stab s G))) := by
    have : Module.Finite L (Submodule.pi Set.univ fun i => bounded_element_submodule L (E i)) :=
      Module.Finite.iff_fg.2 (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 (cl.h_finite_dim_7 _ _ _))
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => bounded_element_submodule L (E i))
      (Submodule.span_le.2 fun q hq i _ => hq.1 i)
  obtain ⟨a, ha, h⟩ := (reindex_multiset_element L Ω F t ht X b S M hP (fun i => algebraMap Ω F (s i)) (bounded_element_submodule Ω D) _
    (fun h => hs S.pos.some (by simpa using congrFun h _)) (cl.h_finite_dim_7 _ _ _) fin fun q hq frame_derivative_formula => by
      simp only [smul_2] at frame_derivative_formula ⊢
      exact Submodule.subset_span (two_le_W3_two_pow_2 q hq frame_derivative_formula)).2 (by omega) y (Submodule.subset_span
    ⟨fun i => (cl.valuation_ring_membership _ _ _ _).2 fun P => by
      by_cases c : (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N
      · refine (eq_or_ne _ 0).imp_right fun h0 => ?_
        have := (hn _ c).1
        rw [valuation_subring_data_reduced_basis_valuation.iff_le_valuation _ (mul_ne_zero h0 (index_three _ c)), cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ h0 (index_three _ c)] at this
        rwa [weighted_finsupp_sum_def i P c, neg_le_iff_add_nonneg]
      · exact (E2 i P c).2, fun β hβ => by rw [one_mul, (hn β hβ).2]⟩)
  rw [cl.valuation_ring_membership] at ha
  refine ⟨a, by simpa only [smul_2] using h, fun β hβ x hx => ?_, fun β hβ h' x hx => ?_⟩
  · simpa using x.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (ha x) (Or.inr (d2 β hβ x hx).le)
  · obtain rfl : M.sp x = β := hx.elim id fun h => h.trans (S.not_mem_ramification_iff_fixed.1 hβ)
    simpa [d3 x hβ ((E2 _ _ hβ).1 h')] using ha x

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
