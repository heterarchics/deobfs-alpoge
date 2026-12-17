import Proofs.transcendental_degree_conjectures
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

open Module IntermediateField
open scoped Classical

theorem transcendental_rank_bound_conjecture_implication : extended_scheme_implies_transcendental_rank_bound := by
  intro extended_scheme_structure_instance k F E _ _ _ _ _ _ _ j t ht
  have hC := extended_scheme_structure_instance.def_X
  letI : Algebra F E := (j : F →+* E).toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (j.commutes c).symm)
  have evaluate_at_onepoint : FiniteDimensional F E := by
    let L : IntermediateField k E := j.fieldRange
    have hL : L ≠ ⊥ := by
      intro hbot
      obtain ⟨x1, hx1, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := F)
      have hm : j x1 ∈ L := ⟨x1, rfl⟩
      rw [hbot] at hm
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hm
      have h1 : j x1 = j (algebraMap k F c) := by rw [j.commutes, hc]
      have h2 : x1 = algebraMap k F c := (RingHom.injective (j : F →+* E)) h1
      exact hx1 (h2 ▸ isAlgebraic_algebraMap c)
    obtain ⟨-, hfin⟩ := hC.intermediate_field k E L hL
    let e : F ≃ₐ[k] L := AlgEquiv.ofInjectiveField j
    letI : Algebra F L := ((e : F ≃+* L) : F →+* L).toAlgebra
    have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (fun f => rfl)
    have : Module.Finite F L := Module.Finite.of_surjective (Algebra.linearMap F L) e.surjective
    exact Module.Finite.trans L E
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hC.multiplicative_to_additive_valuation
  have hK0 := hC.trivial_on_base
  have morphism_evaluation_at_points := hC.valuation_finite_support_3
  have hV := hC.val_residue_approx
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have t_not_in_image : ∀ c : k, t ≠ algebraMap k E c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  have := hC.infinitely_many_valuations_2 k F
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset
    (((morphism_evaluation_at_points k E t height_of_finite_family_nonneg).toFinset).image (fun Q : valuation_subring_data_reduced_basis_valuation k E => Q.restrict_2 F))
  have hreg : ∀ Q : valuation_subring_data_reduced_basis_valuation k E, Q.restrict_2 F = P0 → Q.upper_tail_sup 0 t := by
    intro Q hQ
    have h1 : Q.to_fin_conversion t = 0 := by
      by_contra h2
      exact hP0 (Finset.mem_image.2 ⟨Q, (Set.Finite.mem_toFinset _).2 h2, hQ⟩)
    exact Or.inr h1.symm.le
  obtain ⟨S0, hS0, hsum⟩ := hC.place_split_sum_eq_deg k F E P0
  have kernel_nonzero : ∑ Q ∈ S0, Q.restricted_degree F ≠ 0 := by rw [hsum]; exact Module.finrank_pos.ne'
  obtain ⟨vandermonde_and_nonvanishing, h_log_height_nonneg_2⟩ := Finset.nonempty_of_sum_ne_zero kernel_nonzero
  have submodule_vanishing : vandermonde_and_nonvanishing.restrict_2 F = P0 := (hS0 vandermonde_and_nonvanishing).2 h_log_height_nonneg_2
  set c := vandermonde_and_nonvanishing.val t with h_c_def_4
  set t' := t - algebraMap k E c with h_t_def_3
  have h_t_prime_ne_zero : t' ≠ 0 := fun h => t_not_in_image c (sub_eq_zero.1 h)
  have h_not_in_image : ∀ c' : k, t' ≠ algebraMap k E c' := by
    intro c' h
    apply t_not_in_image (c' + c)
    rw [map_add, ← h, sub_add_cancel]
  have h_upper_tail_sup_7 : ∀ Q : valuation_subring_data_reduced_basis_valuation k E, Q.restrict_2 F = P0 → Q.upper_tail_sup 0 t' :=
    fun Q hQ => Q.val_sub_valuation_algebraic_properties_3 hM hA (hreg Q hQ) (Q.zero_algebraMap hK0 c)
  have h_upper_tail_sup : vandermonde_and_nonvanishing.upper_tail_sup 1 t' := vandermonde_and_nonvanishing.val_residue_exists hV (hreg vandermonde_and_nonvanishing submodule_vanishing)
  set x := Algebra.norm F t' with h_x_def
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.2 h_t_prime_ne_zero
  choose S hS add_order_eq_n using fun P : valuation_subring_data_reduced_basis_valuation k F => hC.norm_decomp_sum_val k F E P t' h_t_prime_ne_zero
  have hpos : 1 ≤ P0.to_fin_conversion x := by
    rw [add_order_eq_n P0]
    have hnn : ∀ Q ∈ S P0, 0 ≤ Q.to_fin_conversion t' :=
      fun Q hQ => (Q.iff_le_valuation h_t_prime_ne_zero).1 (h_upper_tail_sup_7 Q ((hS P0 Q).2 hQ))
    have h_vandermonde_in_sp0 : vandermonde_and_nonvanishing ∈ S P0 := (hS P0 vandermonde_and_nonvanishing).1 submodule_vanishing
    calc (1 : ℤ) ≤ vandermonde_and_nonvanishing.to_fin_conversion t' := (vandermonde_and_nonvanishing.iff_le_valuation h_t_prime_ne_zero).1 h_upper_tail_sup
      _ ≤ ∑ Q ∈ S P0, Q.to_fin_conversion t' := Finset.single_le_sum hnn h_vandermonde_in_sp0
  have x_not_in_range : ∀ c' : k, x ≠ algebraMap k F c' := by
    intro c' h
    by_cases hc' : c' = 0
    · exact hx0 (by rw [h, hc', map_zero])
    · have h1 := hK0 k F P0 c' hc'
      rw [← h] at h1
      omega
  obtain ⟨D, hD⟩ := hC.exists_derivation_unit k F x x_not_in_range
  refine ⟨⟨x, D, hD⟩, ?_⟩
  show finrank k⟮x⟯ F ≤ finrank k⟮t⟯ E
  obtain ⟨-, hpx⟩ := hC.derivation_negativity_degree k F x x_not_in_range
  obtain ⟨-, existence_special_eigenvector⟩ := hC.derivation_negativity_degree k E t' h_not_in_image
  have hadj : (k⟮t'⟯ : IntermediateField k E) = k⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ c)
    · rw [adjoin_simple_le_iff]
      have h1 := add_mem (mem_adjoin_simple_self k t') (IntermediateField.algebraMap_mem k⟮t'⟯ c)
      rwa [h_t_def_3, sub_add_cancel] at h1
  have key : (property_closed_under_division k x).derivation_negativity_degree ≤ (property_closed_under_division k t').derivation_negativity_degree := by
    simp only [divisor_data.derivation_negativity_degree, Finsupp.sum]
    have mixed_sub : ∑ P ∈ (property_closed_under_division k x).support, max 0 (-(property_closed_under_division k x P)) ≤
        ∑ P ∈ (property_closed_under_division k x).support, ∑ Q ∈ S P, max 0 (-Q.to_fin_conversion t') := by
      apply Finset.sum_le_sum
      intro P _
      rw [valuation_agrees_with morphism_evaluation_at_points hx0 P, add_order_eq_n P]
      apply max_le
      · exact Finset.sum_nonneg (fun Q _ => le_max_left _ _)
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun Q _ => le_max_right _ _)
    have hdisj : ((property_closed_under_division k x).support : Set (valuation_subring_data_reduced_basis_valuation k F)).PairwiseDisjoint S := by
      intro P _ P' _ kernel_nonzero
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ hQ'
      exact kernel_nonzero (((hS P Q).2 hQ).symm.trans ((hS P' Q).2 hQ'))
    rw [← Finset.sum_biUnion hdisj] at mixed_sub
    refine mixed_sub.trans ?_
    have h_filter_eq := Finset.sum_filter_of_ne (s := (property_closed_under_division k x).support.biUnion S)
      (f := fun Q => max 0 (-Q.to_fin_conversion t')) (p := fun Q => Q ∈ (property_closed_under_division k t').support) (by
        intro Q _ hQ
        rw [Finsupp.mem_support_iff, valuation_agrees_with morphism_evaluation_at_points h_t_prime_ne_zero Q]
        intro h0
        rw [h0] at hQ
        simp at hQ)
    rw [← h_filter_eq]
    calc _ ≤ ∑ Q ∈ (property_closed_under_division k t').support, max 0 (-Q.to_fin_conversion t') :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => (Finset.mem_filter.1 hQ).2)
            (fun Q _ _ => le_max_left _ _)
      _ = ∑ Q ∈ (property_closed_under_division k t').support, max 0 (-(property_closed_under_division k t' Q)) :=
          Finset.sum_congr rfl (fun Q _ => by rw [valuation_agrees_with morphism_evaluation_at_points h_t_prime_ne_zero Q])
  rw [← hadj]
  have h := key
  rw [hpx, existence_special_eigenvector] at h
  exact_mod_cast h

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable
