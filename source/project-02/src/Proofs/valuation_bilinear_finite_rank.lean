import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm
import Proofs.integral_value_algebra

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace valuation_bilinear_form_formula

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem objective_function (N : finite_intermediate_fields Ω x) (y : N.1) (hy : (y : K) = x) : finrank Ω⟮y⟯ N.1 = finrank Ω⟮x⟯ N.1 := by
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  have h := IntermediateField.adjoin_map Ω {y} (IsScalarTower.toAlgHom Ω N.1 K)
  rw [Set.image_singleton, show IsScalarTower.toAlgHom Ω N.1 K y = x from hy] at h
  exact Algebra.finrank_eq_of_equiv_equiv ((Ω⟮y⟯.equivMap _).trans (equivOfEq h)).toRingEquiv (.refl _)
    (RingHom.ext fun _ => rfl)

theorem multiset_nil (hC : conjecture_bundle_reduced_basis_valuation) (hA : combined_axioms_bundle) (h_measure_bound_4 : height_and_divisor_axioms) (hx : transcendental_extension_setup Ω x) {B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ}
    (hB : bilinear_form_axioms L t x B) {S : Finset K} (hS : finset_nontrivial S) :
    Inter.has_integral_value (fun p : ring_hom_data Ω x => neg_log (S.sup p.1)) (-B (ef K t) (norm_of_finset K S)) := by
  have := hx.closed
  have hm := hA.mean Ω K x hx
  obtain ⟨N, -, hN, -⟩ := hm.level finite_intermediate_fields.app_bot S
  obtain ⟨hc, π, -, -, p1, p2, -⟩ := hm.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨S', rfl⟩ : ∃ S' : Finset N.1, S'.image (↑) = S :=
    ⟨S.preimage (↑) Subtype.val_injective.injOn, by
      rw [Finset.image_preimage, Finset.filter_true_of_mem fun a ha => ⟨⟨a, hN a ha⟩, rfl⟩]⟩
  have hS' : finset_nontrivial S' := by
    obtain ⟨_, h, h0⟩ := hS
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    exact ⟨s, hs, fun h => h0 (by simp [h])⟩
  have e := (hB.def_X N.1 ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl _ _ hS'.map_ne_x).fibre
  rw [objective_function N _ rfl] at e
  rw [linear_constraints.right hB (equivalent_characters.valuation_eventually_max (D' := norm_of_finset K S') fun V _ => by rw [valuation_of_integral_closure_eq_sup hS, valuation_of_integral_closure_eq_sup hS', Finset.sup_image]; rfl)]
  obtain ⟨s1, -, s2⟩ := (h_measure_bound_4 Ω N.1).1 S' hS'
  obtain ⟨q_bracket_bound, pm_identity⟩ := p2 ((-monomial_weight Ω S').mapRange Int.cast Int.cast_zero)
  have e1 : (fun p : ring_hom_data Ω x => neg_log ((S'.image (↑)).sup p.1)) =
      fun p => (-monomial_weight Ω S').mapRange Int.cast Int.cast_zero (π p) * p.stdBasis_x N := funext fun p => by
    obtain ⟨s, hs, h0, h⟩ := (s2 (π p)).2
    rw [Finsupp.mapRange_apply, Finsupp.neg_apply, ← h, ← p1]
    refine congrArg neg_log (le_antisymm (Finset.sup_le fun a ha => ?_) (Finset.le_sup (Finset.mem_image_of_mem _ hs)))
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    rcases eq_or_ne a 0 with rfl | h1
    · simp
    rw [← valuation_antitone_reduced_basis_valuation_3 (by simpa using h0) (by simpa using h1), p1, p1, h]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (((π p).iff_le_valuation h1).1 ((hC.valuation_ring_membership Ω _ _ _).1 (s1 a ha') _)))
      (hm.pair_AD_satisfies N p).1.le
  have := N.2
  have hp : (finrank Ω⟮x⟯ N.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine ⟨e1 ▸ q_bracket_bound, ?_⟩
  rw [e1, pm_identity, Finsupp.sum_mapRange_index (by simp), div_eq_iff hp, neg_mul, mul_comm, norm_of_finset, e, ← Int.cast_neg,
    ← divisor_data.valuation_neg_reduced_basis_valuation, divisor_data.degree_2, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  rfl

theorem top [IsAlgClosed K] (v : Valuation K ℝ≥0) {S : Finset K} (hS : finset_nontrivial S) :
    ∃ s, s ≠ 0 ∧ v s = S.sup v ∧ v.valuationSubring.valuation s = weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) v.valuationSubring := by
  obtain ⟨s, hs, e⟩ := valuation_of_integral_closure_attained (K := K) hS v.valuationSubring
  exact ⟨s, fun h => divisor_valuation_ne_zero (norm_of_finset K S) v.valuationSubring (by simp [← e, h]),
    le_antisymm (Finset.le_sup hs) (Finset.sup_le fun a ha =>
    (v.isEquiv_valuation_valuationSubring a s).2 ((valuation_of_element_le_integral_closure hS _ ha).trans_eq e.symm)), e⟩

end valuation_bilinear_form_formula

theorem base_implies_valuation_bilinear_form : base_implies_bilinear_form_valuation_formula := by
  intro ⟨hC, hA⟩ h_measure_bound_4 hSp L Ω K _ _ _ _ _ t x ht hx B hB D l hl
  have := hx.closed
  obtain ⟨S, T, hS, hT, e⟩ := hSp L Ω K t x ht hx D
  have h := ((valuation_bilinear_form_formula.multiset_nil hC hA h_measure_bound_4 hx hB hS).sub_2 (hA.mean Ω K x hx) (valuation_bilinear_form_formula.multiset_nil hC hA h_measure_bound_4 hx hB hT)).2
  rw [linear_constraints.right hB e.valuation_eventually_max, map_sub, show (fun p => neg_log (l p)) = _ from funext fun p => ?_, h]
  · ring
  obtain ⟨s, a0, a1, a2⟩ := valuation_bilinear_form_formula.top p.1 hS
  obtain ⟨s', index_three, exponential_size_bound, product_le_exponential⟩ := valuation_bilinear_form_formula.top p.1 hT
  rw [← hl p (s / s') (by rw [e _ fun c => p.b_algebraMap_le_one _, valuation_sub_div, map_div₀, a2, product_le_exponential]), ← a1, ← exponential_size_bound]
  exact (Inter.compose_valuation_with_log p.1).property_closed_under_division a0 index_three

end bounded_height_framework.scheme_height_bounds.integral_element_structure
