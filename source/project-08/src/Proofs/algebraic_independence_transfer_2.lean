module
public import Proofs.degree_transfer_hierarchy

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

namespace matroid_extension

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hgg : g ≤ g')
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨total_coeff_degree, hsum⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  exact ⟨H, hH, ⟨total_coeff_degree.trans hgg, hsum.trans (Nat.pow_le_pow_right two_pos hgg)⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem interpolated_element_is_algebraic {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {x : K} {g : ℕ} (h : bounded_dependence_with_constant g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  by_contra hx
  have hind := (hy.option_iff_transcendental x).mpr hx
  have is_unit_preserved_under_ring_map : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    apply hind
    rw [map_zero, aeval_map_algebraMap]
    exact homogeneous_form_eval_diophantine_approximation_main_2
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (is_unit_preserved_under_ring_map.trans (map_zero _).symm))

theorem cardinality_bound_independent_families {τ ι K : Type} [Fintype τ] [Fintype ι] [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {z : ι → K} (hz : AlgebraicIndependent ℚ z)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z i)) : Fintype.card ι ≤ Fintype.card τ := by
  have hsub : Set.range z ⊆ (AlgebraicIndependent.matroid ℚ K).closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact halg i
  have hle := (AlgebraicIndependent.matroid_indep_iff.mpr hz.to_subtype_range).encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, hz.injective.encard_range] at hle
  have hle' := hle.trans ((AlgebraicIndependent.matroid ℚ K).eRk_le_encard _)
  rw [hy.injective.encard_range, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at hle'
  exact_mod_cast hle'

end matroid_extension

open matroid_extension in
theorem degree_transfer_for_shifted_sequence_bounded_complexity_framework_3 : bounded_dependence_growth := by
  intro G hG E g τ' _ y' x hcard weighted_monomial_function hx
  obtain ⟨hτ, hτ', hy'⟩ := weighted_monomial_function
  refine hG E (g + 1) (Option τ') (fun o => o.elim x y') ⟨by omega, by simp; omega, ?_⟩ ?_
  · rintro (_ | i)
    · exact approximation_monotone_in_degree_approximation_ring_operations (Nat.le_succ g) hx
    · exact approximation_monotone_in_degree_approximation_ring_operations (Nat.le_succ g) (hy' i)
  · intro hind
    have h := cardinality_bound_independent_families E.indep hind (by
      rintro (_ | i)
      · exact interpolated_element_is_algebraic E.indep hx
      · exact interpolated_element_is_algebraic E.indep (hy' i))
    simp only [Fintype.card_option] at h
    omega

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
