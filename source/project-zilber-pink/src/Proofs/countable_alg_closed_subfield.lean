import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.F
open MvPolynomial

private theorem countable_subset_alg_closed_subfield_irreducible_component_dimension_3 (S : Set ℂ) (hS : S.Countable) :
    ∃ K' : Subfield ℂ, IsAlgClosed K' ∧ (K' : Set ℂ).Countable ∧ S ⊆ K' := by
  let L := Subfield.closure S
  refine ⟨(algebraicClosure L ℂ).toSubfield, ?_, ?_, ?_⟩
  · exact IsAlgClosure.isAlgClosed (R := L) (K := algebraicClosure L ℂ)
  · have hL : Countable L := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Subfield.cardinalMk_closure_le_max S).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hS.to_subtype) le_rfl)
    have hA : Countable {x : ℂ // IsAlgebraic L x} := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Algebraic.cardinalMk_le_max L ℂ).trans
        (max_le (Cardinal.mk_le_aleph0_iff.mpr hL) le_rfl)
    have h_set_eq_singleton : (((algebraicClosure L ℂ).toSubfield : Subfield ℂ) : Set ℂ) = {x | IsAlgebraic L x} := by
      ext x
      exact mem_algebraicClosure_iff
    rw [h_set_eq_singleton]
    exact Set.countable_coe_iff.mp hA
  · intro x hx
    exact (algebraicClosure L ℂ).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

private theorem zero_locus_monotone {A κ : Type} (θ : A → κ → ℂ) {K₁ K₂ : Set ℂ} (h : K₁ ⊆ K₂) :
    homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K₁ ⊆ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K₂ := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

end matrix_quadratic_form_bounds.F

theorem matrix_quadratic_form_bounds.F.dimension_prime_correspondence_main : matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.F.adjoin_range_T → matrix_quadratic_form_bounds.F.subharmonic_constancy → matrix_quadratic_form_bounds.F.domain_regular_axiom → matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms → matrix_quadratic_form_bounds.F.gaussian_sum_period_domain → matrix_quadratic_form_bounds.F.main_quantitative_result := by
  open matrix_quadratic_form_bounds.F MvPolynomial in
  intro hN1 _ _ k_div_r_nonneg hP2 h_theta_2 A κ _ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hS K hKc h_pow_le_23 V hV p hp h_alg_independent_2 c₀ j hc₀ hind
  rintro ⟨W, hW, hpW, hWV, total_degree_le_n, exists_integer_valued_element_sharing_kernel⟩
  have k_countable : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  obtain ⟨K', hk'_countable, h_image_compact, hsub⟩ := matrix_quadratic_form_bounds.F.countable_subset_alg_closed_subfield_irreducible_component_dimension_3
    ((K : Set ℂ) ∪ Set.range (proportional_entries_from θ c₀ p ∘ j)) (k_countable.union (Set.countable_range _))
  have hKK' : (K : Set ℂ) ⊆ K' := fun x hx => hsub (Or.inl hx)
  obtain ⟨h_integrality_4, -⟩ := k_div_r_nonneg A κ X θ 𝒯 hM
  obtain ⟨-, -, -, hmono, -⟩ := hN1 A X (theta_specialization θ) h_integrality_4
  obtain ⟨hgen, hloc⟩ := hP2 A κ X θ 𝒯 hM
  obtain ⟨-, h_ih_result_6, -⟩ := h_theta_2 A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hS
  have hQb : homogeneous_span_condition θ algebraic_closure_Q_in_C X := (hS.sub X hS.top).2
  obtain ⟨p', h_mem_w, h_covering_prop⟩ := hgen W (K' : Set ℂ) hW h_image_compact
  have h_mem_reflect_or_translate : p ∈ unit_avoidance_subset X θ (K' : Set ℂ) p' := h_covering_prop hpW
  have h_p_prime_in_x : p' ∈ X := (h_covering_prop h_mem_w).1
  have h_deriv_bound_4 : θ p' c₀ ≠ 0 := by
    intro h0
    have group_convolution_form : (fun τ => eval (θ τ) (MvPolynomial.X c₀ : MvPolynomial κ ℂ)) ∈ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ (K' : Set ℂ) := by
      refine ⟨1, MvPolynomial.X c₀, isHomogeneous_X ℂ c₀, fun m => ?_, rfl⟩
      classical
      rw [coeff_X]
      split_ifs
      exacts [K'.one_mem, K'.zero_mem]
    apply hc₀
    simpa using h_mem_reflect_or_translate.2 _ group_convolution_form (by simpa using h0)
  have log_height_rational_bound : ∀ i, proportional_entries_from θ c₀ p' (j i) = proportional_entries_from θ c₀ p (j i) := by
    intro i
    have h := (hWV h_mem_w).2 i
    simp only [proportional_entries_from] at h ⊢
    rw [h]
    field_simp
  obtain ⟨j', hj'⟩ := ((hloc hQb K' hk'_countable p' h_p_prime_in_x).2 c₀ h_deriv_bound_4).2 (dim X (theta_specialization θ) W) |>.mp
    (hmono W _ h_covering_prop)
  have hle : K ≤ K' := fun x hx => hKK' hx
  let _ : Algebra K K' := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower K K' ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : AlgebraicIndependent K (proportional_entries_from θ c₀ p' ∘ j) := by
    convert hind using 1
    funext i
    exact log_height_rational_bound i
  have hrange : Set.range (proportional_entries_from θ c₀ p' ∘ j) ⊆ Set.range (algebraMap K' ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, hsub (Or.inr ⟨i, rfl⟩)⟩, (log_height_rational_bound i).symm⟩
  have hsum := (hx.sumElim_of_tower hrange hj').comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have left_kernel_of_one_minus_eps : AlgebraicIndependent K (proportional_entries_from θ c₀ p' ∘ (Sum.elim j' j ∘ finSumFinEquiv.symm)) := by
    convert hsum using 1
    funext i
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = s
    cases s <;> rfl
  have hdim := ((hloc hQb K h_pow_le_23 p' h_p_prime_in_x).2 c₀ h_deriv_bound_4).2 _ |>.mpr ⟨_, left_kernel_of_one_minus_eps⟩
  have hpp' : unit_avoidance_subset X θ K p ⊆ unit_avoidance_subset X θ K p' := by
    rintro τ ⟨h_mem_pair_2, hτ⟩
    exact ⟨h_mem_pair_2, fun f hf h_monotone_cond => hτ f hf (h_mem_reflect_or_translate.2 f (matrix_quadratic_form_bounds.F.zero_locus_monotone θ hKK' hf) h_monotone_cond)⟩
  have hss : unit_avoidance_subset X θ K p ⊂ unit_avoidance_subset X θ K p' := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hpp', fun h => ?_⟩
    rw [← h] at hdim
    omega
  have h_reflect_subset : unit_avoidance_subset X θ K p' ⊆ V := by
    obtain ⟨T, hT, prime_spec⟩ := hV
    have p_prime_in_v : p' ∈ V := (hWV h_mem_w).1
    rw [prime_spec] at p_prime_in_v ⊢
    rintro τ ⟨h_mem_pair_2, hτ⟩
    exact ⟨h_mem_pair_2, fun f hf => hτ f (hT hf) (p_prime_in_v.2 f hf)⟩
  have hlt := h_alg_independent_2.2.2 _ (hloc hQb K h_pow_le_23 p' h_p_prime_in_x).1 hss h_reflect_subset
  have hd := (h_ih_result_6 K h_pow_le_23 p hp).2 (unit_avoidance_subset X θ K p) ⟨hp, fun _ _ h => h⟩ subset_rfl
  have hd' := (h_ih_result_6 K h_pow_le_23 p' h_p_prime_in_x).2 (unit_avoidance_subset X θ K p') ⟨h_p_prime_in_x, fun _ _ h => h⟩ subset_rfl
  have hj := exists_integer_valued_element_sharing_kernel p' h_mem_w
  omega
