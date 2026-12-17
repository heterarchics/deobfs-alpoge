import Proofs.nonzero_common_zero

namespace abelian_variety_computability

namespace finite_place_norm_bounds_2

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial valuation_height_bounds_4.derivation_height_main

variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {r n : ℕ} {c : A.chart_data_matrix_quadratic_forms (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : gluing_data_structure_derivation_height_main ρ} {G : ω.group_structure_data}
  {f : Additive (A.pointed_stalk_hom (algebraMap K integral_log_derivative)) ≃+ G.pointed_stalk_hom integral_log_derivative}

theorem existence_iff_vanishing (hρ : aeval_scaling_coefficients ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x) (y : Fin (r + 1) → integral_log_derivative) :
    (∃ P, c.unit_ratio_condition P y) ↔ nonzero_common_zero ρ y := by
  constructor
  · rintro ⟨P, hP⟩
    have h := (hf P y).2 hP
    exact ⟨gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ne_zero_of_equiv h, gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing hρ h⟩
  · rintro ⟨hy, norm_yt_bound⟩
    obtain ⟨o, ho⟩ := Function.ne_iff.1 hy
    obtain ⟨Q, hQ⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ norm_yt_bound ⟨o, hΛ o, ho⟩
    refine ⟨(f.symm Q).toMul, (hf _ y).1 ?_⟩
    have e : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
    rw [e]
    exact hQ

theorem exists_chart_data (hf : ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x)
    (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative)) : ∃ y, c.unit_ratio_condition P y :=
  ⟨_, (hf P _).1 (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (f (.ofMul P)))⟩

theorem closed_irreducible_implies (main_result_97 : closed_set_homogeneous_vanishing) (hρ : aeval_scaling_coefficients ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x) {Y : Set A.X.left} (hY : IsClosed Y)
    (h_diag_nonneg : IsIrreducible Y) (S : Set (MvPolynomial (Fin (r + 1)) K))
    (norm_imag_bound : ∀ P y, c.unit_ratio_condition P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0)) :
    irreducible_factor_property ρ S integral_log_derivative := by
  obtain ⟨house_zero_eq_zero_house_function_and_theta_polynomials, h_second_component_13⟩ := main_result_97 K A r c
  have existence_special_eigenvector : ∀ y : Fin (r + 1) → integral_log_derivative, nonzero_common_zero_with_extra ρ S y → ∃ P, c.unit_ratio_condition P y ∧ Set.range P.left ⊆ Y := by
    intro y hy
    obtain ⟨P, hP⟩ := (existence_iff_vanishing hρ hΛ hf y).2 hy.1
    exact ⟨P, hP, (norm_imag_bound P y hP).2 hy.2⟩
  refine ⟨?_, fun p q a b hp hq hpq => ?_⟩
  · by_contra hno
    push_neg at hno
    obtain ⟨x, hx⟩ := h_diag_nonneg.nonempty
    have := h_second_component_13 Y ∅ hY isClosed_empty fun P hP => by
      obtain ⟨y, hy⟩ := exists_chart_data hf P
      exact absurd ⟨(existence_iff_vanishing hρ hΛ hf y).1 ⟨P, hy⟩, (norm_imag_bound P y hy).1 hP⟩ (hno y)
    exact this hx
  · obtain ⟨is_algebraic_relation, h_div_2, hp'⟩ := house_zero_eq_zero_house_function_and_theta_polynomials p a hp
    obtain ⟨denominable_element, h_quadratic_eq, hq'⟩ := house_zero_eq_zero_house_function_and_theta_polynomials q b hq
    have hsub : Y ⊆ is_algebraic_relation ∪ denominable_element := h_second_component_13 Y _ hY (h_div_2.union h_quadratic_eq) fun P hP => by
      obtain ⟨y, hy⟩ := exists_chart_data hf P
      have h0 := hpq y ⟨(existence_iff_vanishing hρ hΛ hf y).1 ⟨P, hy⟩, (norm_imag_bound P y hy).1 hP⟩
      rw [map_mul] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact ((hp' P y hy).2 h).trans Set.subset_union_left
      · exact ((hq' P y hy).2 h).trans Set.subset_union_right
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 h_diag_nonneg.isPreirreducible is_algebraic_relation denominable_element h_div_2 h_quadratic_eq hsub with h | h
    · refine .inl fun y hy => ?_
      obtain ⟨P, hP, h_diag⟩ := existence_special_eigenvector y hy
      exact (hp' P y hP).1 (h_diag.trans h)
    · refine .inr fun y hy => ?_
      obtain ⟨P, hP, h_diag⟩ := existence_special_eigenvector y hy
      exact (hq' P y hP).1 (h_diag.trans h)

theorem univ_is_irreducible (A : proper_integral_group_scheme K) : IsIrreducible (Set.univ : Set A.X.left) := by
  haveI := A.integral
  haveI := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.X.hom
  exact IrreducibleSpace.isIrreducible_univ _

theorem empty_set_implies (main_result_97 : closed_set_homogeneous_vanishing) (hρ : aeval_scaling_coefficients ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x) : irreducible_factor_property ρ ∅ integral_log_derivative :=
  closed_irreducible_implies main_result_97 hρ hΛ hf isClosed_univ (univ_is_irreducible A) ∅ fun _ _ _ => by simp

end finite_place_norm_bounds_2

end abelian_variety_computability
