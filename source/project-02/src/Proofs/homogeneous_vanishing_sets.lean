import Proofs.homogeneous_vanishing_height
import Proofs.vanishing_ideal_transcendence

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial valuation_height_bounds_3.derivation_height_main

namespace valuations_heights

open finite_place_norm_bounds_2

variable {K : setup_hypotheses_bundle} {A : proper_integral_group_scheme K} {r n : ℕ} {c : A.chart_data_matrix_quadratic_forms (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : gluing_data_structure_derivation_height_main ρ} {G : ω.group_structure_data}
  {f : Additive (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) ≃+ G.pointed_stalk_hom hypothesis_bundle_discriminant_height_main}

theorem range_of_prime_is_irreducible (P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) : IsIrreducible (Set.range P.left) := by
  rw [← Set.image_univ]
  have h : IsIrreducible (Set.univ : Set (Spec (.of hypothesis_bundle_discriminant_height_main))) := IrreducibleSpace.isIrreducible_univ _
  exact h.image _ P.left.continuous.continuousOn

noncomputable def homogeneous_vanishing_set (main_result_180 : liouville_zero_set_property) (c : A.chart_data_matrix_quadratic_forms (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    Set A.X.left :=
  open Classical in
  if h : ∃ m, p.IsHomogeneous m then Classical.choose ((main_result_180 K A r c).1 p _ (Classical.choose_spec h)) else ∅

theorem homogeneous_vanishing_set_is_closed (main_result_180 : liouville_zero_set_property) (c : A.chart_data_matrix_quadratic_forms (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    IsClosed (homogeneous_vanishing_set main_result_180 c p) := by
  unfold homogeneous_vanishing_set
  split_ifs with h
  · exact (Classical.choose_spec ((main_result_180 K A r c).1 p _ (Classical.choose_spec h))).1
  · exact isClosed_empty

theorem range_subset_vanishing_iff_aeval_zero (main_result_180 : liouville_zero_set_property) {p : MvPolynomial (Fin (r + 1)) K} (hp : ∃ m, p.IsHomogeneous m)
    {P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)} {y} (hy : c.unit_ratio_condition P y) :
    Set.range P.left ⊆ homogeneous_vanishing_set main_result_180 c p ↔ aeval y p = 0 := by
  unfold homogeneous_vanishing_set
  rw [dif_pos hp]
  exact (Classical.choose_spec ((main_result_180 K A r c).1 p _ (Classical.choose_spec hp))).2 P y hy

theorem strict_scaling_increase (cut : homogeneous_eval_and_closed_set_polynomials) (main_result_180 : liouville_zero_set_property) (hρ : abelian_function_data ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x) {n' : ℕ} (σ : Fin n' → MvPolynomial (Fin (r + 1)) K)
    {W : Set A.X.left} (hW : IsClosed W) (range_subset_w : ∀ P y, c.unit_ratio_condition P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W)
    (w_continuous_on : ∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ)
    (S : Set (MvPolynomial (Fin (r + 1)) K)) (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (term_buslya : irreducible_factor_property ρ S hypothesis_bundle_discriminant_height_main)
    (h_sum_eq_13 : ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero_with_extra ρ S y → ∀ i, aeval y (σ i) = 0) :
    ∃ S' : Set (MvPolynomial (Fin (r + 1)) K), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ irreducible_factor_property ρ S' hypothesis_bundle_discriminant_height_main ∧
      (∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero_with_extra ρ S y → nonzero_common_zero_with_extra ρ S' y) ∧
      (∃ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero_with_extra ρ S' y ∧ ¬ nonzero_common_zero_with_extra ρ S y) ∧
      ∃ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero ρ y ∧ ¬ nonzero_common_zero_with_extra ρ S' y := by
  have h_second_component_17 := (main_result_180 K A r c).2
  have co_intertwining := existence_iff_vanishing hρ hΛ hf
  set Y := ⋂ p ∈ S, homogeneous_vanishing_set main_result_180 c p with h_y_def_4
  have h_continuous_ext : IsClosed Y := isClosed_biInter fun p _ => homogeneous_vanishing_set_is_closed main_result_180 c p
  have norm_imag_bound : ∀ P y, c.unit_ratio_condition P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0) := by
    intro P y hy
    simp only [h_y_def_4, Set.subset_iInter_iff]
    exact forall₂_congr fun p hp => range_subset_vanishing_iff_aeval_zero main_result_180 (hS p hp) hy
  have hon : ∀ P y, c.unit_ratio_condition P y → Set.range P.left ⊆ Y → nonzero_common_zero_with_extra ρ S y := fun P y hy h_diag =>
    ⟨(co_intertwining y).1 ⟨P, hy⟩, (norm_imag_bound P y hy).1 h_diag⟩
  have hYW : Y ⊆ W := h_second_component_17 Y W h_continuous_ext hW fun P h_diag => by
    obtain ⟨y, hy⟩ := exists_chart_data hf P
    exact range_subset_w P y hy (h_sum_eq_13 y (hon P y hy h_diag))
  have h_diag_nonneg : IsIrreducible Y := by
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.2 fun C₁ C₂ hC₁ hC₂ hsub => ?_⟩
    · obtain ⟨y, hy⟩ := term_buslya.1
      obtain ⟨P, hP⟩ := (co_intertwining y).2 hy.1
      obtain ⟨x, hx⟩ := (range_of_prime_is_irreducible P).nonempty
      exact ⟨x, (norm_imag_bound P y hP).2 hy.2 hx⟩
    obtain ⟨a₁, τ₁, hτ₁, h₁⟩ := cut K A r c C₁ hC₁
    obtain ⟨a₂, τ₂, hτ₂, h₂⟩ := cut K A r c C₂ hC₂
    have H_product_rule : ∀ j l, ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero_with_extra ρ S y → aeval y (τ₁ j * τ₂ l) = 0 := by
      intro j l y hy
      obtain ⟨P, hP⟩ := (co_intertwining y).2 hy.1
      rcases isPreirreducible_iff_isClosed_union_isClosed.1 (range_of_prime_is_irreducible P).isPreirreducible C₁ C₂ hC₁ hC₂
        (((norm_imag_bound P y hP).2 hy.2).trans hsub) with h | h
      · rw [map_mul, (h₁ P y hP).1 h j, zero_mul]
      · rw [map_mul, (h₂ P y hP).1 h l, mul_zero]
    have key : (∀ j, ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero_with_extra ρ S y → aeval y (τ₁ j) = 0) ∨
        ∀ l, ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero_with_extra ρ S y → aeval y (τ₂ l) = 0 := by
      by_contra hno
      push_neg at hno
      obtain ⟨⟨j, y, hy, hj⟩, ⟨l, y', hy', hl⟩⟩ := hno
      obtain ⟨d₁, hd₁⟩ := hτ₁ j
      obtain ⟨d₂, hd₂⟩ := hτ₂ l
      rcases term_buslya.2 _ _ _ _ hd₁ hd₂ (H_product_rule j l) with h | h
      · exact hj (h y hy)
      · exact hl (h y' hy')
    rcases key with h | h
    · refine .inl (h_second_component_17 Y C₁ h_continuous_ext hC₁ fun P h_diag => ?_)
      obtain ⟨y, hy⟩ := exists_chart_data hf P
      exact (h₁ P y hy).2 fun j => h j y (hon P y hy h_diag)
    · refine .inr (h_second_component_17 Y C₂ h_continuous_ext hC₂ fun P h_diag => ?_)
      obtain ⟨y, hy⟩ := exists_chart_data hf P
      exact (h₂ P y hy).2 fun l => h l y (hon P y hy h_diag)
  obtain ⟨Y', modified_soln_prop, h_prime_ideal_gen, h_is_shifted, h_y_prime⟩ := w_continuous_on Y hYW h_continuous_ext h_diag_nonneg
  obtain ⟨a, τ, hτ, hY'⟩ := cut K A r c Y' modified_soln_prop
  have h_range_iff_aeval : ∀ P y, c.unit_ratio_condition P y → (Set.range P.left ⊆ Y' ↔ ∀ p ∈ Set.range τ, aeval y p = 0) :=
    fun P y hy => (hY' P y hy).trans (Set.forall_mem_range (p := fun p => aeval y p = 0)).symm
  refine ⟨Set.range τ, (Set.forall_mem_range (p := fun p : MvPolynomial (Fin (r + 1)) K => ∃ m, p.IsHomogeneous m)).2 fun i => hτ i, closed_irreducible_implies main_result_180 hρ hΛ hf modified_soln_prop h_prime_ideal_gen _ h_range_iff_aeval,
    fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := (co_intertwining y).2 hy.1
    exact ⟨hy.1, (h_range_iff_aeval P y hP).1 (((norm_imag_bound P y hP).2 hy.2).trans h_is_shifted.1)⟩
  · by_contra hno
    push_neg at hno
    refine h_is_shifted.2 (h_second_component_17 Y' Y modified_soln_prop h_continuous_ext fun P hP => ?_)
    obtain ⟨y, hy⟩ := exists_chart_data hf P
    exact (norm_imag_bound P y hy).2 (hno y ⟨(co_intertwining y).1 ⟨P, hy⟩, (h_range_iff_aeval P y hy).1 hP⟩).2
  · by_contra hno
    push_neg at hno
    refine h_y_prime (Set.eq_univ_of_univ_subset (h_second_component_17 _ Y' isClosed_univ modified_soln_prop fun P _ => ?_))
    obtain ⟨y, hy⟩ := exists_chart_data hf P
    exact (h_range_iff_aeval P y hy).2 (hno y ((co_intertwining y).1 ⟨P, hy⟩)).2

end valuations_heights

open implies_opaque_from_opaque finite_place_norm_bounds_2 valuations_heights in
theorem main_result_48 : valuations_heights := by
  intro model_bounded_2 cut presentation main_result_180 holds_for_zero_special_polynomials_evaluation invariant_2 K _ A r c n' σ e hσ W hW range_subset_w w_continuous_on ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := existence_of_polynomial_model model_bounded_2 presentation c
  have hirr := empty_set_implies main_result_180 hρ hΛ hf
  obtain ⟨cyclotomic_field_class, _, _, o, ξ, h_inr_eq_one, gauge_condition, hadj, hξ⟩ := surj_units_and_elements (E := hypothesis_bundle_discriminant_height_main) hρ hirr
  have xi_in_variety : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero ρ y → aeval y q = 0) :=
    fun q m hq => homogeneous_vanishing_equivalence hρ hirr h_inr_eq_one hξ hq
  have hgen := evaluation_vector_satisfies_good_point (ω := ω) hρ hΛ h_inr_eq_one gauge_condition hadj xi_in_variety
  have co_intertwining := existence_iff_vanishing hρ hΛ hf
  have h_total_coeff_4 : abelian_function_data σ := fun i => ⟨e, hσ i⟩
  have h_is_pull_family_4 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h_unique : Set.univ ⊆ W := (main_result_180 K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := exists_chart_data hf P
      exact range_subset_w P y hy fun i => (xi_in_variety (σ i) e (hσ i)).1 (hno i) y ((co_intertwining y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := w_continuous_on Set.univ h_unique isClosed_univ (univ_is_irreducible A)
    exact hY'.2 (Set.subset_univ _)
  have h_special_poly_eval := holds_for_zero_special_polynomials_evaluation K r (Fin n) ρ hρ ω G span closed cyclotomic_field_class o ξ hgen hΛ (Fin n') σ h_total_coeff_4 h_is_pull_family_4
  have h_trans_degree_bound : ω.transcendence_degree_bound_good_points_derivations cyclotomic_field_class σ := fun L _ _ b x hx h_x_decomposition =>
    trdeg_lower_bound_with_specialization (E := hypothesis_bundle_discriminant_height_main) hρ hirr gauge_condition hξ xi_in_variety σ h_total_coeff_4
      (fun S hS term_buslya h_sum_eq_13 => strict_scaling_increase cut main_result_180 hρ hΛ hf σ hW range_subset_w w_continuous_on S hS term_buslya h_sum_eq_13) L b x hx.2.1 hx.2.2 h_x_decomposition
  obtain ⟨q, m, A₀, B₀, hq, h_aeval_eq_q, h⟩ :=
    invariant_2 K r (Fin n) ρ hρ ω G span closed cyclotomic_field_class o ξ hgen (Fin n') σ e hσ h_trans_degree_bound h_special_poly_eval ε hε
  obtain ⟨Z, morphism_evaluation_at_points, h_quadratic_eq⟩ := (main_result_180 K A r c).1 q m hq
  refine ⟨Z, B₀, morphism_evaluation_at_points, fun h_mem_z_2 => h_aeval_eq_q ((xi_in_variety q m hq).2 fun y hy => ?_), fun F _ exp_upper_bound P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (co_intertwining y).2 hy
    exact (h_quadratic_eq P y hP).1 (h_mem_z_2 ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion exp_upper_bound).toRingHom.toAlgebra
  haveI : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F hypothesis_bundle_discriminant_height_main z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimage_indices f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimage_iff_x, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_preimage_iff_x f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (h_quadratic_eq _ _ ((hf _ _).1 (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation _))).2 (hPb ())
  · rw [omega_vanishing hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end abelian_variety_computability
