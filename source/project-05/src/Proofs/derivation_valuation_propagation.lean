module
public import Proofs.derivation_valuation_extension_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.main_implication_framework
open Polynomial IntermediateField

theorem derivation_valuation_zero_base {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) :
    valuation_condition_on_derivation O strict D 0 := by
  constructor
  · simp
  · intro _ h
    simp at h

theorem derivative_linear_factor_product_eval {M : Type} [Field M] (x : M) (R : Multiset M) :
    (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval x = (R.map fun y => x - y).prod := by
  simp [derivative_mul, eval_multiset_prod, Multiset.map_map]

theorem valuation_derivation_propagation_to_element (simple : alg_hom_smoothness) (reduced_matrix_construction : polynomial_coefficient_valuation_bound) {M : Type} [Field M] [CharZero M]
    (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) (x : M) (R : Multiset M) (hx : x ≠ 0)
    (hR : x ∉ R) (boolean_component_weight : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y))
    (hc : ∀ i j, valuation_condition_on_derivation O strict D (((X - C x) * (R.map fun y => X - C y).prod).coeff i /
      ((X - C x) * (R.map fun y => X - C y).prod).coeff j)) : valuation_condition_on_derivation O strict D x := by
  have kernel_nonzero : (R.map fun y => x - y).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 h
    refine hR ?_
    rw [sub_eq_zero.1 hxy]
    exact hy
  refine simple M O strict D _ x (by simp) ?_ (fun j => ?_) hc
  · rw [derivative_linear_factor_product_eval]
    exact mul_ne_zero hx kernel_nonzero
  · rw [derivative_linear_factor_product_eval]
    exact reduced_matrix_construction M O x R boolean_component_weight j

theorem valuation_derivation_from_approximation {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (x a : M) (hx : x ≠ 0) (hlt : O.valuation (x - a) < O.valuation x) (hxa : valuation_condition_on_derivation O strict D (x - a))
    (ha : valuation_condition_on_derivation O strict D a) : valuation_condition_on_derivation O strict D x := by
  have hva : O.valuation a = O.valuation x := by
    simpa using O.valuation.map_sub_eq_of_lt_left hlt
  by_cases h0 : x - a = 0
  · rwa [sub_eq_zero.1 h0]
  have hvx : O.valuation x ≠ 0 := O.valuation.ne_zero_iff.2 hx
  have ha0 : a ≠ 0 := fun h => hvx (by rw [← hva, h, map_zero])
  have e : D x / x = D (x - a) / (x - a) * ((x - a) / x) + D a / a * (a / x) := by
    rw [map_sub]
    field_simp
    ring
  have h1 : O.valuation (D (x - a) / (x - a) * ((x - a) / x)) < 1 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul_left hxa.1 _) ?_
    rw [one_mul, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvx)]
    exact hlt
  have h2 : O.valuation (D a / a * (a / x)) = O.valuation (D a / a) := by
    rw [map_mul, map_div₀ _ a x, hva, div_self hvx, mul_one]
  refine ⟨?_, fun hs h => ?_⟩
  · rw [e]
    exact O.valuation.map_add_le h1.le (h2.trans_le ha.1)
  · rw [e]
    exact O.valuation.map_add_lt h1 (h2.trans_lt (ha.2 hs (hva.trans h)))

theorem valuation_derivation_coeff_ratio_trivial {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (P : M[X]) (i j : ℕ) (h : i ∈ P.support → j ∈ P.support → valuation_condition_on_derivation O strict D (P.coeff i / P.coeff j)) :
    valuation_condition_on_derivation O strict D (P.coeff i / P.coeff j) := by
  by_cases hi : P.coeff i = 0
  · rw [hi, zero_div]
    exact derivation_valuation_zero_base O strict D
  by_cases hj : P.coeff j = 0
  · rw [hj, div_zero]
    exact derivation_valuation_zero_base O strict D
  exact h (mem_support_iff.2 hi) (mem_support_iff.2 hj)

theorem compose_linear_shift_factored_polynomial {M : Type} [Field M] (x a : M) (R : Multiset M) :
    ((X - C x) * (R.map fun y => X - C y).prod).comp (X + C a) =
      (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
  have h : ∀ b : M, (X - C b).comp (X + C a) = X - C (b - a) := fun b => by
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  rw [mul_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, h]

theorem main_implication_chain_4 : main_implication_chain_1_derivation_valuation_extension := by
  intro simple reduced_matrix_construction of_target M _ _ _ O hO K₀ x hx
  classical
  suffices H : ∀ N : ℕ, ∀ x : M, IsIntegral K₀ x → (minpoly K₀ x).natDegree = N →
      ∃ finite_subset_k0 : Finset M, (∀ g ∈ finite_subset_k0, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ finite_subset_k0, valuation_condition_on_derivation O strict D g) →
        valuation_condition_on_derivation O strict D x from H _ x hx.isIntegral rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hxi hN
  by_cases hx0 : x = 0
  · exact ⟨∅, by simp, fun strict D _ => hx0 ▸ derivation_valuation_zero_base O strict D⟩
  set F := (minpoly K₀ x).map (algebraMap K₀ M) with hF
  have h_nat_degree_bound : F.Monic := (minpoly.monic hxi).map _
  have bounded_integral_power_and_root : x ∈ F.roots :=
    (mem_roots h_nat_degree_bound.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, h_intro_77⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase bounded_integral_power_and_root).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ M))
    rw [← hF, h_intro_77] at h
    exact (Multiset.nodup_cons.1 h).1
  have h_ring : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic h_nat_degree_bound
    rwa [h_intro_77, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases h_integrable_5 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine ⟨(F.support ×ˢ F.support).image fun nat_log_eval => F.coeff nat_log_eval.1 / F.coeff nat_log_eval.2, ?_, ?_⟩
    · intro g hg
      obtain ⟨nat_log_eval, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hF, coeff_map, coeff_map]
      exact K₀.div_mem (Subtype.prop _) (Subtype.prop _)
    · intro strict D hD
      refine valuation_derivation_propagation_to_element simple reduced_matrix_construction O strict D x R hx0 hxR h_integrable_5 fun i j => ?_
      rw [← h_ring]
      exact valuation_derivation_coeff_ratio_trivial O strict D F i j fun hi hj =>
        hD _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩)
  simp only [not_forall, not_le] at h_integrable_5
  obtain ⟨y₁, h_y1_prop, hy₁⟩ := h_integrable_5
  obtain ⟨y₀, h_min_image_3, exists_orthogonal_nilpotent_element⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 h_y1_prop⟩
  rw [Multiset.mem_toFinset] at h_min_image_3
  have sep_poly_cond : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => exists_orthogonal_nilpotent_element y (Multiset.mem_toFinset.2 hy)
  have y_ne_x : y₀ ≠ x := fun h => hxR (h ▸ h_min_image_3)
  have hlt : O.valuation (x - y₀) < O.valuation x := (sep_poly_cond y₁ h_y1_prop).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := of_target M O hO x y₀ R h_min_image_3 y_ne_x sep_poly_cond
  rw [← h_ring, hF, derivative_map, eval_map_algebraMap] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have moller_character_formula : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, moller_character_formula, ha⟩
  have h_minpoly_degree_lt : (minpoly K₀ a).natDegree < N := by
    rw [← hN]
    exact (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) moller_character_formula).trans_lt (natDegree_derivative_lt hf1)
  obtain ⟨ih_result_5, h_ih_result_4, ih_conclusion⟩ := ih _ h_minpoly_degree_lt a hai rfl
  have : FiniteDimensional K₀ (adjoin K₀ {a}) := adjoin.finiteDimensional hai
  have : Module.Free K₀ (adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  have hL : ∀ c ∈ adjoin K₀ {a}, ∃ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₀) ∧
      ∀ strict D, (∀ g ∈ Ξ, valuation_condition_on_derivation O strict D g) → valuation_condition_on_derivation O strict D c := by
    intro c hc
    refine ih _ ?_ c ((isIntegral_iff (x := (⟨c, hc⟩ : adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _)) rfl
    calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : adjoin K₀ {a})).natDegree := by rw [minpoly_eq]
      _ ≤ Module.finrank K₀ (adjoin K₀ {a}) := minpoly.natDegree_le _
      _ < N := (adjoin.finrank hai).trans_lt h_minpoly_degree_lt
  choose! h_choice_fn h_lifting_witness h_l_property using hL
  set G := (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod with hG
  have bound_result_2 : ∀ i, G.coeff i ∈ adjoin K₀ {a} := by
    intro i
    have e : G = (((minpoly K₀ x).map (algebraMap K₀ (adjoin K₀ {a}))).comp
        (X + C (⟨a, mem_adjoin_simple_self K₀ a⟩ : adjoin K₀ {a}))).map (algebraMap (adjoin K₀ {a}) M) := by
      rw [hG, ← compose_linear_shift_factored_polynomial, ← h_ring, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have three_component_ne_zero : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 y_ne_x.symm ((Valuation.zero_iff _).1 hva.symm)
  refine ⟨ih_result_5 ∪ (G.support ×ˢ G.support).biUnion fun nat_log_eval => h_choice_fn (G.coeff nat_log_eval.1 / G.coeff nat_log_eval.2), ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · exact h_ih_result_4 g hg
    · obtain ⟨nat_log_eval, -, hg⟩ := Finset.mem_biUnion.1 hg
      exact h_lifting_witness _ ((adjoin K₀ {a}).div_mem (bound_result_2 _) (bound_result_2 _)) g hg
  intro strict D hD
  have h_valuation_cond_4 := ih_conclusion strict D fun g hg => hD g (Finset.mem_union_left _ hg)
  refine valuation_derivation_from_approximation O strict D x a hx0 (hva.trans_lt hlt) ?_ h_valuation_cond_4
  refine valuation_derivation_propagation_to_element simple reduced_matrix_construction O strict D (x - a) (R.map fun y => y - a) three_component_ne_zero ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact sep_poly_cond y hy
  · exact valuation_derivation_coeff_ratio_trivial O strict D G i j fun hi hj =>
      h_l_property _ ((adjoin K₀ {a}).div_mem (bound_result_2 i) (bound_result_2 j)) strict D fun g hg =>
        hD g (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, hg⟩))

end bounded_height_framework.V.main_implication_framework
