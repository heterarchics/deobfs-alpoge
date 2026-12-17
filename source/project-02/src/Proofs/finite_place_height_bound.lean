import Proofs.root_separation_bounds
import Proofs.eventual_arithmetic_properties
import Proofs.root_separation_bounds_2
import Proofs.curve_good_reduction
import Proofs.spectrum_bound_statements
import Proofs.field_extension_valuation_structure

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 height_bound_conjectures_2.Field height_bound_conjectures_2.mordell_heights_and_laurent_derivatives Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F] (T : constructible_set_conclusion_bundle) (U : conclusion_bundle_structure) {g n r : ℕ} {ε a b B : ℝ}

abbrev prime_count_in_range (S : Finset (FinitePlace F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  S.map FinitePlace.equivHeightOneSpectrum.toEmbedding

theorem heightOneSpectrum_surjective (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ S', prime_count_in_range S' = S :=
  FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S

theorem bound_formula_finite_places (S : Finset (FinitePlace F)) : bound (prime_count_in_range S) (1 + ε) (1 + ε) B =
    (1 + ε) * (sum_log_abs_norm_places (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B := by
  rw [bound, ← eq_log_abs_norm_sum, mul_add (1 + ε)]

include T

theorem valuation_subring_equiv_transfer {p : ValuationSubring F → Prop} {q : FinitePlace F → Prop} (S : Finset (FinitePlace F))
    (h : ∀ (w : FinitePlace F) O, (∀ c, c ∈ O ↔ w c ≤ 1) → (p O ↔ q w)) :
    (∀ l ∉ prime_count_in_range S, p (l.valuation F).valuationSubring) ↔ ∀ w ∉ S, q w := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (h w _ fun c => by simpa using T.valuation_subring_from_embedding_valuation_ring_integral_closure F w.maximalIdeal c).symm

include U

theorem good_reduction_height_bound {C : smooth_proper_integral_curve F} {x : C.pointed_stalk_hom} {j : C.field →ₐ[F] F⸨X⸩} (hx : place_order_condition x j) (pos : 0 < C.genus_2)
    {S : Finset (FinitePlace F)} (good : C.good_outside_finset (prime_count_in_range S)) :
    smooth_subalgebra_with_pole_count C.genus_2 (valuation_adjoin_subalgebra j) ∧ ∀ w ∉ S, height_bounds_product_formula C.genus_2 (valuation_adjoin_subalgebra j) w.1 :=
  ⟨(U.pair_existence_statement_theorem F ⟨C, x, ∅, by simp, by simp⟩ j hx).1,
    (valuation_subring_equiv_transfer T S fun w O hO => (U.curve_valuation_statement_theorem F C x w O hO).2 j pos hx).1 good⟩

theorem implies_field_extension_valuation_2 (pos : 0 < g) (h : uniform_height_bound_statement_height_bound_conjectures_3_2 g r ε B) : main_bound_statement g r ε B := by
  rintro F _ _ C x j S hr rfl hx good
  obtain ⟨S, rfl⟩ := heightOneSpectrum_surjective S
  exact bound_formula_finite_places S ▸ h F hr _ S (good_reduction_height_bound T U hx pos good).1 (good_reduction_height_bound T U hx pos good).2

theorem implies_field_extension_valuation_3 (pos : 0 < g) (h : bounded_degree_bound_property_mordell_heights_and_laurent_derivatives g r a b B) : height_bound_property_field_extension_valuation g r a b B := by
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm
  obtain ⟨S, rfl⟩ := heightOneSpectrum_surjective S
  exact eq_log_abs_norm_sum S ▸ h F E hr _ S (good_reduction_height_bound T U hx pos good).1 (good_reduction_height_bound T U hx pos good).2 m hm

omit U in
theorem fiber_function_constant {C : smooth_proper_integral_curve F} {x : C.pointed_stalk_hom} {j : C.field →ₐ[F] F⸨X⸩} (hx : place_order_condition x j) (c : valuation_adjoin_subalgebra j) :
    ∃ f, j f = c.1 := by
  obtain ⟨V, -, hV⟩ := (T.rational_map_parametrization_property F C).2.2 x
  obtain ⟨f, -, hf⟩ := (hV j hx).le c.2
  exact ⟨f, hf⟩

theorem ideal_sheaf_data_infimum {P : Pair F} {j : P.C.field →ₐ[F] F⸨X⸩} (hx : place_order_condition P.x j) {I : Ideal (valuation_adjoin_subalgebra j)}
    (hI : P.ideal_membership_via_integrality j I) : I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (valuation_adjoin_subalgebra j ⧸ I) = P.frame_degree := by
  obtain ⟨-, I', hI', h⟩ := U.pair_existence_statement_theorem F P j hx
  obtain rfl : I = I' := Ideal.ext fun c => (fiber_function_constant T hx c).elim fun f hf => (hI f c hf).trans (hI' f c hf).symm
  exact h

theorem condition_implication_1 (pos : 0 < g) (h : height_bound_for_radical_ideals g n r ε B) : pair_bound_statement g n r ε B := by
  rintro F _ _ P j I S hr rfl rfl hx hI good
  obtain ⟨S, rfl⟩ := heightOneSpectrum_surjective S
  obtain ⟨ne, max_distance, deg⟩ := ideal_sheaf_data_infimum T U hx hI
  exact bound_formula_finite_places S ▸ h F hr _ I S (U.pair_existence_statement_theorem F P j hx).1 ne max_distance deg
    ((valuation_subring_equiv_transfer T S fun w O hO => (U.valuation_ring_pair_statement_theorem F P w O hO).1 j I pos hx hI).1 good)

omit T U [NumberField F] in
open CategoryTheory in
theorem approximation_constant_zero {C : smooth_proper_integral_curve F} {y : C.X} {f : C.field} {c : F} (h : integral_element_at_point y (f - algebraMap F _ c)) :
    integral_element_at_point y f ↔ c = 0 := by
  refine ⟨fun ⟨s, hs, e⟩ => by_contra fun ne => ?_, fun e => by simpa [e] using h⟩
  obtain ⟨t, ht, e'⟩ := h
  let κ : F →+* C.X.presheaf.stalk y :=
    ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv ≫ C.hom.appTop ≫ C.X.presheaf.germ ⊤ y trivial).hom
  have key : algebraMap _ C.field (κ c) = algebraMap F _ c := C.X.presheaf.germ_stalkSpecializes_apply _ _ _
  have : κ c = s - t := IsFractionRing.injective _ C.field (by rw [key, map_sub, e, e', sub_sub_cancel])
  exact sub_mem hs ht (this ▸ (Ne.isUnit ne).map κ)

theorem condition_implication_2 (pos : 0 < g) (h : main_quantitative_condition g n r ε B) : extension_character_bound_statement g n r ε B := by
  rintro F E _ _ _ _ _ P j y χ S hr rfl hx inj hΔ val good
  obtain ⟨S, rfl⟩ := heightOneSpectrum_surjective S
  obtain ⟨def_X, I, hI, -⟩ := U.pair_existence_statement_theorem F P j hx
  obtain ⟨e, he⟩ := U.values F P.C P.x j hx
  have ne (i) : y i ≠ P.x := fun e => P.off (e ▸ hΔ.ge ⟨i, rfl⟩)
  have inj' : Function.Injective χ := fun i i' hi => inj (congrArg Subtype.val
    (e.injective (((he ⟨_, ne i⟩ _).1 (val i)).symm.trans (hi.trans ((he ⟨_, ne i'⟩ _).1 (val i'))))))
  have mem (c) : c ∈ I ↔ ∀ i, χ i c = 0 := by
    obtain ⟨f, hf⟩ := fiber_function_constant T hx c
    simp only [hI f c hf, ← Finset.mem_coe, hΔ, Set.forall_mem_range, approximation_constant_zero (val _ f c hf)]
  exact bound_formula_finite_places S ▸ h F E hr _ χ S def_X inj' ((valuation_subring_equiv_transfer T S fun w O hO =>
    ((U.valuation_ring_pair_statement_theorem F P w O hO).1 j I pos hx hI).trans (U.weighted_indicator_product F _ n _ χ I w inj' mem)).1 good)

theorem epsilon_enlargement (f_is_additive : adelic_structure.conductor_properties_conjecture) (h0 : 0 ≤ ε) (h : transfinite_diameter_bound_extension n r ε B) :
    root_separation_bound_statement n r (1 + ε) (1 + ε) B := by
  intro F E _ _ _ _ _ P u f α S hr hu hf good
  obtain ⟨S, rfl⟩ := heightOneSpectrum_surjective S
  have sep := (((U.separable_polynomial_pair_statement_theorem F).1 P).2 u f hu).1.map (f := algebraMap F E)
  have sub := (valuation_subring_equiv_transfer T S fun w O hO => (U.valuation_ring_pair_statement_theorem F P w O hO).2 u f hu).1 good
  have le := (f_is_additive.1 F {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} S).2 S.finite_toSet fun w hw => by_contra fun hS => hw (sub w hS)
  refine (h F E hr f α (separable_prod_X_sub_C_iff.1 (hf ▸ sep)) hf).trans (bound_formula_finite_places S ▸ ?_)
  gcongr

theorem root_separation_bound_field_extension_valuation (h : root_separation_bound_statement n r a b B) {E : Type} [Field E] [NumberField E] [Algebra F E]
    (hr : finrank ℚ F ≤ r) {f : F[X]} {α : Fin n → E} (inj : Function.Injective α)
    (hf : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (fin : {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w}.Finite) :
    pairwise_difference_log_height α / finrank F E ≤ a * sum_log_abs_norm_places {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} + b * Real.log |(NumberField.discr F : ℝ)| + B := by
  obtain ⟨P, u, hu⟩ := (U.separable_polynomial_pair_statement_theorem F).2 f
    (monic_of_injective (algebraMap F E).injective (hf ▸ monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _))
    ((separable_map (algebraMap F E)).1 (hf ▸ separable_prod_X_sub_C_iff.2 inj))
  have := h F E P u f α _ hr hu hf
    ((valuation_subring_equiv_transfer T fin.toFinset fun w O hO => (U.valuation_ring_pair_statement_theorem F P w O hO).2 u f hu).2 fun w hw => by simpa using hw)
  rwa [bound, ← eq_log_abs_norm_sum, Set.Finite.coe_toFinset] at this

omit T U in
theorem pred_implies_property {c h s B₀ B₁ : ℝ} (hc : c < 1) (s0 : 0 ≤ s) (hs : s ≤ h + B₀) (le : h ≤ c * s + B₁) :
    h < (|B₀| + |B₁|) / (1 - max c 0) + 1 := by
  have p : 0 < 1 - max c 0 := sub_pos.2 (max_lt hc one_pos)
  refine (le_div_iff₀ p).2 ?_ |>.trans_lt (lt_add_one _)
  nlinarith [le_max_left c 0, le_max_right c 0, le_abs_self B₀, le_abs_self B₁, abs_nonneg B₀,
    mul_le_mul_of_nonneg_right (le_max_left c 0) s0, mul_le_mul_of_nonneg_left hs (le_max_right c 0)]

theorem main_result_assembly_field_extension_valuation (f_is_additive : adelic_structure.conductor_properties_conjecture) (h₁ : height_bound_conjectures_2.binomial_factor) (h₂ : finrank_scaling) : no_root_separation_bound_field_extension_valuation_2 := by
  refine fun n three c hc c' B => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨B₀, H⟩ := h₁ n three
    obtain ⟨E, _, _, f, α, inj, hf, fin, sigma_tendsto_at_top, le⟩ := H _
    have := root_separation_bound_field_extension_valuation T U h (by simp) inj hf fin
    exact sigma_tendsto_at_top.not_gt (pred_implies_property (B₁ := B) hc (f_is_additive.1 ℚ _ ∅).1 le (by simpa using this))
  · obtain ⟨B₀, H⟩ := h₂ n three
    obtain ⟨F, E, _, _, _, _, _, f, α, hr, inj, hf, fin, sigma_tendsto_at_top, small, le⟩ := H _
    have := root_separation_bound_field_extension_valuation T U h hr inj hf fin
    have one : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    refine sigma_tendsto_at_top.not_gt (pred_implies_property (B₁ := |c'| * B₀ + B) hc (Real.log_nonneg one) le ?_)
    nlinarith [(f_is_additive.1 F {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} ∅).1, le_abs_self c', abs_nonneg c']

theorem backward_case_result (back : herbrand_dimension_formula_2.number_field_construction) (union_translated_tiles : finiteness_of_bad_places_conjecture) (h : height_bound_conjectures_2.graded_index_type) : pair_existence_and_spectrum := by
  refine fun F _ _ => ⟨fun g pos => ?_, fun P pos => ?_⟩
  · obtain ⟨A, -, I, def_X, -, -, ⟨ne, max_distance, deg⟩, -⟩ := h F g pos
    obtain ⟨C, x, j, rfl, hx, rfl, -⟩ := T.admissible_extension_algHom back pos def_X
    obtain ⟨Δ, h₁, h₂, hI⟩ := U.pair_construction_statement_theorem F C x j I hx ne max_distance
    exact ⟨⟨C, x, Δ, h₁, h₂⟩, rfl, (ideal_sheaf_data_infimum T U (P := ⟨C, x, Δ, h₁, h₂⟩) hx hI).2.2.symm.trans deg⟩
  · obtain ⟨j, hx⟩ := (T.rational_map_parametrization_property F P.C).1 P.x
    obtain ⟨def_X, I, hI, ne, max_distance, -⟩ := U.pair_existence_statement_theorem F P j hx
    exact ⟨_, (valuation_subring_equiv_transfer T ((union_translated_tiles F _ _ pos def_X).2 I ne max_distance).toFinset fun w O hO =>
      (U.valuation_ring_pair_statement_theorem F P w O hO).1 j I pos hx hI).2 fun w hw => by simpa using hw⟩

end bounded_height_framework.smooth_proper_integral_curve
