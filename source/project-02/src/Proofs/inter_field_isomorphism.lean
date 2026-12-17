import Proofs.orthogonal_degree_transfer

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem Sub.lift (C : Sub Ω x) (T : zeta_function_structure K) (h : ∀ a ∈ T.1, ∃ a', algebraMap C.F K a' = a) :
    ∃ s : T.1 → C.F, (∀ e, algebraMap C.F K (s e) = e) ∧ Finset.univ.image (algebraMap C.F K ∘ s) = T.1 ∧ s ≠ 0 ∧
      mk_word (algebraMap C.F K ∘ s) = Finsupp.single T 1 := by
  choose s hs using h
  obtain ⟨a, ha, h0⟩ := T.2
  have h1 : Finset.univ.image (algebraMap C.F K ∘ fun e : T.1 => s e.1 e.2) = T.1 := by
    ext a
    simp [hs]
  have h2 : (fun e : T.1 => s e.1 e.2) ≠ 0 := Function.ne_iff.2 ⟨⟨a, ha⟩, fun h => h0 (by
    rw [← hs a ha, h]; simp)⟩
  obtain ⟨T', e1, e2⟩ := as_finsupp_single (ring_hom_preserves_nonzero_valuation_implication_chains (algebraMap C.F K) h2)
  exact ⟨_, fun e => hs e.1 e.2, h1, h2, by rw [e2, Subtype.ext (e1.trans h1)]⟩

theorem Sub.sub_range_equality {C C₁ C₂ : Sub Ω x} {j₁ : C₁.F →ₐ[Ω] C.F} {j₂ : C₂.F →ₐ[Ω] C.F}
    (h₁ : ∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) (h₂ : ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s₁ : ι → C₁.F} {s₂ : κ → C₂.F}
    (h : Finset.univ.image (algebraMap C₁.F K ∘ s₁) = Finset.univ.image (algebraMap C₂.F K ∘ s₂)) :
    Set.range (j₁ ∘ s₁) = Set.range (j₂ ∘ s₂) := by
  ext a
  have := Finset.ext_iff.1 h (algebraMap C.F K a)
  simpa [← h₁, ← h₂] using this

theorem main_approximation_theorem.up (hP : injective_mapping_existence) (hG : not_algebraically_independent_wrt_bound) (hI : Indep) (hE : main_implication_framework) (ht : transcendental_extension_setup L t) {C C' : Sub Ω x}
    (hy : Transcendental Ω C.y) {j : C.F →ₐ[Ω] C'.F} (hj : ∀ a, algebraMap C'.F K (j a) = algebraMap C.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → C.F} {s' : κ → C.F} {Φ Φ' σ τ} (h1 : ratio_set_condition Φ s) (h2 : ratio_set_condition Φ s')
    (h3 : ratio_set_condition Φ' (j ∘ s)) (h4 : ratio_set_condition Φ' (j ∘ s')) (hσ : good_function_structure_probabilistic_independence_bounds L t Φ s σ) (hτ : good_function_structure_probabilistic_independence_bounds L t Φ' (j ∘ s) τ) :
    finrank Ω⟮C.y⟯ C.F * color_count L t (j ∘ s') (j ∘ s) τ = finrank Ω⟮C'.y⟯ C'.F * color_count L t s' s σ := by
  have := ht.valuation_field_infinite
  obtain ⟨Z, derivation_pair_in_closure, total_scale⟩ := hG L Ω _ t ht ι s h1.1 Φ ∅ h1
  obtain ⟨Z', exists_z_prime, h_z_exists⟩ := hG L Ω _ t ht ι _ h3.1 Φ' ∅ h3
  obtain ⟨l, hl⟩ := hP L ι (Z ∪ Z') (by simp [derivation_pair_in_closure, exists_z_prime])
  have a := (total_scale l fun z hz => hl z (Finset.mem_union_left _ hz)).1
  have a' := (h_z_exists l fun z hz => hl z (Finset.mem_union_right _ hz)).1
  obtain ⟨d, -, d1, d2⟩ := hE L Ω _ t ht _ j C.y hy
  rw [show j C.y = C'.y from (algebraMap C'.F K).injective (by rw [hj, C.hy, C'.hy])] at d1
  rw [(hI L Ω _ t ht ι s h1.1 κ s' Φ Φ σ _ h1 h2 h1 h2 hσ).2 a,
    (hI L Ω _ t ht ι _ h3.1 κ _ Φ' Φ' τ _ h3 h4 h3 h4 hτ).2 a',
    show linear_combination_valuation_implication_chains Ω (j ∘ s) l = j (linear_combination_valuation_implication_chains Ω s l) by simp [linear_combination_valuation_implication_chains], (d2 ι s h1.1).2 κ s' _ h2.1 a.1, d1]
  push_cast
  ring

theorem inter_main_statement : intermediate_prop_e := by
  intro hF hP hG hI hE left_kernel_of_one_minus_eps L Ω K _ _ _ _ _ t x ht hx T' T
  obtain ⟨⟨C₁⟩, j_cusp_form_discriminant_decay, h_main_implication⟩ := left_kernel_of_one_minus_eps Ω K x hx
  obtain ⟨C₀, -, -, hT, -⟩ := h_main_implication C₁ C₁ (T.1 ∪ T'.1)
  obtain ⟨s₀, -, a1, a2, -⟩ := C₀.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
  obtain ⟨s₀', -, exponential_size_bound, product_le_exponential, -⟩ := C₀.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
  obtain ⟨Φ₀, c1, c2⟩ := common_finset_for_two_nonzero_functions a2 product_le_exponential
  obtain ⟨σ₀, h_convolution, -⟩ := exists_good_tuple hP hG ht c1 ∅
  refine ⟨color_count L t s₀' s₀ σ₀ / finrank Ω⟮C₀.y⟯ C₀.F, fun C ι κ _ _ s s' Φ σ e e' h1 h2 hσ => ?_⟩
  obtain ⟨C', j₀, j, -, sieve_bound, hj⟩ := h_main_implication C₀ C ∅
  obtain ⟨Φ', h3, h4⟩ := common_finset_for_two_nonzero_functions (ring_hom_preserves_nonzero_valuation_implication_chains (j : C.F →+* C'.F) h1.1) (ring_hom_preserves_nonzero_valuation_implication_chains (j : C.F →+* C'.F) h2.1)
  obtain ⟨τ, hτ, -⟩ := exists_good_tuple hP hG ht h3 ∅
  obtain ⟨p1, -, two_pow_le_ack_three, pow_four_le_two_pow⟩ := (hF L Ω _ t ht ι _ h3.1).2.2.2.2 _ (j₀ ∘ s₀) (Sub.sub_range_equality sieve_bound hj (a1.trans e.symm))
  obtain ⟨q_bracket_bound, pm_identity, -, four_arg_typed_product⟩ := (hF L Ω _ t ht κ _ h4.1).2.2.2.2 _ (j₀ ∘ s₀') (Sub.sub_range_equality sieve_bound hj (exponential_size_bound.trans e'.symm))
  have u := main_approximation_theorem.up hP hG hI hE ht (j_cusp_form_discriminant_decay C).1 hj h1 h2 h3 h4 hσ hτ
  have u₀ := main_approximation_theorem.up hP hG hI hE ht (j_cusp_form_discriminant_decay C₀).1 sieve_bound c1 c2 ((pow_four_le_two_pow _).1 h3) ((four_arg_typed_product _).1 h4) h_convolution ((pow_four_le_two_pow _).2 _ hτ)
  have e : color_count L t (j₀ ∘ s₀') (j₀ ∘ s₀) τ = color_count L t (j ∘ s') (j ∘ s) τ := by
    simp only [color_count, valuation_sum_construction, p1, two_pow_le_ack_three, q_bracket_bound, pm_identity]
    rfl
  have n₀ : (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (j_cusp_form_discriminant_decay C₀).2.ne'
  have n' : (finrank Ω⟮C'.y⟯ C'.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (j_cusp_form_discriminant_decay C').2.ne'
  rw [e] at u₀
  rw [← mul_div_assoc, div_eq_iff n₀]
  apply mul_left_cancel₀ n'
  linear_combination (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) * u - (finrank Ω⟮C.y⟯ C.F : ℝ) * u₀

theorem inter_secondary_statement : intermediate_prop_g := by
  intro hP hG hI left_kernel_of_one_minus_eps L Ω K _ _ _ _ _ t x ht hx B hB D D'
  obtain ⟨⟨C₁⟩, j_cusp_form_discriminant_decay, h_main_implication⟩ := left_kernel_of_one_minus_eps Ω K x hx
  have key : B = B.flip := by
    ext T' T
    obtain ⟨C, -, -, hT, -⟩ := h_main_implication C₁ C₁ (T.1 ∪ T'.1)
    obtain ⟨s, -, a1, a2, -⟩ := C.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
    obtain ⟨s', -, exponential_size_bound, product_le_exponential, -⟩ := C.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
    obtain ⟨Φ, c1, c2⟩ := common_finset_for_two_nonzero_functions a2 product_le_exponential
    obtain ⟨σ, hσ, -⟩ := exists_good_tuple hP hG ht c1 ∅
    obtain ⟨σ', hσ', -⟩ := exists_good_tuple hP hG ht c2 ∅
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (j_cusp_form_discriminant_decay C).2.ne') ((hB T' T C _ _ s s' Φ σ a1 exponential_size_bound c1 c2 hσ).trans
      (((hI L Ω _ t ht _ s a2 _ s' Φ Φ σ σ' c1 c2 c1 c2 hσ).1 hσ').trans
        (hB T T' C _ _ s' s Φ σ' exponential_size_bound a1 c2 c1 hσ').symm))
  exact LinearMap.congr_fun (LinearMap.congr_fun key D) D'

theorem inter_tertiary_statement : intermediate_prop_h := by
  intro k l hF hP hG L Ω K _ _ _ _ _ t x ht hx B hB C ι _ s hs
  have hC := k.def_X
  have h0 : (![1, algebraMap Ω C.F t] : Fin 2 → C.F) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  obtain ⟨Φ, c1, c2⟩ := common_finset_for_two_nonzero_functions hs h0
  obtain ⟨σ, hσ, -⟩ := exists_good_tuple hP hG ht c1 ∅
  have e := hB.color_count C c1 c2 hσ
  rw [show algebraMap C.F K ∘ ![1, algebraMap Ω C.F t] = ![1, algebraMap Ω K t] by
    ext i; fin_cases i <;> simp [← IsScalarTower.algebraMap_apply]] at e
  have f1 := (hF L Ω _ t ht _ _ h0).1
  have hl : ∀ P : valuation_subring_data_reduced_basis_valuation Ω C.F, low ![1, algebraMap Ω C.F t] P = 0 := fun P => by
    obtain ⟨i, hi, h⟩ := (f1 P).2.2.1
    fin_cases i
    · exact h.symm.trans (P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio)
    · exact h.symm.trans (hC.trivial_on_base Ω _ P t (by simpa using hi))
  have hh : ∀ P : valuation_subring_data_reduced_basis_valuation Ω C.F, weighted_sum_sieve_parameters_and_approximation L ![1, algebraMap Ω C.F t] t P = 1 := fun P => by
    have : ∀ b : ring_hom_data L t, center_subring ![1, algebraMap Ω C.F t] P b.1 = max 1 (b.1 t) := fun b => by
      simp [center_subring, hl, Finset.univ_fin2, P.ring_hom_preserves_one_discriminant_height_main hC, P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
    simp only [weighted_sum_sieve_parameters_and_approximation, this, (l.valuation_growth L Ω t ht).2.1, neg_neg]
  have hz : neg_low_s Ω ![1, algebraMap Ω C.F t] = 0 := Finsupp.ext fun P => by simp [(f1 P).1, hl]
  rw [ef, e, ← ((hF L Ω _ t ht ι s hs).2.2.2.1 σ hσ.1).1]
  simp [color_count, hh, hz, divisor_data.degree_2, Finsupp.sum]

end bounded_height_framework.scheme_height_bounds.Inter
