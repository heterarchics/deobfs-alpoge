import Mathlib
import Proofs.irreducible_component_dimension
import Proofs.algebraic_closure_countability

set_option autoImplicit false

namespace matrix_quadratic_form_bounds.F

open MvPolynomial matrix_quadratic_form_bounds.algebraic_closure_countability

private theorem zero_locus_monotone {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') :
    homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K ⊆ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K' := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

private theorem uniform_eqicontinuity_widen_family {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : 𝓕 ⊆ 𝓕') {W : Set A}
    (hW : ring_like_structure_on_relation X 𝓕 W) : ring_like_structure_on_relation X 𝓕' W := by
  obtain ⟨T, hT, rfl⟩ := hW
  exact ⟨T, hT.trans h, rfl⟩

private theorem zero_set_subset_of_domain {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (h : ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem intersection_preserved {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (E : Subfield ℂ) {V : Set A}
    (hV : ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) (t : Fin w → ℂ)
    (ht : ∀ i, t i ∈ E) : ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨T ∪ Set.range (fun i τ => eval (θ τ) (MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀)), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hT hf
    · refine ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
        fun m => ?_, rfl⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    constructor
    · rintro ⟨⟨hX, hf⟩, hj⟩
      refine ⟨hX, ?_⟩
      rintro f (h_exists_28 | ⟨i, rfl⟩)
      · exact hf f h_exists_28
      · simp [hj i]
    · rintro ⟨hX, hf⟩
      refine ⟨⟨hX, fun f h_exists_28 => hf f (Or.inl h_exists_28)⟩, fun i => ?_⟩
      have h := hf _ (Or.inr ⟨i, rfl⟩)
      simpa [sub_eq_zero] using h

end matrix_quadratic_form_bounds.F

open matrix_quadratic_form_bounds.F matrix_quadratic_form_bounds.algebraic_closure_countability in
theorem matrix_quadratic_form_bounds.F.main_implication_chain_for_dimension_and_prime_ideals : matrix_quadratic_form_bounds.F.structural_axioms → matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.F.height_bound_implications → matrix_quadratic_form_bounds.F.adjoin_range_T → matrix_quadratic_form_bounds.F.subharmonic_constancy → matrix_quadratic_form_bounds.F.domain_regular_axiom → matrix_quadratic_form_bounds.F.base_case_prop → matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms → matrix_quadratic_form_bounds.F.gaussian_sum_period_domain → matrix_quadratic_form_bounds.F.least_value_vanishing → matrix_quadratic_form_bounds.F.almost_finite_zeros → matrix_quadratic_form_bounds.F.main_quantitative_result → matrix_quadratic_form_bounds.F.axiom_main_conclusion := by
  intro h_intro_21 h_intro hN1 _ _ k_div_r_nonneg h_one_le_pow hP2 h_theta_2 h_fourth_chosen lam_pow_bound hypothesis_ref_2 A κ _ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hSp hc_quotient h_intro_var_24 V hV
  classical
  have hN := hN1 A X (theta_specialization θ) (k_div_r_nonneg A κ X θ 𝒯 hM).1
  have h_homogeneous_span_2 : homogeneous_span_condition θ algebraic_closure_Q_in_C X := (hSp.sub X hSp.top).2
  obtain ⟨s, h_in_span⟩ := ((h_one_le_pow A κ X θ).1 V hV.1).1
  set E₀ : Subfield ℂ := Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ) with h_disjoint_surj_3
  have : Countable E₀ := subfield_closure_countable_algebraic_closure_countability_3 _
  set K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield with h_k_def_2
  have hKc : Countable K := algebraic_closure_countable_algebraic_closure_countability_3 E₀
  have is_alg_closed_k : IsAlgClosed K := algebraic_closure_is_alg_closed_algebraic_closure_countability_3 E₀
  have h_alg_elements : ∀ k ∈ K, IsAlgebraic E₀ k := fun k hk => mem_algebraicClosure_iff.1 hk
  have e0_subset_k : (E₀ : Set ℂ) ⊆ K := fun x hx =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E₀))
  have h_closure_subset : (Subfield.closure (s : Set ℂ) : Set ℂ) ⊆ E₀ :=
    Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have h_zeta_in_k : ζ ∈ K := e0_subset_k (Subfield.subset_closure (by simp))
  have h_sigma_fixes_zeta : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ ζ = ζ := fun σ h => h ζ h_zeta_in_k
  have hVK : ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V := uniform_eqicontinuity_widen_family (zero_locus_monotone θ (h_closure_subset.trans e0_subset_k)) h_in_span
  have h_countable_4 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  have nullstellensatz_apply := fun p hp => (h_theta_2 A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hSp).2.1 K is_alg_closed_k p hp
  have h_result_15 := (hP2 A κ X θ 𝒯 hM).2 h_homogeneous_span_2 K is_alg_closed_k
  have h_mem_reflect : ∀ p ∈ X, p ∈ unit_avoidance_subset X θ K p := fun p hp => ⟨hp, fun _ _ h => h⟩
  have h_reflect_subset : ∀ p ∈ V, unit_avoidance_subset X θ K p ⊆ V := by
    intro p hp τ hτ
    obtain ⟨T, hT, mem_v⟩ := hVK
    rw [mem_v] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have hloc : ∀ W, is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W → ∃ p ∈ W, unit_avoidance_subset X θ K p = W := by
    intro W hW
    obtain ⟨p, hpW, h_covering_prop⟩ := (hP2 A κ X θ 𝒯 hM).1 W K hW.1 h_countable_4
    have hpX : p ∈ X := zero_set_subset_of_domain hW.1.1 hpW
    refine ⟨p, hpW, ?_⟩
    by_contra kernel_nonzero
    have hlt : W ⊂ unit_avoidance_subset X θ K p := lt_of_le_of_ne h_covering_prop (Ne.symm kernel_nonzero)
    have h1 := hW.2.2 _ (h_result_15 p hpX).1 hlt (h_reflect_subset p (hW.2.1 hpW))
    have h2 := (nullstellensatz_apply p hpX).2 W hpW h_covering_prop
    have h3 := (nullstellensatz_apply p hpX).2 _ (h_mem_reflect p hpX) subset_rfl
    have h4 := (hN.2.2.2.2 W hW.1).2 _ (h_result_15 p hpX).1 hlt
    rw [h2, h3] at h1
    omega
  choose tt h_norm_sq_nonneg using (h_intro_21 K hKc).2
  let true_side_finset : ℕ → Subfield ℂ := fun w =>
    Subfield.closure ((insert ζ s ∪ Finset.univ.image (tt w) : Finset ℂ) : Set ℂ)
  have h_e0_le_finset : ∀ w, E₀ ≤ true_side_finset w := fun w =>
    Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have tt_in_finset : ∀ w i, tt w i ∈ true_side_finset w := fun w i => Subfield.subset_closure (by simp)
  let filtration_index_type : (w : ℕ) → κ → (Fin w → κ) → Set A := fun w c₀ j =>
    {τ ∈ V | ∀ i, θ τ (j i) = tt w i * θ τ c₀}
  let Fs : (w : ℕ) → κ → (Fin w → κ) → Set (Set A) := fun w c₀ j =>
    {S | ∃ p ∈ filtration_index_type w c₀ j, (∀ c₀ c, IsAlgebraic (true_side_finset w) (proportional_entries_from θ c₀ p c)) ∧
      ¬ level_relation X θ sp (filtration_index_type w c₀ j) p ∧ S = sp p}
  let 𝒬 : Set (Set A) := ⋃ w ∈ Set.Iic (dim X (theta_specialization θ) X), ⋃ c₀ : κ, ⋃ j : Fin w → κ,
    ⋃ S ∈ Fs w c₀ j, {Y | Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) Y ∧ Y ⊆ V ∩ S) Y}
  have hfin : 𝒬.Finite := by
    refine (Set.finite_Iic _).biUnion fun w _ => ?_
    refine Set.finite_iUnion fun c₀ => Set.finite_iUnion fun j => ?_
    refine Set.Finite.biUnion ?_ fun S hS => ?_
    · exact lam_pow_bound A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hSp h_intro_var_24 (true_side_finset w) (subfield_closure_countable_algebraic_closure_countability_3 _)
        (Subfield.subset_closure (by simp)) (h_fourth_chosen A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hSp hc_quotient _) (filtration_index_type w c₀ j)
        (intersection_preserved X θ (true_side_finset w) (uniform_eqicontinuity_widen_family (zero_locus_monotone θ (h_closure_subset.trans (h_e0_le_finset w))) h_in_span) c₀ j
          (tt w) (tt_in_finset w))
    · obtain ⟨p, hp, -, -, rfl⟩ := hS
      have hpX : p ∈ X := zero_set_subset_of_domain hV.1 hp.1
      exact (hN.2.1 _ (hN.1 _ _ hV.1 (hSp.sub _ (hSp.least p hpX).1.1).1.1)).1
  refine hfin.subset fun W hW => ?_
  obtain ⟨p, hpW, hp_existence⟩ := hloc W hW
  have hpX : p ∈ X := zero_set_subset_of_domain hW.1.1 hpW
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hpX (funext fun c => not_not.1 fun hc => h ⟨c, hc⟩)
  obtain ⟨j, hj⟩ := ((h_result_15 p hpX).2 c₀ hc₀).2 (dim X (theta_specialization θ) W) |>.1 (by rw [hp_existence])
  obtain ⟨σ, h_sigma_10, sigma_tendsto⟩ := (h_intro K hKc).1 _ (proportional_entries_from θ c₀ p ∘ j) (tt _) hj (h_norm_sq_nonneg _)
  obtain ⟨p', hconj, -⟩ := hSp.p_adic_main_theorem σ (h_sigma_fixes_zeta σ h_sigma_10) p hpX
  have h_p_prime_in_x : p' ∈ X := hconj.2.1
  obtain ⟨a, ha, embed_extended_into_augmented⟩ := hconj.2.2
  have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun embed_extended_into_augmented c
  have h_deriv_bound_4 : θ p' c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc₀)
  have log_height_rational_bound : ∀ c, proportional_entries_from θ c₀ p' c = σ (proportional_entries_from θ c₀ p c) := fun c => by
    simp only [proportional_entries_from, hθ, map_div₀]
    exact mul_div_mul_left _ _ ha
  have hti : ∀ i, proportional_entries_from θ c₀ p' (j i) = tt (dim X (theta_specialization θ) W) i := fun i => by
    rw [log_height_rational_bound]; exact sigma_tendsto i
  have reflect_eq_w : unit_avoidance_subset X θ K p' = W := by
    rw [((h_theta_2 A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hSp).2.2 σ (h_sigma_fixes_zeta σ h_sigma_10)).2 p p' hconj |>.2 K h_sigma_10 |>.1, hp_existence]
  have h_mem_w : p' ∈ W := reflect_eq_w ▸ h_mem_reflect p' h_p_prime_in_x
  have h_level_relation : ∀ W' : Set A, unit_avoidance_subset X θ K p' = W' → is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W' →
      ∀ j' : Fin (dim X (theta_specialization θ) W') → κ, AlgebraicIndependent K (proportional_entries_from θ c₀ p' ∘ j') →
      ¬ level_relation X θ sp {τ ∈ V | ∀ i, θ τ (j' i) = proportional_entries_from θ c₀ p' (j' i) * θ τ c₀} p' := by
    rintro W' rfl h_alg_independent_2 j' hj'
    exact hypothesis_ref_2 A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hSp K hKc is_alg_closed_k V hVK p' h_p_prime_in_x h_alg_independent_2 c₀ j' h_deriv_bound_4 hj'
  have hind : AlgebraicIndependent K (proportional_entries_from θ c₀ p' ∘ j) := by
    have : proportional_entries_from θ c₀ p' ∘ j = tt _ := funext hti
    rw [this]; exact h_norm_sq_nonneg _
  have hnj := h_level_relation W reflect_eq_w hW j hind
  simp only [hti] at hnj
  have h_in_alg_closure : ∀ c, proportional_entries_from θ c₀ p' c ∈ algebraicClosure (true_side_finset (dim X (theta_specialization θ) W)) ℂ := by
    intro c
    refine dependent_element_in_algebraic_closure (tt _)
      (fun k hk => algebraic_preserved_under_extension_algebraic_closure_countability_3 (h_e0_le_finset _) (h_alg_elements k hk)) (tt_in_finset _) (h_norm_sq_nonneg _) _ fun hi => ?_
    have hle := ((h_result_15 p' h_p_prime_in_x).2 c₀ h_deriv_bound_4).2 (dim X (theta_specialization θ) W + 1) |>.2
      ⟨Fin.cons c j, by rw [Fin.comp_cons, show proportional_entries_from θ c₀ p' ∘ j = tt _ from funext hti]; exact hi⟩
    rw [reflect_eq_w] at hle
    omega
  have halg : ∀ c₁ c, IsAlgebraic (true_side_finset (dim X (theta_specialization θ) W)) (proportional_entries_from θ c₁ p' c) := by
    intro c₁ c
    have : proportional_entries_from θ c₁ p' c = proportional_entries_from θ c₀ p' c / proportional_entries_from θ c₀ p' c₁ :=
      (div_div_div_cancel_right₀ h_deriv_bound_4 _ _).symm
    rw [this]
    exact mem_algebraicClosure_iff.1 (div_mem (h_in_alg_closure c) (h_in_alg_closure c₁))
  have h_p_in_filtration : p' ∈ filtration_index_type (dim X (theta_specialization θ) W) c₀ j := by
    refine ⟨hW.2.1 h_mem_w, fun i => ?_⟩
    rw [← hti i]
    exact (div_mul_cancel₀ _ h_deriv_bound_4).symm
  have s_in_sublattice : sp p' ∈ Fs (dim X (theta_specialization θ) W) c₀ j := ⟨p', h_p_in_filtration, halg, hnj, rfl⟩
  have h_tau_3 : W ⊆ sp p' := by rw [← reflect_eq_w]; exact (nullstellensatz_apply p' h_p_prime_in_x).1
  have h_apply_bound := (nullstellensatz_apply p' h_p_prime_in_x).2 W h_mem_w (by rw [reflect_eq_w])
  have hmax : Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) Y ∧ Y ⊆ V ∩ sp p') W := by
    refine ⟨⟨hW.1, Set.subset_inter hW.2.1 h_tau_3⟩, fun Y hY hWY => ?_⟩
    by_contra hYW
    have hlt : W ⊂ Y := lt_of_le_of_ne hWY (fun h => hYW (h ▸ le_rfl))
    have h1 := hW.2.2 Y hY.1 hlt (hY.2.trans Set.inter_subset_left)
    have h2 : sInf {n | ∃ S, is_toric_image_set S ∧ Y ⊆ S ∧ dim X (theta_specialization θ) S = n} ≤ dim X (theta_specialization θ) (sp p') :=
      Nat.sInf_le ⟨sp p', (hSp.least p' h_p_prime_in_x).1.1, hY.2.trans Set.inter_subset_right, rfl⟩
    have h4 := (hN.2.2.2.2 W hW.1).2 Y hY.1 hlt
    rw [h_apply_bound] at h1
    unfold codimension_irreducible_component_dimension_3 at h1
    omega
  have dim_le_of_subset : dim X (theta_specialization θ) W ≤ dim X (theta_specialization θ) X := hN.2.2.2.1 W X (zero_set_subset_of_domain hW.1.1)
  exact Set.mem_biUnion (x := dim X (theta_specialization θ) W) dim_le_of_subset
    (Set.mem_iUnion.2 ⟨c₀, Set.mem_iUnion.2 ⟨j, Set.mem_biUnion s_in_sublattice hmax⟩⟩)
