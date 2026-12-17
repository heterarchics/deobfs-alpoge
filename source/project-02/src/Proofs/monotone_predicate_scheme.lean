import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



open CategoryTheory AlgebraicGeometry Module

theorem monotone_in_set_scheme_function_field_main_construction {E L : Type} [Field E] [Field L] [Algebra E L] {b b' : Set L}
    {m : ℕ} {s : L} {z : L × L × E} (h : tendsto_cubic_bound b m s z) (hb : b ⊆ b') : tendsto_cubic_bound b' m s z :=
  ⟨hb h.1, hb h.2.1, hb h.2.2⟩

theorem predicate_monotone_in_parameters_scheme_function_field_main_construction {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L]
    {τ : L} {M M' : ℕ} {H H' : ℝ} {z : L × L × E} (h : schwarz_condition τ M H z) (hM : M ≤ M')
    (hH : H ≤ H') : schwarz_condition τ M' H' z :=
  ⟨h.1, h.2.1, h.2.2.1.trans hM, h.2.2.2.1, h.2.2.2.2.trans hH⟩

theorem pi_composition_identity {Φ : geometric_setup_field_extension_valuation} {E : Type} [Field E] (φ : Φ.pullback_context E)
    (w : φ.C.X) : Φ.π (φ.i w) = derivative_region φ.t := by
  rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem multivariate_poly_nonneg {E : Type} [Field E] [NumberField E]
    (G : MvPolynomial (Fin 2) E) : 0 ≤ sum_log_height_coefficients G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem trivial_instance_scheme_function_field_main_construction : implication_chain_fourteen_hypotheses := by
  classical
  intro _ hU hV etale_lifting_3 hR prime_lift sl_condition hA formally_smooth_4 symplectic_faithful h_transpose_commute local_hyp h_gen_2 Φ ν ν' s r k n hgen hfm hpres
  have h_bound_115 : cone_ring_condition Φ.c := fun y => (sl_condition Φ y).2.1
  have hpc : ∀ y : Φ.X, ∃ (O : Φ.X.Opens) (j : Fin ν'), y ∈ O ∧ r j ≠ 0 ∧
      ∀ z ∈ O, ∀ (m : ℕ) η i, regular_and_invertible z (η / Φ.c z ^ m) →
        s i ^ m / (r j ^ m * η ^ k) ∈ stalk_image_subring z :=
    h_transpose_commute Φ.X ν ν' Φ.c s r k h_bound_115 hpres
  choose O j h_key_input hrj hO using hpc
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace Φ.π
  obtain ⟨m, hm, ν₁, W, V, η, w_ne_top, h_surj_5⟩ := symplectic_faithful Φ.X Φ.T Φ.π Φ.c O h_bound_115 hgen h_key_input
  choose alg_map_in_oval hWV h_affine_open_4 h_choose_prop_3 h_property_3 using h_surj_5
  choose y hy using alg_map_in_oval
  obtain ⟨quartic_poly_t, P, p_ne_top⟩ := hA Φ
  have hS' : ∀ (i : Fin ν₁) (l : Fin quartic_poly_t), IsAffineOpen (P l).U ∧
      (insert (η i / (P l).e ^ m) (P l).section_space_on_open).Finite ∧
      ∀ f ∈ insert (η i / (P l).e ^ m) (P l).section_space_on_open,
        is_expressible_over_set ((P l).U ⊓ Φ.π ⁻¹ᵁ V i) f := by
    intro i l
    refine ⟨(P l).affine, Set.Finite.insert _ ?_, ?_⟩
    · exact Set.Finite.image _ (((Set.finite_range _).union (Set.finite_range _)).union
        ((P l).finite.image2 _ Set.finite_univ))
    · rintro f hf w ⟨h_intro_91, hwV⟩
      rcases hf with rfl | ⟨a, -, rfl⟩
      · have h1 := h_choose_prop_3 i w hwV
        have hu := (P l).unit w h_intro_91
        have hc := (sl_condition Φ w).1
        have he : (P l).e ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
        have : η i / (P l).e ^ m = η i / Φ.c w ^ m * ((P l).e / Φ.c w)⁻¹ ^ m := by
          rw [inv_div, div_pow, div_mul_div_comm, mul_comm (Φ.c w ^ m) ((P l).e ^ m),
            mul_div_mul_right _ _ (pow_ne_zero _ hc)]
        rw [this]
        exact Subring.mul_mem _ h1 (Subring.pow_mem _ hu.2.2 m)
      · exact ((hU Φ.X).2.2 (P l).U (P l).mem a w h_intro_91).1
  obtain ⟨N₀, hN₀⟩ := etale_lifting_3 Φ (Fin ν₁) (Fin quartic_poly_t) W V (fun l => (P l).U)
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i l => insert (η i / (P l).e ^ m) (P l).section_space_on_open) w_ne_top p_ne_top
    (fun i => ⟨hWV i, h_affine_open_4 i, Set.finite_range _, by
      rintro f ⟨i', rfl⟩ w hw
      exact hO (y i) w (hy i hw) m (η i) i' (h_property_3 i w hw)⟩) hS'
  have hpat := fun l => h_gen_2 Φ (P l) n m N₀ hfm
  choose M' c' N' hpat using hpat
  refine ⟨m, hm, ∑ l, M' l, ∑ l, c' l, N₀ * ∏ l, N' l, ?_⟩
  intro E _ _ φ x z G a b h_swap_eq_sum ha hb
  obtain ⟨τ, κ, l₀, hτ, hl₀, group_convolution_form, cone_witt_cond⟩ := formally_smooth_4 Φ E φ x
  obtain ⟨l₁, hl₁, fiber_product_construction⟩ := local_hyp Φ.X ν ν' Φ.c s r k h_bound_115 hpres E (x.1 ≫ φ.i) a b m ha hb
  have morphism_evaluation_at_points := fun l => hpat l E φ τ κ z G group_convolution_form h_swap_eq_sum
  choose p_adic_polynomial_bound_closure h_finite_zero_set h_padic_bound_2 h_morphism_eval_3 using morphism_evaluation_at_points
  have existence_special_eigenvector : ∀ w : φ.C.X, Φ.π (φ.i w) = derivative_region φ.t := pi_composition_identity φ
  have hq : derivative_region φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have hp : derivative_region (x.1 ≫ φ.i) = φ.i (x.1 (IsLocalRing.closedPoint E)) := Scheme.Hom.comp_apply _ _ _
  have v_continuous_on : ∀ i, derivative_region (x.1 ≫ φ.i) ∈ W i → derivative_region φ.t ∈ V i := by
    intro i hi
    have h1 : Φ.π (derivative_region (x.1 ≫ φ.i)) ∈ V i := hWV i hi
    rwa [hp, existence_special_eigenvector] at h1
  obtain ⟨⟨hv_decomposition, h_psi_eq, h_witness_component_2⟩, -, -⟩ := hV Φ.X E (x.1 ≫ φ.i)
  obtain ⟨⟨psi_cast_compat, h_ideal_5, -⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have complex_sign_to_zmod2 : ∀ i, derivative_region (x.1 ≫ φ.i) ∈ W i → ∃ (η' : φ.C.field) (α : E),
      stalk_eval_at_point φ.q (η i / Φ.c (derivative_region φ.q) ^ m) η' ∧
      stalk_eval_at_point (x.1 ≫ φ.i) (η i / Φ.c (derivative_region (x.1 ≫ φ.i)) ^ m) α ∧ α ≠ 0 := by
    intro i hi
    have hu := h_property_3 i _ hi
    have hreg : η i / Φ.c (derivative_region φ.q) ^ m ∈ stalk_image_subring (derivative_region φ.q) := by
      rw [hq]
      exact h_choose_prop_3 i _ (by rw [existence_special_eigenvector]; exact v_continuous_on i hi)
    exact ⟨psi_cast_compat ⟨_, hreg⟩, hv_decomposition ⟨_, hu.2.1⟩, (h_ideal_5 _ _).2 ⟨hreg, rfl⟩, (h_psi_eq _ _).2 ⟨hu.2.1, rfl⟩,
      (h_witness_component_2 _).2 hu⟩
  choose η' α eta_bound hα hα0 using complex_sign_to_zmod2
  refine ⟨τ, l₁ * l₀ ^ (m * k), Set.range fun i : {i // derivative_region (x.1 ≫ φ.i) ∈ W i} =>
      (η' i.1 i.2 * κ ^ m, α i.1 i.2 * l₀ ^ m), Finset.univ.biUnion p_adic_polynomial_bound_closure, hτ,
      mul_ne_zero hl₁ (pow_ne_zero _ hl₀), Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact cone_witt_cond ∅ m (η i) (η' i hi) (α i hi)
      (fun w _ => h_choose_prop_3 i _ (by rw [existence_special_eigenvector]; exact v_continuous_on i hi)) (eta_bound i hi) (hα i hi) (hα0 i hi)
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => h_finite_zero_set l)
  · intro w hw
    obtain ⟨l, -, hwl⟩ := Finset.mem_biUnion.1 hw
    have h0 : 0 ≤ sum_log_height_coefficients G + (finrank ℚ E : ℝ) := by
      have := multivariate_poly_nonneg G
      positivity
    refine predicate_monotone_in_parameters_scheme_function_field_main_construction (h_padic_bound_2 l w hwl)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (mul_le_mul_of_nonneg_right ?_ h0)
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  · intro β hβ
    obtain ⟨i, ⟨hi, h_exists_bound⟩, h2⟩ := hN₀ E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' hmaps => ?_⟩
    · obtain ⟨G', h_lift_exists_4, h_aeval_fderiv⟩ := h_exists_bound _ ⟨i', rfl⟩
      refine ⟨G', hβ.mono N₀ _ h_lift_exists_4, ?_⟩
      have h_cc_nonzero : η i ≠ 0 := fun h => (h_property_3 i _ hi).1 (by rw [h, zero_div])
      have hr0 := hrj (y i)
      have key := fiber_product_construction (η i) (s i' ^ m / (r (j (y i)) ^ m * η i ^ k)) (α i hi) G' i' (j (y i))
        (by field_simp) h_aeval_fderiv (hα i hi)
      rw [mul_pow, ← pow_mul]
      linear_combination l₀ ^ (m * k) * key
    · have hcomm : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
        simp only [Category.assoc, φ.isPullback.w]
        rw [← Category.assoc (generic_point_to_integral_scheme _), (prime_lift E φ.C).1, ← Category.assoc x.1, x.2,
          Category.id_comp]
      obtain ⟨l, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := h2 φ.C.field (algebraMap E φ.C.field) φ.q β' hβ' hmaps hcomm
      obtain ⟨w, aeval_eq_3, h_good_regime⟩ := h_morphism_eval_3 l β' (η i) (η' i hi) hβ' homogeneous_poly_eval_bound_galois_valuation_analytic_structure (eta_bound i hi)
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N' (Finset.mem_univ l)
      refine ⟨w, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, aeval_eq_3⟩,
        monotone_in_set_scheme_function_field_main_construction h_good_regime ?_⟩
      rw [hd, ← mul_assoc]
      exact hβ'.mono _ _

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
