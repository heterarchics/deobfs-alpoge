import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



open IntermediateField MvPolynomial Module

theorem is_algebraic_of_le_intermediate_field_scheme_function_field_main_construction {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {M M' : IntermediateField K Ω} (h : M ≤ M') {f : Ω} (hf : IsAlgebraic M f) :
    IsAlgebraic M' f := by
  rw [isAlgebraic_iff_isIntegral] at hf ⊢
  exact IsIntegral.map_of_comp_eq (IntermediateField.inclusion h).toRingHom (RingHom.id Ω)
    (RingHom.ext fun _ => rfl) hf

theorem is_algebraic_trans_scheme_function_field_main_construction {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X Y f : Ω}
    (hY : IsAlgebraic K⟮X⟯ Y) (hf : IsAlgebraic K⟮Y⟯ f) : IsAlgebraic K⟮X⟯ f := by
  let F' : IntermediateField K⟮X⟯ Ω := K⟮X⟯⟮Y⟯
  have : Algebra.IsAlgebraic K⟮X⟯ F' := isAlgebraic_adjoin_simple hY.isIntegral
  have h1 : IsAlgebraic (F'.restrictScalars K) f :=
    is_algebraic_of_le_intermediate_field_scheme_function_field_main_construction (M' := F'.restrictScalars K)
      (adjoin_simple_le_iff.mpr (by rw [mem_restrictScalars]; exact mem_adjoin_simple_self _ Y)) hf
  have h2 : IsAlgebraic F' f := by
    rw [isAlgebraic_iff_isIntegral] at h1 ⊢
    exact IsIntegral.map_of_comp_eq
      { toFun := fun y => ⟨y.1, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl } (RingHom.id Ω)
      (RingHom.ext fun _ => rfl) h1
  exact h2.restrictScalars K⟮X⟯

theorem adjoin_surjective_preserves_generation {A B E L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field E]
    [Field L] [Algebra E L] {t : A →+* E} {ρ : B →+* L} (h : is_denominator t ρ) {r : ℕ}
    {b : Fin r → B} (hb : Algebra.adjoin A (Set.range b) = ⊤) :
    adjoin E (Set.range fun i => ρ (b i)) = ⊤ := by
  rw [eq_top_iff, ← h.2, adjoin_le_iff]
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ Algebra.adjoin A (Set.range b) := hb ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact subset_adjoin E _ ⟨i, rfl⟩
  | algebraMap a =>
    have := RingHom.congr_fun h.1 a
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    rw [this]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem transcendental_of_transcendental_extension {E L : Type} [Field E] [Field L] [Algebra E L]
    (hL : Algebra.Transcendental E L) {a : L} (h : FiniteDimensional E⟮a⟯ L) :
    Transcendental E a := by
  intro ha
  have := isAlgebraic_adjoin_simple ha.isIntegral
  have : Algebra.IsAlgebraic E⟮a⟯ L := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.trans E E⟮a⟯ L
  exact (Algebra.transcendental_iff_not_isAlgebraic.mp hL) this

theorem ultraproduct_transcendence_transfer_scheme_function_field_main_construction_2 : prop_multi_implies_scheme_function_field_main_construction_3 := by
  intro _ h_adjoin_norm_bound h_intro_var_49 h_extra h_product_bound_6 polynomial_evaluation_main_result 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc A B _ _ _ u w N n t ρ z G
    h_obtain_4 hD hk
  classical
  have hj : ∀ k, ∃ j, Transcendental (E k) (z j k) := fun k =>
    (h_product_bound_6 (E k) (L k) n (fun i => z i k) (G k)).1 (hk k).2.2.2 (hk k).1
  choose j j_plus_one_le_t using hj
  obtain ⟨x, h_x_def⟩ : ∃ x : ∀ k, L k, ∀ k, x k = z (j k) k := ⟨_, fun _ => rfl⟩
  have hxt : ∀ k, Transcendental (E k) (x k) := fun k => by rw [h_x_def]; exact j_plus_one_le_t k
  have hxd : ∀ k, FiniteDimensional (E k)⟮x k⟯ (L k) ∧ finrank (E k)⟮x k⟯ (L k) ≤ n := by
    intro k
    rw [h_x_def]
    exact ((h_product_bound_6 (E k) (L k) n (fun i => z i k) (G k)).2 (j k) (j_plus_one_le_t k)).2 (hk k).2.2.2
  have hud : ∀ k, FiniteDimensional (E k)⟮ρ k u⟯ (L k) ∧ finrank (E k)⟮ρ k u⟯ (L k) ≤ N :=
    fun k => hD (E k) (L k) (t k) (ρ k) (hk k).2.1 (hk k).2.2.1
  have hut : ∀ k, Transcendental (E k) (ρ k u) := fun k => transcendental_of_transcendental_extension (hk k).1 (hud k).1
  obtain ⟨j₀, sieve_bound⟩ : ∃ j₀ : Fin 2, ∀ᶠ k in (𝒰 : Filter ℕ), j k = j₀ := by
    by_cases h0 : ∀ᶠ k in (𝒰 : Filter ℕ), j k = 0
    · exact ⟨0, h0⟩
    · refine ⟨1, (Ultrafilter.eventually_not.mpr h0).mono fun k transition_matrix_existence => ?_⟩
      revert transition_matrix_existence
      generalize j k = a
      fin_cases a <;> simp
  have hxz : ℓ x = ℓ (z j₀) := by
    rw [← sub_eq_zero, ← map_sub, hℓ.2]
    exact sieve_bound.mono fun k transition_matrix_existence => by simp [h_x_def, transition_matrix_existence]
  have fderiv_input : Transcendental K (ℓ fun k => ρ k u) :=
    (h_intro_var_49 𝒰 E L K Ω e ℓ he hℓ hc (fun k => ρ k u) hut).1
  have h_stabilizes_eventually : Transcendental K (ℓ x) := (h_intro_var_49 𝒰 E L K Ω e ℓ he hℓ hc x hxt).1
  have transcendental_eval : Transcendental K (ℓ (z j₀)) := hxz ▸ h_stabilizes_eventually
  have hrel : ∀ k, ∃ G' : MvPolynomial (Fin 2) (E k), G' ≠ 0 ∧
      G'.totalDegree ≤ 2 * max n N ∧ aeval ![ρ k u, x k] G' = 0 := fun k =>
    polynomial_evaluation_main_result (E k) (L k) (max n N) ![ρ k u, x k] (by
      intro i
      fin_cases i
      · exact ⟨hut k, (hud k).1, (hud k).2.trans (le_max_right _ _)⟩
      · exact ⟨hxt k, (hxd k).1, (hxd k).2.trans (le_max_left _ _)⟩)
  choose G' hG' using hrel
  obtain ⟨H, h_alg_indep_apply, -, -, h_coeff_degree_3⟩ := h_adjoin_norm_bound 𝒰 E L K Ω e ℓ he hℓ hc (2 * max n N) G'
    (fun k => ⟨(hG' k).1, (hG' k).2.1⟩)
  let off_diagonal_block : Fin 2 → ∀ k, L k := ![fun k => ρ k u, x]
  have aeval_zero_2 : aeval (fun i => ℓ (off_diagonal_block i)) H = 0 := by
    rw [h_coeff_degree_3 off_diagonal_block, ← map_zero ℓ]
    congr 1
    funext k
    have : (fun i => off_diagonal_block i k) = ![ρ k u, x k] := by funext i; fin_cases i <;> rfl
    rw [this]
    exact (hG' k).2.2
  have hXY : IsAlgebraic K⟮ℓ x⟯ (ℓ fun k => ρ k u) :=
    ((h_product_bound_6 K Ω (2 * max n N) (fun i => ℓ (off_diagonal_block i)) H).2 1 h_stabilizes_eventually).1 h_alg_indep_apply aeval_zero_2 0
  have hYX : IsAlgebraic K⟮ℓ fun k => ρ k u⟯ (ℓ x) :=
    ((h_product_bound_6 K Ω (2 * max n N) (fun i => ℓ (off_diagonal_block i)) H).2 0 fderiv_input).1 h_alg_indep_apply aeval_zero_2 1
  obtain ⟨H2, h_bound_89, -, -, h_last_component_39⟩ := h_adjoin_norm_bound 𝒰 E L K Ω e ℓ he hℓ hc n G
    (fun k => ⟨(hk k).2.2.2.2.1, (hk k).2.2.2.2.2.2⟩)
  have h_aeval_zero_5 : aeval (fun i => ℓ (z i)) H2 = 0 := by
    rw [h_last_component_39 z, ← map_zero ℓ]
    congr 1
    funext k
    exact (hk k).2.2.2.2.2.1
  have h_roots_algebraic : ∀ i, IsAlgebraic K⟮ℓ x⟯ (ℓ (z i)) := by
    intro i
    have := ((h_product_bound_6 K Ω n (fun i => ℓ (z i)) H2).2 j₀ transcendental_eval).1 h_bound_89 h_aeval_zero_5 i
    rw [hxz]
    exact this
  let h_convex_comb_3 : A →+* K := e.comp (RingHom.pi t)
  let threshold_natural : B →+* Ω := ℓ.comp (RingHom.pi ρ)
  let Ω₁ : IntermediateField K Ω := adjoin K (Set.range threshold_natural)
  let ρ' : B →+* Ω₁ := threshold_natural.codRestrict Ω₁ (fun b => subset_adjoin K _ ⟨b, rfl⟩)
  have h_ratio_well_def : is_denominator h_convex_comb_3 ρ' := by
    refine ⟨RingHom.ext fun a => Subtype.ext ?_, ?_⟩
    · show ℓ (fun k => ρ k (algebraMap A B a)) = algebraMap K Ω (e fun k => t k a)
      rw [hc]
      congr 1
      funext k
      exact RingHom.congr_fun (hk k).2.1.1 a
    · apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
  have hw' : ρ' w ≠ 0 := by
    intro h0
    have h1 : ℓ (fun k => ρ k w) = 0 := congrArg Subtype.val h0
    rw [hℓ.2] at h1
    obtain ⟨k, transition_matrix_existence⟩ := h1.exists
    exact (hk k).2.2.1 transition_matrix_existence
  have hfin := (hD K Ω₁ h_convex_comb_3 ρ' h_ratio_well_def hw').1
  have spectrum_map_composition_2 : ∀ b : B, IsAlgebraic K⟮ℓ fun k => ρ k u⟯ (ℓ fun k => ρ k b) := by
    intro b
    have : Algebra.IsAlgebraic K⟮ρ' u⟯ Ω₁ := Algebra.IsAlgebraic.of_finite _ _
    have h1 : IsAlgebraic K⟮ρ' u⟯ (ρ' b) := Algebra.IsAlgebraic.isAlgebraic _
    rw [isAlgebraic_iff_isIntegral] at h1 ⊢
    have hsub : ∀ y : K⟮ρ' u⟯, ((y : Ω₁) : Ω) ∈ K⟮ℓ fun k => ρ k u⟯ := by
      intro y
      have := (mem_lift (y : Ω₁)).mpr y.2
      rw [lift_adjoin_simple] at this
      exact this
    exact IsIntegral.map_of_comp_eq
      { toFun := fun y => ⟨((y : Ω₁) : Ω), hsub y⟩, map_one' := rfl,
        map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      Ω₁.val.toRingHom (RingHom.ext fun _ => rfl) h1
  obtain ⟨s, hs⟩ := h_obtain_4.out
  let sc_iterate_predicate : Fin s.card → B := fun i => (s.equivFin.symm i : B)
  have hbg : Algebra.adjoin A (Set.range sc_iterate_predicate) = ⊤ := by
    have : Set.range sc_iterate_predicate = ↑s := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hy
        exact ⟨s.equivFin ⟨y, hy⟩, by simp [sc_iterate_predicate]⟩
    rw [this]
    exact hs
  have spectrum_map_comp := h_extra 𝒰 E L K Ω e ℓ he hℓ hc (fun k => ρ k u) N s.card (fun i k => ρ k (sc_iterate_predicate i))
    (fun k => ⟨hut k, (hud k).1, (hud k).2, adjoin_surjective_preserves_generation (hk k).2.1 hbg⟩)
    (fun i => spectrum_map_composition_2 (sc_iterate_predicate i))
  have implication_chain_2 := h_extra 𝒰 E L K Ω e ℓ he hℓ hc x n 2 z
    (fun k => ⟨hxt k, (hxd k).1, (hxd k).2, (hk k).2.2.2.1⟩) h_roots_algebraic
  refine ⟨⟨j₀, transcendental_eval⟩, le_antisymm ?_ ?_⟩
  · rw [adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    have hle : K⟮ℓ x⟯ ⊔ adjoin K (Set.range fun i => ℓ (z i)) ≤
        adjoin K (Set.range fun i => ℓ (z i)) := by
      refine sup_le ?_ le_rfl
      rw [adjoin_simple_le_iff, hxz]
      exact subset_adjoin K _ ⟨j₀, rfl⟩
    exact hle (implication_chain_2 _ (is_algebraic_trans_scheme_function_field_main_construction hXY (spectrum_map_composition_2 b)))
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hle : K⟮ℓ fun k => ρ k u⟯ ⊔ adjoin K (Set.range fun i => ℓ fun k => ρ k (sc_iterate_predicate i)) ≤
        adjoin K (Set.range fun b => ℓ fun k => ρ k b) := by
      refine sup_le ?_ ?_
      · rw [adjoin_simple_le_iff]
        exact subset_adjoin K _ ⟨u, rfl⟩
      · rw [adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact subset_adjoin K _ ⟨sc_iterate_predicate i, rfl⟩
    exact hle (spectrum_map_comp _ (is_algebraic_trans_scheme_function_field_main_construction hYX (h_roots_algebraic i)))

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
