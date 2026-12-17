import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



section
open height_bound_conjectures_2 CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
open scoped LaurentSeries

theorem empty_char_equiv_subalgebra
    {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (η : F⸨X⸩) : bounded_coefficient_condition_height_bound_conjectures_3 m χ η ↔ laurent_series_derivative_span_condition m A η := by
  unfold bounded_coefficient_condition_height_bound_conjectures_3 laurent_series_derivative_span_condition
  refine and_congr Iff.rfl ⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨0, fun c _ => ?_⟩⟩
  · simpa using hN 1 (fun i => i.elim0)
  · simpa using h

theorem real_valued_char_equiv_subalgebra
    {F : Type} [Field F] [NumberField F] {A : Subalgebra F F⸨X⸩} (m : ℕ)
    (χ : Fin 0 → A →ₐ[F] F) (h : ℝ) : height_bound_condition_height_bound_conjectures_3 m χ h ↔ height_bound_for_derivative_data m A h := by
  unfold height_bound_condition_height_bound_conjectures_3 height_bound_for_derivative_data
  simp only [empty_char_equiv_subalgebra]

theorem char_invariant_under_subalgebra_eq {F : Type} [Field F] [NumberField F] {n m : ℕ}
    {A A' : Subalgebra F F⸨X⸩} (e : A = A') (χ : Fin n → A' →ₐ[F] F) (h : ℝ) :
    height_bound_condition_height_bound_conjectures_3 m (fun i => (χ i).comp (Subalgebra.equivOfEq A A' e).toAlgHom) h ↔
      height_bound_condition_height_bound_conjectures_3 m χ h := by
  subst e
  have : (fun i => (χ i).comp (Subalgebra.equivOfEq A A rfl).toAlgHom) = χ :=
    funext fun i => AlgHom.ext fun c => rfl
  rw [this]

theorem pair_spectrum_preserved_by_conjugate {F : Type} [Field F] [NumberField F] {P : Pair F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : P.good_outside_finset S) : P.C.good_outside_finset S :=
  fun l hl => by
    obtain ⟨𝒳, Z, t, i, z, hs, hp, hpb, -⟩ := hS l hl
    exact ⟨𝒳, t, i, hs, hp, hpb⟩

theorem valuation_subring_char_bound
    {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem pair_empty_set_satisfies_spectrum_condition
    (G : cone_hypotheses) {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom)
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.good_outside_finset S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).good_outside_finset S := fun l hl => by
  have := ((G.curve_valuation_statement_theorem F C x (FinitePlace.mk l) _ (valuation_subring_char_bound l)).1).mp
    (hS l hl)
  simpa [Pair.exists_good_base_change] using this

theorem injectivity_of_on_curve_points
    (reindex_multiset_element : pair_cardinality_injectivity) {E : Type} [Field E] {C' : smooth_proper_integral_curve E}
    {x' z : C'.pointed_stalk_hom} (h : x'.sequence_term = z.sequence_term) : x' = z :=
  (reindex_multiset_element E ⟨C', x', ∅, by simp, by simp⟩ 0).1 h

theorem fiber_preimage_singleton_gives_section
    {F E : Type} [Field F] [Field E] {C : smooth_proper_integral_curve F} {C' : smooth_proper_integral_curve E}
    {p : C'.X ⟶ C.X} {e : C.pointed_stalk_hom → C'.pointed_stalk_hom} (hpe : ∀ x, p ⁻¹' {x.sequence_term} = {(e x).sequence_term})
    (x : C.pointed_stalk_hom) : p (e x).sequence_term = x.sequence_term := by
  have h : (e x).sequence_term ∈ p ⁻¹' {x.sequence_term} := by rw [hpe]; rfl
  simpa using h

theorem fiber_singleton_implies_unique_preimage
    {F E : Type} [Field F] [Field E] {C : smooth_proper_integral_curve F} {C' : smooth_proper_integral_curve E}
    {p : C'.X ⟶ C.X} {e : C.pointed_stalk_hom → C'.pointed_stalk_hom} (hpe : ∀ x, p ⁻¹' {x.sequence_term} = {(e x).sequence_term})
    (x : C.pointed_stalk_hom) {z : C'.X} (hz : p z = x.sequence_term) : z = (e x).sequence_term := by
  have h : z ∈ p ⁻¹' {x.sequence_term} := hz
  rw [hpe] at h
  exact h

theorem fiber_preimage_range_equals_section_range
    {F E : Type} [Field F] [Field E] {C : smooth_proper_integral_curve F} {C' : smooth_proper_integral_curve E}
    {p : C'.X ⟶ C.X} {e : C.pointed_stalk_hom → C'.pointed_stalk_hom} (hpe : ∀ x, p ⁻¹' {x.sequence_term} = {(e x).sequence_term})
    {n : ℕ} (y : Fin n → C.pointed_stalk_hom) :
    p ⁻¹' Set.range (fun i => (y i).sequence_term) = Set.range fun i => (e (y i)).sequence_term := by
  rw [← Set.iUnion_singleton_eq_range, ← Set.iUnion_singleton_eq_range, Set.preimage_iUnion]
  simp only [hpe]

theorem base_change_preserves {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = cast_succ_2 A E)
    (χ : Fin n → A →ₐ[F] F) (alt_embedding : Fin n → A' →ₐ[E] E)
    (h : ∀ i (c : A) (c' : A'), c'.1 = c.1.map (algebraMap F E) →
      alt_embedding i c' = algebraMap F E (χ i c)) :
    compatible_algebra_homomorphisms χ (fun i => (alt_embedding i).comp (Subalgebra.equivOfEq _ _ hA.symm).toAlgHom) := by
  intro i a a' ha
  exact h i a _ ha

theorem base_change_compatibility_field_extension_valuation
    {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩} (hA : A' = cast_succ_2 A E)
    (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → cast_succ_2 A E →ₐ[E] E) (hs : compatible_algebra_homomorphisms χ χ') (i : Fin n)
    (c : A) (c' : A') (hc : c'.1 = c.1.map (algebraMap F E)) :
    (χ' i).comp (Subalgebra.equivOfEq _ _ hA).toAlgHom c' = algebraMap F E (χ i c) :=
  hs i c _ hc

theorem implies_field_extension_valuation_6
    (G : cone_hypotheses) (h_pair_injectivity : pair_cardinality_injectivity) (option_indexed_sequence : base_change_compatibility_condition)
    (swap_fin_two_bounded_poly_construction : height_equality_condition) {g r : ℕ} {a b B : ℝ}
    (hc : uniform_height_bound_field_extension_valuation_2 g 0 r a b B) : height_bound_property_field_extension_valuation g r a b B := by
  intro F E _ _ _ _ _ C x j S hr hg hj hS m hm
  obtain ⟨⟨C', p, hbc⟩, h_prod_bound⟩ := option_indexed_sequence F E C
  obtain ⟨-, e, hpe, exp_nilpotent_intertiner⟩ := h_prod_bound C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := exp_nilpotent_intertiner x j hj
  have key := hc F E ⟨C, x, ∅, by simp, by simp⟩ C' p (e x) S hr hg rfl
    (by simp [Pair.frame_degree]) hbc (fiber_preimage_singleton_gives_section hpe x)
      (pair_empty_set_satisfies_spectrum_condition G C x hS) m hm
  rw [← hreg, ← real_valued_char_equiv_subalgebra m (fun i => i.elim0)]
  refine (swap_fin_two_bounded_poly_construction E C' (e x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mp ?_
  have hT : p ⁻¹' ((∅ : Finset C.X) : Set C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.pointed_stalk_hom).sequence_term) := by
    simp
  rw [hT] at key
  exact key

theorem implies_field_extension_valuation_7
    (G : cone_hypotheses) (reindex_multiset_element : pair_cardinality_injectivity) (option_indexed_sequence : base_change_compatibility_condition) (swap_fin_two_bounded_poly_construction : height_equality_condition)
    {g r : ℕ} {a b B : ℝ}
    (hw : height_bound_property_field_extension_valuation g r a b B) : uniform_height_bound_field_extension_valuation_2 g 0 r a b B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard total_coeff_degree hbc hx hS m hm
  have hΔ : P.Δ = ∅ := Finset.card_eq_zero.mp hcard
  obtain ⟨j, hj⟩ := (G.valuation_subring_coatom_2 F P.C).1 P.x
  obtain ⟨-, e, hpe, exp_nilpotent_intertiner⟩ := (option_indexed_sequence F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, -⟩ := exp_nilpotent_intertiner P.x j hj
  obtain rfl : x' = e P.x := injectivity_of_on_curve_points reindex_multiset_element
    (fiber_singleton_implies_unique_preimage hpe P.x hx)
  have key := hw F E P.C P.x j S hr hg hj (pair_spectrum_preserved_by_conjugate hS) m hm
  rw [← hreg, ← real_valued_char_equiv_subalgebra m (fun i => i.elim0)] at key
  have := (swap_fin_two_bounded_poly_construction E C' (e P.x) j' 0 m (fun i => i.elim0) (fun i => i.elim0) _ hj' hm
    (fun i => i.elim0)).mpr key
  have hT : p ⁻¹' (P.Δ : Set P.C.X) =
      Set.range (fun i : Fin 0 => (i.elim0 : C'.pointed_stalk_hom).sequence_term) := by
    simp [hΔ]
  rw [hT]
  exact this

theorem shift_implies
    (G : cone_hypotheses) (reindex_multiset_element : pair_cardinality_injectivity) (option_indexed_sequence : base_change_compatibility_condition) (swap_fin_two_bounded_poly_construction : height_equality_condition)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hc : uniform_height_bound_field_extension_valuation_2 g n r (1 + a) (1 + a) B) : extension_character_bound_statement g n r a B := by
  intro F E _ _ _ _ _ P j y χ S hr hg hj h_y_injective hΔ hχ hS
  obtain ⟨⟨C', p, hbc⟩, h_prod_bound⟩ := option_indexed_sequence F E P.C
  obtain ⟨-, e, hpe, exp_nilpotent_intertiner⟩ := h_prod_bound C' p hbc
  obtain ⟨j', hj', hreg, complex_sign_to_zmod2⟩ := exp_nilpotent_intertiner P.x j hj
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := G.values E C' (e P.x) j' hj'
  have kernel_nonzero : ∀ i, e (y i) ≠ e P.x := by
    intro i h
    have h1 := fiber_preimage_singleton_gives_section hpe (y i)
    rw [h, fiber_preimage_singleton_gives_section hpe P.x] at h1
    apply P.off
    have h2 : P.x.sequence_term ∈ (P.Δ : Set P.C.X) := by rw [hΔ, h1]; exact ⟨i, rfl⟩
    exact h2
  have hχ' : ∀ i, is_homogeneous_value j' (e (y i)) (ev ⟨e (y i), kernel_nonzero i⟩) := fun i =>
    (homogeneous_form_eval_diophantine_approximation_main_2 ⟨e (y i), kernel_nonzero i⟩ _).mpr rfl
  refine ⟨fun i => (ev ⟨e (y i), kernel_nonzero i⟩).comp (Subalgebra.equivOfEq _ _ hreg.symm).toAlgHom,
    base_change_preserves hreg χ _ fun i => (complex_sign_to_zmod2 (y i) (χ i) _ (hχ i)).mp (hχ' i),
      fun m hm => ?_⟩
  rw [char_invariant_under_subalgebra_eq]
  refine (swap_fin_two_bounded_poly_construction E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mp ?_
  have hcd := ((reindex_multiset_element F P n).2).mpr ⟨y, h_y_injective, hΔ⟩
  have key := hc F E P C' p (e P.x) S hr hg hcd.1 hcd.2 hbc
    (fiber_preimage_singleton_gives_section hpe P.x) hS m hm
  rw [hΔ, fiber_preimage_range_equals_section_range hpe] at key
  exact key

theorem implies_shift_field_extension_valuation
    (G : cone_hypotheses) (reindex_multiset_element : pair_cardinality_injectivity) (option_indexed_sequence : base_change_compatibility_condition) (swap_fin_two_bounded_poly_construction : height_equality_condition)
    {g r : ℕ} {n : ℕ} {a B : ℝ}
    (hp : extension_character_bound_statement g n r a B) : uniform_height_bound_field_extension_valuation_2 g n r (1 + a) (1 + a) B := by
  intro F E _ _ _ _ _ P C' p x' S hr hg hcard total_coeff_degree hbc hx hS m hm
  obtain ⟨y, h_y_injective, hΔ⟩ := ((reindex_multiset_element F P n).2).mp ⟨hcard, total_coeff_degree⟩
  obtain ⟨j, hj⟩ := (G.valuation_subring_coatom_2 F P.C).1 P.x
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := G.values F P.C P.x j hj
  have kernel_nonzero : ∀ i, y i ≠ P.x := by
    intro i h
    apply P.off
    have h2 : P.x.sequence_term ∈ (P.Δ : Set P.C.X) := by rw [hΔ, ← h]; exact ⟨i, rfl⟩
    exact h2
  have hχ : ∀ i, is_homogeneous_value j (y i) (ev ⟨y i, kernel_nonzero i⟩) := fun i =>
    (homogeneous_form_eval_diophantine_approximation_main_2 ⟨y i, kernel_nonzero i⟩ _).mpr rfl
  obtain ⟨χ', h_c_prime_3, hle⟩ := hp F E P j y _ S hr hg hj h_y_injective hΔ hχ hS
  obtain ⟨-, e, hpe, exp_nilpotent_intertiner⟩ := (option_indexed_sequence F E P.C).2 C' p hbc
  obtain ⟨j', hj', hreg, complex_sign_to_zmod2⟩ := exp_nilpotent_intertiner P.x j hj
  obtain rfl : x' = e P.x := injectivity_of_on_curve_points reindex_multiset_element
    (fiber_singleton_implies_unique_preimage hpe P.x hx)
  have hχ' : ∀ i, is_homogeneous_value j' (e (y i))
      ((χ' i).comp (Subalgebra.equivOfEq _ _ hreg).toAlgHom) := fun i =>
    (complex_sign_to_zmod2 (y i) _ _ (hχ i)).mpr
      (base_change_compatibility_field_extension_valuation hreg (fun i => ev ⟨y i, kernel_nonzero i⟩) χ' h_c_prime_3 i)
  have := (swap_fin_two_bounded_poly_construction E C' (e P.x) j' n m (fun i => e (y i)) _ _ hj' hm hχ').mpr
    ((char_invariant_under_subalgebra_eq hreg χ' _).mpr (hle m hm))
  rw [hΔ, fiber_preimage_range_equals_section_range hpe]
  exact this

end

theorem instance_field_extension_valuation_6 : algebraic_independence_chain_to_counting_function_equivalence := fun G reindex_multiset_element option_indexed_sequence swap_fin_two_bounded_poly_construction _ _ _ _ _ =>
  ⟨⟨implies_field_extension_valuation_6 G reindex_multiset_element option_indexed_sequence swap_fin_two_bounded_poly_construction,
      implies_field_extension_valuation_7 G reindex_multiset_element option_indexed_sequence swap_fin_two_bounded_poly_construction⟩,
    fun _ => ⟨shift_implies G reindex_multiset_element option_indexed_sequence swap_fin_two_bounded_poly_construction,
      implies_shift_field_extension_valuation G reindex_multiset_element option_indexed_sequence swap_fin_two_bounded_poly_construction⟩⟩

end bounded_height_framework.smooth_proper_integral_curve
