import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties in
theorem root_value_uniqueness (main_result_279 : evaluation_at_maximal_ideal) {K : Type} [Field K] [Algebra ℂ K]
    {X : auxiliary_polynomial_system_height_bound_transcendence ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : is_special_point_height_valuation_transfer X P) {r : K} {v v' : ℂ}
    (h : maps_to_approximation_maps X r P v) (h' : maps_to_approximation_maps X r P v') : v = v' := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := main_result_279 ℂ K X P b hP hb
  obtain ⟨m, rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r v).1 h
  obtain ⟨m', rfl⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r v').1 h'
  rfl

open bounded_height_framework.V.extended_scheme_height_properties in
theorem nonzero_root_nonzero_value (main_result_279 : evaluation_at_maximal_ideal) {K : Type} [Field K] [Algebra ℂ K]
    {X : auxiliary_polynomial_system_height_bound_transcendence ℂ K} {P : Fin (X.M + 1) → ℂ} (hP : is_special_point_height_valuation_transfer X P) {r : K} {v : ℂ} (hr : r ≠ 0)
    (h0 : maps_to_approximation_maps X r P 0) (h1 : maps_to_approximation_maps X r⁻¹ P v) : False := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := main_result_279 ℂ K X P b hP hb
  obtain ⟨m, hm⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r 0).1 h0
  obtain ⟨m', hm'⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 _ v).1 h1
  have e : (⟨r, m⟩ : center_subring q) * ⟨r⁻¹, m'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hr)
  have := congrArg ev e
  rw [map_mul, map_one, hm, hm', zero_mul] at this
  exact zero_ne_one this

open bounded_height_framework.V.extended_scheme_height_properties in
theorem scalar_multiple_root_preservation (scale : scale_params) {K : Type} [Field K] [Algebra ℂ K] {X : auxiliary_polynomial_system_height_bound_transcendence ℂ K}
    {r : K} {P : Fin (X.M + 1) → ℂ} {a v : ℂ} (ha : a ≠ 0) (frame_derivative_formula : maps_to_approximation_maps X r (a⁻¹ • P) v) :
    maps_to_approximation_maps X r P v := by
  have := (scale ℂ K X _ a ha).2 r v frame_derivative_formula
  rwa [smul_inv_smul₀ ha] at this

open bounded_height_framework.V.extended_scheme_height_properties in
theorem linear_map_single_decomposition {n : ℕ} (f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    (l : Fin n) : f v l = ∑ a, v a * f (Pi.single a 1) l := by
  have e : v = ∑ a, v a • (Pi.single a 1 : Fin n → ℂ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, Finset.sum_apply]

open bounded_height_framework.V.extended_scheme_height_properties in
theorem zero_and_polar_set_closedness {K : Type} [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) :
    IsClosed (insert 0 {P | is_special_point_height_valuation_transfer X P}) := by
  have e : insert 0 {P | is_special_point_height_valuation_transfer X P} = ⋂ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ)
      (_ : G.IsHomogeneous e) (_ : MvPolynomial.aeval X.x G = 0),
        {P | MvPolynomial.eval P G = 0} := by
    ext P
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro (rfl | hP) G e hG hx
      · rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        by_contra h0
        have he : e = 0 := by simpa [eq_comm] using hG h0
        subst he
        have hC : G = MvPolynomial.C (G.coeff 0) := by
          by_cases h_min_spec : G = 0
          · subst h_min_spec
            simp
          · exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (hG.totalDegree h_min_spec)
        rw [hC, MvPolynomial.aeval_C] at hx
        exact h0 ((algebraMap ℂ K).injective (by simpa using hx))
      · simpa [MvPolynomial.coe_aeval_eq_eval] using hP.2 G e hG hx
    · intro h
      by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, fun G e hG hx => by
          simpa [MvPolynomial.coe_aeval_eq_eval] using h G e hG hx⟩
  rw [e]
  exact isClosed_iInter fun G => isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (MvPolynomial.continuous_eval G) continuous_const

open bounded_height_framework.V.extended_scheme_height_properties in
theorem existence_of_derivations_and_witnesses (main_result_279 : evaluation_at_maximal_ideal) (scale : scale_params) (dual_prop_1 : base_nonvanishing_transfer)
    {K : Type} [Field K] [Algebra ℂ K] {X : auxiliary_polynomial_system_height_bound_transcendence ℂ K} {p t : ℕ} {c : Fin t → K}
    {y : Fin t → Fin p → K} (pred_trace : has_transcendence_basis ℂ K (p + 1)) (hX : smooth_locus_def X)
    (hB : frame_condition_D X c y) {P : Fin (X.M + 1) → ℂ} (hP : is_special_point_height_valuation_transfer X P) :
    ∃ (b : Fin (X.M + 1)) (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K)
      (U : Set (Fin (p + 1) → ℂ)) (W : Set (Fin (X.M + 1) → ℂ))
      (ψ : (Fin (p + 1) → ℂ) → Fin (X.M + 1) → ℂ),
      P b ≠ 0 ∧ good_parametrization_structure X b D z U W ψ ∧ (P b)⁻¹ • P ∈ W ∧ ∀ w ∈ U,
        (∃ v, maps_to_approximation_maps X (evaluated_atom D c y) (ψ w) v) ∧
          ∀ l, ∃ v, maps_to_approximation_maps X (wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) v := by
  classical
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  have hb' : ((P b)⁻¹ • P) b = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hb
  have hP' := (scale ℂ K X P (P b)⁻¹ (inv_ne_zero hb)).1 hP
  obtain ⟨q, ev, hq, homogeneous_form_eval_diophantine_approximation_main_2⟩ := main_result_279 ℂ K X _ b hP' (by rw [hb']; exact one_ne_zero)
  have val : ∀ r ∈ X.stalk_image_subring b q, ∃ v, maps_to_approximation_maps X r ((P b)⁻¹ • P) v :=
    fun r hr => ⟨_, (homogeneous_form_eval_diophantine_approximation_main_2 r _).2 ⟨hr, rfl⟩⟩
  obtain ⟨z, D, hD, hz, hs, hf⟩ := hB b q hq
  obtain ⟨U, W, ψ, hψ, hW, hT⟩ := dual_prop_1 K X (p + 1) b _ D z
    (insert (evaluated_atom D c y)
      (Finset.univ.image fun l => wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i))
    pred_trace hX hP' hb' hD (fun i => val _ (hz i).1)
    (fun i l => val _ ((hz i).2 _ (element_in_localization_at_prime q (ratio_in_localization X b l))))
    (by
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact val _ hs
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hr
        exact val _ (hf l))
  exact ⟨b, D, z, U, W, ψ, hb, hψ, hW, fun w hw =>
    ⟨hT _ (Finset.mem_insert_self _ _) w hw, fun l => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ l))) w hw⟩⟩

theorem prop_implication_n_holds : prop_implication_n_schanuel_main := by
  intro h_antisymmetry partition wedge_leibniz main_result_279 scale h_homogeneous_vanishing dual_prop_1 witt_derivation_formula transition
    h_atlas_condition overlap K _ _ X p t c y D pred_trace hX hB
  classical
  choose tower_function_growth_tower_construction prod_linear_derivation_polynomial off_diagonal_block lie_ideal_dimension_bounds discriminant_product_parametric_polynomial_construction_3 h_chosen hb hch hW hreg using fun P : {P | is_special_point_height_valuation_transfer X P} =>
    existence_of_derivations_and_witnesses main_result_279 scale dual_prop_1 pred_trace hX hB P.2
  obtain ⟨r, s, χ, hsum, hχ⟩ := partition (X.M + 1) {P | is_special_point_height_valuation_transfer X P} tower_function_growth_tower_construction discriminant_product_parametric_polynomial_construction_3
    (zero_and_polar_set_closedness X) (fun P hP a ha => (scale ℂ K X P a ha).1 hP)
    fun P => ⟨hb P, (hch P).isOpen.2, hW P⟩
  choose C h_extend_w hC comp_ring_hom_eq_2 using fun j => (hχ j).2.2
  have h_valuation_filtration := fun i j => transition K X (p + 1) (tower_function_growth_tower_construction (s j)) (tower_function_growth_tower_construction (s i)) (prod_linear_derivation_polynomial (s j)) (prod_linear_derivation_polynomial (s i))
    (off_diagonal_block (s j)) (off_diagonal_block (s i)) (lie_ideal_dimension_bounds (s j)) (lie_ideal_dimension_bounds (s i)) (discriminant_product_parametric_polynomial_construction_3 (s j)) (discriminant_product_parametric_polynomial_construction_3 (s i)) (h_chosen (s j)) (h_chosen (s i))
    (hch (s j)) (hch (s i))
  choose T hT using fun i j => (h_valuation_filtration i j).2
  have pt := fun j => (hch (s j)).point
  have inj : ∀ j, ∀ w ∈ lie_ideal_dimension_bounds (s j), ∀ w' ∈ lie_ideal_dimension_bounds (s j), h_chosen (s j) w = h_chosen (s j) w' → w = w' := by
    intro j w hw w' hw' he
    funext l
    refine root_value_uniqueness main_result_279 (pt j w hw).1 ((hch (s j)).value w hw l) ?_
    rw [he]
    exact (hch (s j)).value w' hw' l
  obtain ⟨V, hV⟩ : ∃ V : Fin r → Fin r → Set (Fin (p + 1) → ℂ), ∀ i j, V i j =
      {w ∈ lie_ideal_dimension_bounds (s j) | h_chosen (s j) w (tower_function_growth_tower_construction (s i)) ≠ 0 ∧
        (h_chosen (s j) w (tower_function_growth_tower_construction (s i)))⁻¹ • h_chosen (s j) w ∈ discriminant_product_parametric_polynomial_construction_3 (s i)} := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin r → (Fin (p + 1) → ℂ) → ℂ, ∀ j, ∀ w ∈ lie_ideal_dimension_bounds (s j),
      maps_to_approximation_maps X (evaluated_atom (prod_linear_derivation_polynomial (s j)) c y) (h_chosen (s j) w) (h j w) :=
    ⟨fun j w => Classical.epsilon (maps_to_approximation_maps X (evaluated_atom (prod_linear_derivation_polynomial (s j)) c y) (h_chosen (s j) w)),
      fun j w hw => Classical.epsilon_spec (hreg (s j) w hw).1⟩
  obtain ⟨monomial_power_basis, hbf⟩ : ∃ monomial_power_basis : Fin r → Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ, ∀ j l, ∀ w ∈ lie_ideal_dimension_bounds (s j),
      maps_to_approximation_maps X (wedge_with_extra_derivation (prod_linear_derivation_polynomial (s j)) c y (off_diagonal_block (s j) l) * ∏ i ∈ Finset.univ.erase l, off_diagonal_block (s j) i)
        (h_chosen (s j) w) (monomial_power_basis j l w) :=
    ⟨fun j l w => Classical.epsilon (maps_to_approximation_maps X
        (wedge_with_extra_derivation (prod_linear_derivation_polynomial (s j)) c y (off_diagonal_block (s j) l) * ∏ i ∈ Finset.univ.erase l, off_diagonal_block (s j) i) (h_chosen (s j) w)),
      fun j l w hw => Classical.epsilon_spec ((hreg (s j) w hw).2 l)⟩
  have prime_spec_base_iff : ∀ i j, ∀ w ∈ V i j, h j w = (fderiv ℂ (T i j) w).det * h i (T i j w) ∧
      ((∀ l, w l ≠ 0 ∧ T i j w l ≠ 0) → ∀ l, ∑ a, monomial_power_basis j a w / proper_subtree a w *
        fderiv ℂ (T i j) w (Pi.single a 1) l =
          (fderiv ℂ (T i j) w).det * (monomial_power_basis i l (T i j w) / proper_subtree l (T i j w))) := by
    intro i j w hw
    rw [hV] at hw
    obtain ⟨h_intro_91, kernel_nonzero, hmem⟩ := hw
    obtain ⟨hTU, h_det_bound, -, det_bound_divisibility, hA⟩ := hT i j w h_intro_91 kernel_nonzero hmem
    have sc : ∀ r v, maps_to_approximation_maps X r (h_chosen (s i) (T i j w)) v → maps_to_approximation_maps X r (h_chosen (s j) w) v := by
      intro r v frame_derivative_formula
      refine scalar_multiple_root_preservation scale kernel_nonzero ?_
      rw [← h_det_bound]
      exact frame_derivative_formula
    exact overlap K X p t (h_chosen (s j) w) (prod_linear_derivation_polynomial (s j)) (prod_linear_derivation_polynomial (s i)) (off_diagonal_block (s j)) (off_diagonal_block (s i)) c y w (T i j w)
      (fun l => monomial_power_basis j l w) (fun l => monomial_power_basis i l (T i j w)) (h j w) (h i (T i j w)) _
      (fun a l => fderiv ℂ (T i j) w (Pi.single a 1) l) (pt j w h_intro_91).1 (hch (s j)).dual
      (hch (s i)).dual (fun l => ⟨(hch (s j)).value w h_intro_91 l, sc _ _ ((hch (s i)).value _ hTU l),
        hbf j l w h_intro_91, sc _ _ (hbf i l _ hTU), fun a => hA a l⟩) (hh j w h_intro_91)
      (sc _ _ (hh i _ hTU)) det_bound_divisibility

  have hA : atlas_condition (fun j => lie_ideal_dimension_bounds (s j)) V T (fun k j w => χ k (h_chosen (s j) w)) h monomial_power_basis := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine ⟨(hch (s j)).isOpen.1, ?_, ?_⟩
      · rw [hV]
        exact (h_valuation_filtration i j).1
      · rw [hV]
        exact Set.sep_subset _ _
    · intro i j w hw
      rw [hV] at hw
      obtain ⟨h_intro_91, kernel_nonzero, hmem⟩ := hw
      obtain ⟨hTU, h_det_bound, h_poly_ideal, -, -⟩ := hT i j w h_intro_91 kernel_nonzero hmem
      have existence_special_eigenvector := pt j w h_intro_91
      have ceiling_quotient_formula : h_chosen (s i) (T i j w) (tower_function_growth_tower_construction (s j)) ≠ 0 := by
        rw [h_det_bound, Pi.smul_apply, smul_eq_mul, existence_special_eigenvector.2.1]
        simpa using kernel_nonzero
      have degree_formula_local_embedding_approximation : (h_chosen (s i) (T i j w) (tower_function_growth_tower_construction (s j)))⁻¹ • h_chosen (s i) (T i j w) = h_chosen (s j) w := by
        rw [h_det_bound, Pi.smul_apply, smul_eq_mul, existence_special_eigenvector.2.1, mul_one, inv_inv, smul_inv_smul₀ kernel_nonzero]
      have unit_shift_lemma : (h_chosen (s i) (T i j w) (tower_function_growth_tower_construction (s j)))⁻¹ • h_chosen (s i) (T i j w) ∈ discriminant_product_parametric_polynomial_construction_3 (s j) := by
        rw [degree_formula_local_embedding_approximation]
        exact existence_special_eigenvector.2.2
      refine ⟨?_, ?_, h_poly_ideal⟩
      · rw [hV]
        exact ⟨hTU, ceiling_quotient_formula, unit_shift_lemma⟩
      · obtain ⟨range_subset_closure, h_bound_96, -⟩ := hT j i (T i j w) hTU ceiling_quotient_formula unit_shift_lemma
        exact inj j _ range_subset_closure w h_intro_91 (by rw [h_bound_96, degree_formula_local_embedding_approximation])
    · intro k j
      exact ⟨(hχ k).1.comp ((hch (s j)).smooth.restrict_scalars ℝ)
        (fun w hw => (pt j w hw).1.1), fun w _ => ((hχ k).2.1 _).1⟩
    · intro k i j w hw
      rw [hV] at hw
      obtain ⟨h_intro_91, kernel_nonzero, hmem⟩ := hw
      obtain ⟨-, h_det_bound, -⟩ := hT i j w h_intro_91 kernel_nonzero hmem
      show χ k (h_chosen (s i) (T i j w)) = χ k (h_chosen (s j) w)
      rw [h_det_bound]
      exact ((hχ k).2.1 _).2 _ (inv_ne_zero kernel_nonzero)
    · intro i j w hw
      by_contra kernel_nonzero
      apply hw.2
      obtain ⟨h1, h2⟩ := comp_ring_hom_eq_2 i _ kernel_nonzero
      rw [hV]
      exact ⟨hw.1, h1, h_extend_w i h2⟩
    · intro j
      refine ⟨{w ∈ lie_ideal_dimension_bounds (s j) | h_chosen (s j) w ∈ C j}, Set.sep_subset _ _,
        (hch (s j)).compact _ (h_extend_w j) (hC j), ?_⟩
      intro w hw
      by_contra kernel_nonzero
      apply hw.2
      obtain ⟨-, h2⟩ := comp_ring_hom_eq_2 j _ kernel_nonzero
      refine ⟨hw.1, ?_⟩
      rwa [(pt j w hw.1).2.1, inv_one, one_smul] at h2
    · intro j w hw
      exact hsum _ (pt j w hw).1
    · intro j
      exact ⟨(witt_derivation_formula K X (p + 1) _ _ _ _ _ _ (lie_ideal_dimension_bounds (s j)) _ (h j) (hch (s j))
        (hch (s j)).isOpen.1 subset_rfl (hh j)).1, fun l => (witt_derivation_formula K X (p + 1) _ _ _ _ _ _
          (lie_ideal_dimension_bounds (s j)) _ (monomial_power_basis j l) (hch (s j)) (hch (s j)).isOpen.1 subset_rfl (hbf j l)).1⟩
    · intro j w hw hnz
      exact h_atlas_condition K X p t _ _ _ _ _ _ c y (h j w) (monomial_power_basis j) (hch (s j)) (hbf j) w hw
        (hh j w hw) hnz
    · intro i j w hw
      exact (prime_spec_base_iff i j w hw).1
    · intro i j w hw hnz
      funext l
      rw [Pi.smul_apply, smul_eq_mul, ← (prime_spec_base_iff i j w hw).2 hnz l, linear_map_single_decomposition]

  have h0 := h_antisymmetry (p + 1) (Fin r) _ _ _ _ _ _ hA
  by_contra hs
  have hsj : ∀ j, evaluated_atom (prod_linear_derivation_polynomial (s j)) c y ≠ 0 := by
    intro j hj
    apply hs
    rw [((wedge_leibniz ℂ K p t D c y 0).2 (prod_linear_derivation_polynomial (s j)) (off_diagonal_block (s j)) (hch (s j)).dual).2.2, hj, mul_zero]
  obtain ⟨P0, hP0, cons_le_sum_pairs⟩ :=
    (h_homogeneous_vanishing K X).2 (Finset.univ.image fun j => (evaluated_atom (prod_linear_derivation_polynomial (s j)) c y)⁻¹)
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum P0 hP0]; exact one_ne_zero)
  obtain ⟨corollary_Q, valuation_compat_4⟩ := comp_ring_hom_eq_2 k P0 hk
  have hP1 := (scale ℂ K X P0 _ (inv_ne_zero corollary_Q)).1 hP0
  obtain ⟨w, h_intro_91, h_psi_orthogonality⟩ := (hch (s k)).surjective_cover _ (h_extend_w k valuation_compat_4) hP1 (by simp [corollary_Q])
  have complex_sign_to_zmod2 := hh k w h_intro_91
  rw [h0 k w h_intro_91, h_psi_orthogonality] at complex_sign_to_zmod2
  obtain ⟨v, frame_derivative_formula⟩ := cons_le_sum_pairs _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  exact nonzero_root_nonzero_value main_result_279 hP1 (hsj k) complex_sign_to_zmod2
    ((scale ℂ K X P0 _ (inv_ne_zero corollary_Q)).2 _ _ frame_derivative_formula)


end bounded_height_framework.schanuel_main
