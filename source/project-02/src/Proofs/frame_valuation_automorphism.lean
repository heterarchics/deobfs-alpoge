import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

private theorem frame_K_eq_valuation_minus_one (cl : conjecture_bundle_reduced_basis_valuation) (hD : derivation_valuation_shift_property) {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (Y : Frame k F) (R : valuation_subring_data_reduced_basis_valuation k F) {t : F} (ht : Y.D t = 1) (h : R.to_fin_conversion t ≠ 0) : Y.K R = R.to_fin_conversion t - 1 := by
  have hz := R.valuation_uniformizer_val cl.h_val_surjective
  obtain ⟨h0, hK⟩ := Y.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula R hz
  have := (((hD k F Y R _ hz).1 0 _ (derivation_restrict_scalars_zero ((Y.D R.frame_K_of_other_place)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.height_one_valuation_one cl.valuation_log_index_multiplicative_height_valuation_decompositio]) t h).2
  rw [hK, ← R.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio h0, ← this]
  simp [ht]

open IntermediateField in
theorem prop_chain_to_automorphism_orbit_separation : prop_chain_to_lattice_reduction_valuation_main_results_6 := by
  intro cl hK hD k F _ _ _ hc X hg P Q hPQ
  have := hc.char_zero_k
  obtain ⟨E, hE⟩ : ∃ E : divisor_data k F, E = Finsupp.single P 1 + Finsupp.single Q 1 := ⟨_, rfl⟩
  have deg : E.degree_2 = 2 := by rw [hE, add_is_additive, witt_vector_single_valuation, witt_vector_single_valuation]; rfl
  have nonvanishing_product_lambda_action_and_filtration : E P = 1 := by simp [hE, hPQ]
  have ring_of_integers_equiv_primitive_recursive_computability : E Q = 1 := by simp [hE, hPQ]
  have inverse_complexity_factor : ∀ R, R ≠ P → R ≠ Q → E R = 0 := fun R h h' => by simp [hE, h, h']
  have e0 : ∀ R, 0 ≤ E R := fun R => by
    simp only [hE, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨-, -, -, -, hex, hsum, -⟩ := (hK k F X).2 E
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero, polynomial_expression_quadratic_form_packing_bounds⟩ := hex (by rw [hg, deg]; norm_num) P
  replace polynomial_expression_quadratic_form_packing_bounds : P.to_fin_conversion f = -1 := by omega
  have low : ∀ R, -E R ≤ R.to_fin_conversion f := fun R => (R.iff_le_valuation rational_in_zmultiples_implies_zero).1 ((cl.valuation_ring_membership k F E f).1 hf R)
  have implies_E : ∀ c, f ≠ algebraMap k F c := fun c h => by
    have := cl.trivial_on_base k F P c (by rintro rfl; exact rational_in_zmultiples_implies_zero (by simpa using h))
    rw [← h] at this
    omega
  have eval_mv_poly_times_discriminant_power : Q.to_fin_conversion f = -1 := by
    by_contra h
    have h1 : (1 : F) ∈ bounded_element_submodule k (Finsupp.single P 1 : divisor_data k F) := (cl.valuation_ring_membership k F _ _).2 fun R => Or.inr (by
      rw [R.height_one_valuation_one cl.valuation_log_index_multiplicative_height_valuation_decompositio, Finsupp.single_apply]
      split_ifs <;> norm_num)
    have h2 : f ∈ bounded_element_submodule k (Finsupp.single P 1 : divisor_data k F) := (cl.valuation_ring_membership k F _ _).2 fun R => Or.inr (by
      have := low R
      by_cases hR : R = P
      · simp [hR, polynomial_expression_quadratic_form_packing_bounds]
      · rw [Finsupp.single_eq_of_ne hR]
        by_cases hR' : R = Q
        · subst hR'
          omega
        · rwa [inverse_complexity_factor R hR hR'] at this)
    have h3 := cl.finrank_degree k F (Finsupp.single P 1) (by rw [hg, witt_vector_single_valuation]; norm_num)
    rw [hg, witt_vector_single_valuation] at h3
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨1, h1⟩ : bounded_element_submodule k (Finsupp.single P 1 : divisor_data k F))
      (by simp)).1 (by omega) ⟨f, h2⟩
    exact implies_E c (by rw [Algebra.algebraMap_eq_smul_one]; exact (congrArg Subtype.val hc).symm)
  obtain ⟨fin, total_coeff_degree⟩ := cl.derivation_negativity_degree k F f implies_E
  have two : finrank k⟮f⟯ F = 2 := by
    have mem : ∀ R, R.to_fin_conversion f = -1 → R ∈ (property_closed_under_division k f).support := fun R h => by
      rw [Finsupp.mem_support_iff, valuation_agrees_with cl.valuation_finite_support_3 rational_in_zmultiples_implies_zero]
      omega
    rw [divisor_data.derivation_negativity_degree, Finsupp.sum, Finset.sum_eq_add_of_mem P Q (mem P polynomial_expression_quadratic_form_packing_bounds) (mem Q eval_mv_poly_times_discriminant_power) hPQ fun R _ h => by
      have := low R
      rw [inverse_complexity_factor R h.1 h.2] at this
      rw [valuation_agrees_with cl.valuation_finite_support_3 rational_in_zmultiples_implies_zero]
      omega, valuation_agrees_with cl.valuation_finite_support_3 rational_in_zmultiples_implies_zero, valuation_agrees_with cl.valuation_finite_support_3 rational_in_zmultiples_implies_zero, polynomial_expression_quadratic_form_packing_bounds, eval_mv_poly_times_discriminant_power] at total_coeff_degree
    omega
  have : Algebra.IsQuadraticExtension k⟮f⟯ F := ⟨two⟩
  have := (cl.intermediate_field k F k⟮f⟯ fun h => by
    obtain ⟨c, hc⟩ := mem_bot.1 (h ▸ mem_adjoin_simple_self k f)
    exact implies_E c hc.symm).1
  have : Nontrivial (F ≃ₐ[k⟮f⟯] F) := Finite.one_lt_card_iff_nontrivial.1 (by
    rw [IsGalois.card_aut_eq_finrank, two]
    norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : F ≃ₐ[k⟮f⟯] F)
  have σf : σ f = f := σ.commutes (AdjoinSimple.gen k f)
  have h_sigma_ne_zero : ∀ c, σ (algebraMap k F c) = algebraMap k F c := (σ.restrictScalars k).commutes
  have tr : ∀ (R : valuation_subring_data_reduced_basis_valuation k F) g, (R.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ)).to_fin_conversion (σ g) = R.to_fin_conversion g := fun R g =>
    (cl.frame_place_compat k F F (FieldIsomorphism.alg_equiv_to_composite_equiv σ) R g).1
  have hQ : Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ) = P := by
    by_contra h
    by_cases h' : Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ) = Q
    · exact hσ ((cl.inertia k k⟮f⟯ F Q f⁻¹ (by rw [Q.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio rational_in_zmultiples_implies_zero, eval_mv_poly_times_discriminant_power]; rfl)).2 σ 1 h'
        (eq_of_radius_eq (by ext; rfl)) (by simp [σf]))
    · have h1 := low (Q.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ))
      have h2 := tr Q f
      rw [inverse_complexity_factor _ h h'] at h1
      rw [σf] at h2
      omega
  obtain ⟨D, hD1⟩ := cl.exists_derivation_unit k F f implies_E
  let Y : Frame k F := ⟨f, D, hD1⟩
  have bound_upper_root_height_bounds_3 := frame_K_eq_valuation_minus_one cl hD Y P hD1 (by omega)
  have h_frame_k_eq := frame_K_eq_valuation_minus_one cl hD Y Q hD1 (by omega)
  have shift : ∀ c, f - algebraMap k F c ∈ bounded_element_submodule k E := fun c => Submodule.sub_mem _ hf
    ((cl.valuation_ring_membership k F _ _).2 fun R => R.val_mono_valuation_algebraic_properties_3 (by have := e0 R; omega) (R.zero_algebraMap cl.trivial_on_base c))
  have key : ∀ R ∈ (Y.K.support.erase P).erase Q, Y.K R = 1 ∧ R.to_fin_conversion (f - algebraMap k F (R.val f)) = 2 := by
    intro R hR
    simp only [Finset.mem_erase, Finsupp.mem_support_iff] at hR
    have h0 := low R
    rw [inverse_complexity_factor R hR.2.1 hR.1] at h0
    have h1 := (R.iff_le_valuation (sub_ne_zero.2 (implies_E _))).1 (R.val_reduction_step cl (Or.inr h0))
    have h2 := frame_K_eq_valuation_minus_one cl hD Y R (t := f - algebraMap k F (R.val f)) (by simp [Y, hD1]) (by omega)
    have h3 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (implies_E _)) {R}
    rw [Finset.sum_singleton, inverse_complexity_factor R hR.2.1 hR.1] at h3
    omega
  refine ⟨σ.restrictScalars k, fun g => hQ ▸ tr Q g, (Y.K.support.erase P).erase Q, ?_, fun R hR g => ?_⟩
  · have h := cl.rank_formula_3 k F Y
    rw [hg, divisor_data.degree_2, Finsupp.sum, ← Finset.add_sum_erase _ _ (a := P) (Finsupp.mem_support_iff.2 (by omega)),
      ← Finset.add_sum_erase _ _ (a := Q) (Finset.mem_erase.2 ⟨hPQ.symm, Finsupp.mem_support_iff.2 (by omega)⟩),
      Finset.sum_congr rfl fun R hR => (key R hR).1, Finset.sum_const, nsmul_one] at h
    omega
  · have : R.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ) = R := by
      by_contra h
      have h1 := tr R (f - algebraMap k F (R.val f))
      have h2 := hsum _ (shift (R.val f)) (sub_ne_zero.2 (implies_E _)) {R.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ), R}
      rw [map_sub, σf, h_sigma_ne_zero] at h1
      rw [Finset.sum_pair h, h1, (key R hR).2] at h2
      have := e0 R
      have := e0 (R.map_3 (FieldIsomorphism.alg_equiv_to_composite_equiv σ))
      omega
    have h := tr R g
    rwa [this] at h

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
