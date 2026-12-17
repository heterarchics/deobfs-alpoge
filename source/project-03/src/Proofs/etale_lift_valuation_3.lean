module
public import Proofs.char_p_coefficient_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.etale_lift_valuation_closing
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype valuation_subring_integrality_4

public theorem main_integral_closing_statement_etale_lift_valuation_closing_3 : valuation_subring_integrality_4 := by
  intro hIJ left_kernel_of_one_minus_eps hR ι α β γ K _ _ _ _ s ρ b n w θ u v π p _ hp ha c hc S _ _ O t y f hf i j a
  obtain ⟨hinj, hfp, h_divisibility_10, complex_sign_to_zmod2, hF⟩ := hf
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  have h_aeval_zero_4 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      aeval (R := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) t (map (Int.castRingHom _) g) = aeval t g := fun g => by
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have coeff_single_ne_zero : (map (Int.castRingHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) π.Δ).coeff (Finsupp.single 0 π.Δ.totalDegree) ≠ 0 :=
    coeff_nonzero_preserved_mod_p p π.size.2.2.1 hp π.ne_zero.2.2.1
  have h_map_delta_ne_zero : map (Int.castRingHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) π.Δ ≠ 0 := fun h => coeff_single_ne_zero (by rw [h]; simp)
  have h_lower_bound_15 : aeval t π.Δ ≠ 0 := by
    rw [← h_aeval_zero_4]
    exact (map_ne_zero_iff _ hinj).2 h_map_delta_ne_zero
  have pi_hom_map := π.homogeneous.1.map (Int.castRingHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  have total_coeff_degree := pi_hom_map.totalDegree h_map_delta_ne_zero
  have hres : ∀ g : MvPolynomial (Fin (n + 1)) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), g ≠ 0 → ¬ f ∣ rename Fin.succ g :=
    fun g hg => hR _ (n + 1) _ f g (by rw [total_coeff_degree]; exact pi_hom_map) (by rw [total_coeff_degree]; exact coeff_single_ne_zero) hg hfp h_divisibility_10
  have h_aeval_in_o_2 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval t g ∈ O := fun g => by
    rw [← h_aeval_zero_4]; exact (complex_sign_to_zmod2 _).1
  have hsep : ∃ (p₁ p₂ : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (e : ℕ), Polynomial.derivative π.F * p₁ + π.F * p₂ = Polynomial.C π.Δ ^ e := by
    obtain ⟨a₁, a₂, h⟩ := Ideal.mem_span_pair.mp π.separable
    exact ⟨a₂, a₁, 1, by rw [pow_one, ← h]; ring⟩
  let bounded_growth_conditions : StandardEtalePair (MvPolynomial (Fin (n + 2)) ℤ) := ⟨π.F, π.monic.1, Polynomial.C π.Δ, hsep⟩
  letI : Algebra (MvPolynomial (Fin (n + 2)) ℤ) S := (aeval (R := ℤ) t).toRingHom.toAlgebra
  have is_unit_preserved_under_ring_map : bounded_growth_conditions.HasMap y := ⟨by rw [Polynomial.aeval_def]; exact hF, by
    rw [Polynomial.aeval_C]; exact h_lower_bound_15.isUnit⟩
  let ev : bounded_growth_conditions.Ring →+* S := (bounded_growth_conditions.lift y is_unit_preserved_under_ring_map).toRingHom
  have h_eval_commutes : ∀ g, ev (algebraMap _ bounded_growth_conditions.Ring g) = aeval t g := fun g => (bounded_growth_conditions.lift y is_unit_preserved_under_ring_map).commutes g
  have lift_x_eq_y : ev bounded_growth_conditions.X = y := bounded_growth_conditions.lift_X y is_unit_preserved_under_ring_map
  set quadruple_a_plus_eight_b_plus_five : Fin (n + 2) → bounded_growth_conditions.Ring := fun j => algebraMap (MvPolynomial (Fin (n + 2)) ℤ) bounded_growth_conditions.Ring (X j) with h_quadruple_def
  have h_aeval_eq_alg_map : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval quadruple_a_plus_eight_b_plus_five g = algebraMap _ bounded_growth_conditions.Ring g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => first | simp | rw [aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf => simp [hf, quadruple_a_plus_eight_b_plus_five]
  have aeval_ring_hom_eq : (aeval quadruple_a_plus_eight_b_plus_five).toRingHom = algebraMap _ bounded_growth_conditions.Ring := RingHom.ext h_aeval_eq_alg_map
  have h_divisor_exists_2 : IsUnit (aeval quadruple_a_plus_eight_b_plus_five π.Δ) := by
    rw [h_aeval_eq_alg_map]
    have h2 : IsUnit (Polynomial.aeval bounded_growth_conditions.X (Polynomial.C π.Δ)) := StandardEtalePair.hasMap_X.2
    rwa [Polynomial.aeval_C] at h2
  have hFH : π.F.eval₂ (aeval quadruple_a_plus_eight_b_plus_five).toRingHom bounded_growth_conditions.X = 0 := by
    rw [aeval_ring_hom_eq, ← Polynomial.aeval_def]
    exact (StandardEtalePair.hasMap_X (P := bounded_growth_conditions)).1
  obtain ⟨i₀, j₀, existence_special_eigenvector⟩ := π.point
  have hP := existence_special_eigenvector bounded_growth_conditions.Ring quadruple_a_plus_eight_b_plus_five bounded_growth_conditions.X h_divisor_exists_2.unit h_divisor_exists_2.unit_spec.symm hFH
  set xH : Option ι → bounded_growth_conditions.Ring := fun o => h_divisor_exists_2.unit⁻¹.1 * (π.num o).eval₂ (aeval quadruple_a_plus_eight_b_plus_five).toRingHom bounded_growth_conditions.X with hxH
  set int_to_real_addMonoidHom : Fin π.N → bounded_growth_conditions.Ring := fun k => h_divisor_exists_2.unit⁻¹.1 * (π.coeff_invert_map k).eval₂ (aeval quadruple_a_plus_eight_b_plus_five).toRingHom bounded_growth_conditions.X with h_mem_11
  have h_struct_equiv : val_in_adjoin w (xH ∘ some) := hP.1
  have w_height_bound : ∀ j, quadruple_a_plus_eight_b_plus_five j = ∑ q, (π.ℓ j q : bounded_growth_conditions.Ring) * weighted_product_term ρ θ u xH q := hP.2.2.1
  have base_composition_eq : int_to_real_addMonoidHom ∘ π.base = quadruple_a_plus_eight_b_plus_five := hP.2.2.2.1
  have add_monoid_hom_eq : ∀ q, int_to_real_addMonoidHom (π.product q) = π.lead * weighted_product_term ρ θ u xH q := hP.2.2.2.2.1
  have aeval_rel_zero : ∀ i, aeval int_to_real_addMonoidHom (π.rel i) = 0 := hP.2.2.2.2.2.1
  have h_eqn_eval : ∀ k, (π.eqn k).eval₂ (aeval quadruple_a_plus_eight_b_plus_five).toRingHom (int_to_real_addMonoidHom k) = 0 := hP.2.2.2.2.2.2
  have h_ev_comp_eq_aeval : ev.comp (aeval quadruple_a_plus_eight_b_plus_five).toRingHom = (aeval (R := ℤ) t).toRingHom := by
    rw [aeval_ring_hom_eq]; exact RingHom.ext h_eval_commutes
  have h_main_claim_2 : ev (h_divisor_exists_2.unit⁻¹.1) = (aeval t π.Δ)⁻¹ := by
    rw [map_units_inv, IsUnit.unit_spec]
    exact congrArg _ (RingHom.congr_fun h_ev_comp_eq_aeval π.Δ)
  have h_poly_eval_3 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      ev (P.eval₂ (aeval quadruple_a_plus_eight_b_plus_five).toRingHom bounded_growth_conditions.X) = P.eval₂ (aeval (R := ℤ) t).toRingHom y := fun P => by
    rw [Polynomial.hom_eval₂, h_ev_comp_eq_aeval, lift_x_eq_y]
  have hL : ∀ o, ev (xH o) = cone_target_map π t y o := fun o => by
    simp only [xH, cone_target_map, map_mul, h_main_claim_2, h_poly_eval_3]
  have h_ev_quadruple_eq : ∀ j, ev (quadruple_a_plus_eight_b_plus_five j) = t j := fun j => by
    show ev (algebraMap (MvPolynomial (Fin (n + 2)) ℤ) bounded_growth_conditions.Ring (X j)) = t j
    rw [h_eval_commutes, aeval_X]
  have h_ev_eq_t : ∀ j, ev (int_to_real_addMonoidHom (π.base j)) = t j := fun j => by
    rw [show int_to_real_addMonoidHom (π.base j) = quadruple_a_plus_eight_b_plus_five j from congrFun base_composition_eq j, h_ev_quadruple_eq]
  have h_least : val_in_adjoin w (cone_target_map π t y ∘ some) := fun g hg => by
    have := congrArg ev (h_struct_equiv g hg)
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations, map_zero] at this
    simpa [Function.comp_def, hL] using this
  have hint : ∀ k, ev (int_to_real_addMonoidHom k) ∈ O := fun k => by
    refine root_of_monic_poly_in_valuation_subring O ((π.monic.2 k).map (aeval (R := ℤ) t).toRingHom) (fun l => ?_) (r := ev (int_to_real_addMonoidHom k)) ?_
    · rw [Polynomial.coeff_map]; exact h_aeval_in_o_2 _
    · rw [Polynomial.eval_map, ← h_ev_comp_eq_aeval, ← Polynomial.hom_eval₂, h_eqn_eval, map_zero]
  set entry_in_O : Fin π.N → O := fun k => ⟨ev (int_to_real_addMonoidHom k), hint k⟩ with h_entry_in_o_def
  have h_xj_in_o : ∀ g : MvPolynomial (Fin π.N) ℤ, ((aeval entry_in_O g : O) : S) = ev (aeval int_to_real_addMonoidHom g) := fun g => by
    show algebraMap O S _ = _
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations, ring_hom_commutes_with_aeval_gaussian_theta_transformations]
    rfl
  have mv_poly_prop : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      ((aeval (fun j => entry_in_O (π.base j)) g : O) : S) = aeval t g := fun g => by
    show algebraMap O S _ = _
    rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations]
    exact congrArg (fun x => aeval x g) (funext h_ev_eq_t)
  have aeval_homogeneous_scaling_span_integrality_transcendence := π.smooth (IsLocalRing.ResidueField O) (fun k => IsLocalRing.residue O (entry_in_O k))
    (fun i => by
      rw [← ring_hom_commutes_with_aeval_gaussian_theta_transformations, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_xj_in_o, aeval_rel_zero, map_zero,
        map_zero]
      exact zero_lt_one)
    (by
      rw [show ((fun k => IsLocalRing.residue O (entry_in_O k)) ∘ π.base) =
          (fun j => IsLocalRing.residue O (entry_in_O (π.base j))) from rfl, ← ring_hom_commutes_with_aeval_gaussian_theta_transformations,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, mv_poly_prop, ← h_aeval_zero_4]
      exact ((complex_sign_to_zmod2 _).2).2 h_divisibility_10)
    (by
      intro h0
      rw [show ((fun k => IsLocalRing.residue O (entry_in_O k)) ∘ π.base ∘ Fin.succ) =
          (fun j => IsLocalRing.residue O (entry_in_O (π.base j))) ∘ Fin.succ from rfl, ← aeval_rename, ← ring_hom_commutes_with_aeval_gaussian_theta_transformations,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, mv_poly_prop, ← h_aeval_zero_4, map_rename] at h0
      exact hres _ (map_nonzero_mod_p p π.size.2.2.2.2.2.1 hp π.ne_zero.2.2.2.1) (((complex_sign_to_zmod2 _).2).1 h0))
  have h_det_formula : jacobian_det_condition (card (Fin (n + 2))) π.rel (ev ∘ int_to_real_addMonoidHom) (O.valuation · = 1) := by
    rw [Fintype.card_fin]
    exact nonvanishing_transfer_to_valuation O (n + 2) π.rel entry_in_O aeval_homogeneous_scaling_span_integrality_transcendence
  have h_frobenius_lifting : ∀ ξ : Fin (n + 2) → S, ∃ δ, descent_data_frobenius_lifting.p_derivative_structure p ev 1 δ ∧ ∀ j, δ (int_to_real_addMonoidHom (π.base j)) = ξ j := fun ξ => by
    obtain ⟨δ, hδ, left_kernel⟩ := left_kernel_of_one_minus_eps p (Fin (n + 2)) S bounded_growth_conditions ev ξ
    exact ⟨δ, hδ, fun j => by rw [show int_to_real_addMonoidHom (π.base j) = quadruple_a_plus_eight_b_plus_five j from congrFun base_composition_eq j]; exact left_kernel j⟩
  obtain ⟨h_ij_result, h_ring_iso, hij_result⟩ := hIJ p bounded_growth_conditions.Ring S (Fin π.N) ℕ (Fin (n + 2)) O ev int_to_real_addMonoidHom π.base π.rel aeval_rel_zero hint h_det_formula h_frobenius_lifting
  set δ : MvPolynomial ι ℤ → S := fun g => h_ij_result (aeval (xH ∘ some) g) with h_det_eq_7
  have eval_sigma_eq : ev.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom = (aeval (R := ℤ) (cone_target_map π t y ∘ some)).toRingHom :=
    RingHom.ext fun g => by
      show ev (aeval (xH ∘ some) g) = aeval (cone_target_map π t y ∘ some) g
      rw [ring_hom_commutes_with_aeval_gaussian_theta_transformations]
      simp [Function.comp_def, hL]
  have good_delta : is_good_delta p (bounded_integral_presentation.kernel_eval_hom w) (cone_target_map π t y ∘ some) δ := by
    refine ⟨?_, fun G hG => ?_⟩
    · have := h_ring_iso.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom
      rwa [eval_sigma_eq] at this
    · have hG' : aeval w G = 0 := by simpa [bounded_integral_presentation.kernel_eval_hom] using hG
      show h_ij_result (aeval (xH ∘ some) G) = 0
      rw [h_struct_equiv G hG', h_ring_iso.witt_map_zero]
  set eta_to_fourth : β × α × α → S := weighted_product_term ρ θ u (cone_target_map π t y) with h_eta_def_3
  have h_ev_eq_eta : ∀ q, ev (weighted_product_term ρ θ u xH q) = eta_to_fourth q := fun q => by
    simp only [weighted_product_term, eta_to_fourth, map_mul, map_pow, hL]
  have h_lead_ne_zero : (π.lead : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff S p]
    intro hd
    have h1 : π.lead ≤ s := by have := π.size.1; omega
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self
    exact absurd (Nat.le_of_dvd π.ne_zero.2.1 hd) (by omega)
  have h_remainder_10 : ∀ q, eta_to_fourth q ∈ O := fun q => by
    have h := hint (π.product q)
    rw [add_monoid_hom_eq, map_mul, map_natCast, h_ev_eq_eta] at h
    rw [← inv_mul_cancel_left₀ h_lead_ne_zero (eta_to_fourth q)]
    exact mul_mem (nat_cast_inverse_in_valuation_subring p O _) h
  have h_existence_3 : ∀ q, h_ij_result (weighted_product_term ρ θ u xH q) ∈ O := fun q => by
    refine delta_e_in_valuation_subring p O h_ring_iso π.lead _ h_lead_ne_zero (by rw [h_ev_eq_eta]; exact h_remainder_10 q) ?_
    rw [← add_monoid_hom_eq]
    exact hij_result _
  have htS : ∀ j, t j = ∑ q, (π.ℓ j q : S) * eta_to_fourth q := fun j => by
    rw [← h_ev_quadruple_eq, w_height_bound j, map_sum]
    simp only [map_mul, map_intCast, h_ev_eq_eta]
  have height_eq_one_when_in_ring : ¬ O.valuation (t 1) < 1 := by
    intro h
    rw [← aeval_X (R := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) t 1] at h
    refine hres (X 0) (X_ne_zero _) ?_
    rw [rename_X, Fin.succ_zero_eq_one]
    exact ((complex_sign_to_zmod2 _).2).1 h
  obtain ⟨qs, hqs⟩ := exists_unit_valuation_element_valuation_subring_integrality_3 O eta_to_fourth (π.ℓ 1) h_remainder_10 (by rw [← htS]; exact height_eq_one_when_in_ring)
  obtain ⟨a₀, ha₀⟩ := ha
  have hθ₀ : cone_target_map π t y (some (θ a₀)) = 1 := by
    have h := h_least (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using h
  haveI : Nonempty α := ⟨a₀⟩
  obtain ⟨a', ha'⟩ := Finite.exists_max fun a => O.valuation (cone_target_map π t y (some (θ a)))
  have h1 : 1 ≤ O.valuation (cone_target_map π t y (some (θ a'))) := by
    simpa [hθ₀] using ha' a₀
  have hM : O.valuation (eta_to_fourth (qs.1, a', a')) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_remainder_10 _)) ?_
    rw [← hqs]
    simp only [eta_to_fourth, weighted_product_term, map_mul, map_pow]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (ha' _) ρ) _) (ha' _)
  have three_component_ne_zero : cone_target_map π t y (some (θ a')) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact not_le.mpr zero_lt_one h1
  have h_admissibility : valuation_integrality_condition_admissible_structure_main_existence p O (cone_target_map π t y ∘ some ∘ θ) (fun b => δ (X (θ b))) a' := by
    refine ⟨three_component_ne_zero, fun b' => ⟨?_, ?_⟩⟩
    · simp only [Function.comp_apply]
      rw [← O.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 (by rwa [Ne, map_eq_zero]))).2 (ha' b')
    · simp only [δ, aeval_X, Function.comp_apply]
      set scaled_square_minus_one := xH none * xH (some (u qs.1)) * xH (some (θ a')) ^ ρ with h_log_height_bound_14
      have gram_schmidt_norm_bound : ∀ b'', weighted_product_term ρ θ u xH (qs.1, a', b'') = scaled_square_minus_one * xH (some (θ b'')) := fun _ => rfl
      have hE : ∀ b'', ev scaled_square_minus_one ^ p * h_ij_result (xH (some (θ b''))) + cone_target_map π t y (some (θ b'')) ^ p * h_ij_result scaled_square_minus_one ∈ O :=
        fun b'' => by
          rw [← hL, ← h_ring_iso.map_mul, ← gram_schmidt_norm_bound]
          exact h_existence_3 _
      have h_scaled_eq_eta : ∀ b'', ev scaled_square_minus_one * cone_target_map π t y (some (θ b'')) = eta_to_fourth (qs.1, a', b'') := fun b'' => by
        rw [← hL, ← map_mul, ← gram_schmidt_norm_bound, h_ev_eq_eta]
      exact frobenius_cancellation_in_valuation_subring O p (by rw [h_scaled_eq_eta]; exact hM) (hE a') (hE b') (by rw [h_scaled_eq_eta]; exact h_remainder_10 _)
  obtain ⟨i', hi'⟩ := hc S O (cone_target_map π t y ∘ some) δ a' h_least good_delta h_admissibility j
  exact valuation_product_integrality O p ρ b hi' (ha' a) h1 (h_remainder_10 (i', a', a')) (h_remainder_10 (i, a', a'))

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.etale_lift_valuation_closing
