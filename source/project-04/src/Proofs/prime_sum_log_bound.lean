import Mathlib
import Proofs.field_embedding_height_bound
import Proofs.height_one_spectrum
import Proofs.valuation_height_bound_2
import Proofs.dimension_height_bounds
import Proofs.algebraic_closure_transcendence
import Proofs.inertia_core_valuation
import Proofs.frame_invariants_nonzero
import Proofs.derivation_compat
import Proofs.block_matrix_v_property
import Proofs.additive_valuation_construction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.height_one_spectrum_construction

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section


def action_value_output_checking_prop {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (y_is_nonzero : Fin 5 → E) (nested_sum_type_x p : ℕ) : Prop :=
  τ (y_is_nonzero 0) ≠ ι (y_is_nonzero 0) ∧ ∃ kronecker_delta_index : HeightOneSpectrum (𝓞 (join_of_ring_hom_ranges ι τ)), (p : 𝓞 (join_of_ring_hom_ranges ι τ)) ∈ kronecker_delta_index.asIdeal ∧
    Real.log p ≤ Real.log (Core.adic_abv_on_spectrum kronecker_delta_index (join_of_ring_hom_ranges.right ι τ (y_is_nonzero 0) - join_of_ring_hom_ranges.left ι τ (y_is_nonzero 0)))⁻¹ ∧
    ∀ k ≤ nested_sum_type_x, Core.graded_valuation_witt_vectors kronecker_delta_index (fun i => join_of_ring_hom_ranges.left ι τ (y_is_nonzero i)) (fun i => join_of_ring_hom_ranges.right ι τ (y_is_nonzero i)) k

theorem subfield_closure_under_construction {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (S : Subfield product_finite_type) (l : product_finite_type)
    (C : AddSubgroup (augmented_label l).toAffine.Point) (hl : l ∈ S) (hsx : sum_x_coords l C ∈ S) (height_eq_one_when_in_ring : sum_deriv_f_eval l C ∈ S)
    (algebraic_integral_closure_valuation_characterization : sum_2f_plus_x_deriv l C ∈ S) (i : Fin 5) : tuple_l_a_P_Q_R l C i ∈ S := by
  have hn : ∀ n : ℕ, (n : product_finite_type) ∈ S := fun n => natCast_mem S n
  have main_implication_one_holds_number_theoretic_transfer : a_le_t_minus_invR_times_J_t_eq_one l ∈ S := by unfold a_le_t_minus_invR_times_J_t_eq_one; exact neg_mem (add_mem (one_mem S) hl)
  fin_cases i
  · exact hl
  · show a l ∈ S
    unfold a
    exact div_mem (one_mem S) (mul_mem (mul_mem (by exact_mod_cast hn 2) hl) (sub_mem hl (one_mem S)))
  · show P l C ∈ S
    unfold P p
    exact add_mem (div_mem (sub_mem (div_mem main_implication_one_holds_number_theoretic_transfer (by exact_mod_cast hn 3)) hsx) (hn _)) hl
  · show Q l C ∈ S
    unfold Q
    refine div_mem (sub_mem (pow_mem main_implication_one_holds_number_theoretic_transfer 2) (mul_mem (by exact_mod_cast hn 3)
      (sub_mem hl (mul_mem (by exact_mod_cast hn 5) height_eq_one_when_in_ring)))) (mul_mem (by exact_mod_cast hn 9) (pow_mem (hn _) 2))
  · show R l C ∈ S
    unfold R
    have h2 : (2 : product_finite_type) ∈ S := by exact_mod_cast hn 2
    have h3 : (3 : product_finite_type) ∈ S := by exact_mod_cast hn 3
    have h4 : (4 : product_finite_type) ∈ S := by exact_mod_cast hn 4
    have h5 : (5 : product_finite_type) ∈ S := by exact_mod_cast hn 5
    have h7 : (7 : product_finite_type) ∈ S := by exact_mod_cast hn 7
    have h_exp_lower_bound : (27 : product_finite_type) ∈ S := by exact_mod_cast hn 27
    have h_norm_bound_12 : l - 5 * sum_deriv_f_eval l C ∈ S := sub_mem hl (mul_mem h5 height_eq_one_when_in_ring)
    refine div_mem (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem main_implication_one_holds_number_theoretic_transfer 3)) h_exp_lower_bound)
      (div_mem (mul_mem main_implication_one_holds_number_theoretic_transfer h_norm_bound_12) h3)) (sub_mem (mul_mem (mul_mem (neg_mem h4) main_implication_one_holds_number_theoretic_transfer) height_eq_one_when_in_ring) (mul_mem h7 algebraic_integral_closure_valuation_characterization)))
      (mul_mem h2 (pow_mem (hn _) 3))

theorem prime_sum_log_bound_three_hypotheses (ideal_containment_hyp : Core.Core) (pade_approx_main : elliptic_torsion_conjecture.L.pade_approximation_main) (h_product_bound_3 : G.valuation_compatibility_forward) : prime_sum_log_bound_elliptic_curve_torsion_height_bounds := by
  intro K _ _ W _ N T hS prime_ideal_div_tools fr kappa_abs_sum h_field_le
  by_cases h1 : abs_log_height fr.lam ≤ (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ)
  · exact Or.inl h1
  by_cases h2 : (N : ℝ) ≤ 16 * (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) ^ 9
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro Ps hPs
  have hN : 0 < N := hS.1
  obtain ⟨hNF, l_prime_exists, hsub, hfr⟩ := elliptic_torsion_conjecture.F.frame_field_contains_order_n_points_elliptic_curve_torsion_height_bounds_2 K W N T hS fr
  obtain ⟨hl, tower_monotone_upper, h_tower_bound, hx, hy⟩ := hfr fr (Set.mem_insert _ _)
  let _ : NumberField (frame_normal_closure_field fr T) := hNF
  have _ : IsGalois ℚ (frame_normal_closure_field fr T) := l_prime_exists
  let ι : two_torsion_field W →+* frame_normal_closure_field fr T :=
    (algebraMap (two_torsion_field W) (AlgebraicClosure K)).codRestrict (frame_normal_closure_field fr T) (fun x => hsub x x.2)
  let φ : frame_normal_closure_field fr T →+* AlgebraicClosure K := algebraMap (frame_normal_closure_field fr T) (AlgebraicClosure K)
  have bound_add_diophantine_approximation_bounds_7 : ∀ P Q : valuation_ring_structure W, fr.frame_point_map (P + Q) = fr.frame_point_map P + fr.frame_point_map Q := (elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 K W fr).2.1
  let h_val_ring_hom : valuation_ring_structure W →+ (augmented_label fr.lam).toAffine.Point := AddMonoidHom.mk' fr.frame_point_map bound_add_diophantine_approximation_bounds_7
  have h_embed_injective : Function.Injective fr.frame_point_map := (elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 K W fr).2.2.1
  have h_add_order : addOrderOf (fr.frame_point_map T) = N := by
    have := addOrderOf_injective h_val_ring_hom h_embed_injective T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership (frame_normal_closure_field fr T) (AlgebraicClosure K) φ ⟨fr.lam, hl⟩
  have h_applied_7 : m tower_monotone_upper = fr.frame_point_map T := by
    have h_add_order_eq : addOrderOf (m tower_monotone_upper) = N := by rw [addOrderOf_injective m hm tower_monotone_upper, h_tower_bound]
    revert hx hy h_add_order_eq
    rcases tower_monotone_upper with _ | ⟨x, y, hxy⟩
    · intro _ _ h_add_order_eq
      change addOrderOf (m 0) = N at h_add_order_eq
      change m 0 = fr.frame_point_map T
      rw [map_zero] at h_add_order_eq ⊢
      have hN1 : N = 1 := by rw [← h_add_order_eq, addOrderOf_zero]
      rw [hN1] at h_add_order
      exact (AddMonoid.addOrderOf_eq_one_iff.mp h_add_order).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy h_add_order
      rcases fr.frame_point_map T with _ | ⟨x', y', hxy'⟩
      · intro h_add_order _ _
        exfalso
        change addOrderOf (0 : (augmented_label fr.lam).toAffine.Point) = N at h_add_order
        rw [addOrderOf_zero] at h_add_order
        rw [← h_add_order] at h_tower_bound
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp h_tower_bound)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  rcases tower_monotone_upper with _ | ⟨x1, parameter_y_at_least_one, h⟩
  · exfalso
    change addOrderOf (0 : (augmented_label (⟨fr.lam, hl⟩ : frame_normal_closure_field fr T)).toAffine.Point) = N at h_tower_bound
    rw [addOrderOf_zero] at h_tower_bound
    omega
  let lL : frame_normal_closure_field fr T := ⟨fr.lam, hl⟩
  let C := AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)
  have card_eq_n : Nat.card C = N := by rw [Nat.card_zmultiples, h_tower_bound]
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have h_last_bound_2 : lL ≠ 0 := fun h0 => (elliptic_torsion_conjecture.C.frame_lambda_not_zero_or_one_torsion_valuation_bounds_3 K W fr).1 (congrArg Subtype.val h0)
  have l_ne_one : lL ≠ 1 := fun h0 => (elliptic_torsion_conjecture.C.frame_lambda_not_zero_or_one_torsion_valuation_bounds_3 K W fr).2 (congrArg Subtype.val h0)
  have h_tuple_eq_3 : ∀ i, φ (tuple_l_a_P_Q_R lL C i) = tuple_l_a_P_Q_R fr.lam (fr.homogeneous_dynamical_system N T N) i := by
    intro i
    have := (elliptic_torsion_conjecture.F.ring_hom_preserves_point_invariants_elliptic_curve_torsion_height_bounds_2 (frame_normal_closure_field fr T) (AlgebraicClosure K) φ lL m hms C).2.1 i
    rw [AddMonoidHom.map_zmultiples, h_applied_7] at this
    rw [← this]
    show _ = tuple_l_a_P_Q_R fr.lam (AddSubgroup.zmultiples (fr.frame_point_map ((N / N) • T))) i
    rw [Nat.div_self hN, one_smul]
    rfl
  have h_deg : ∀ degree_bound_s : (two_torsion_field W)[X], ∀ i, (degree_bound_s.map (algebraMap (two_torsion_field W) (AlgebraicClosure K))).coeff i ∈ two_torsion_field W :=
    fun degree_bound_s i => by rw [Polynomial.coeff_map]; exact (degree_bound_s.coeff i).2
  have hf : f fr.lam = (f fr.frame_lambda_in_torsion_field).map (algebraMap (two_torsion_field W) (AlgebraicClosure K)) := by
    unfold f
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  have hsym := elliptic_torsion_conjecture.F.division_polynomial_sum_closed_elliptic_curve_torsion_height_bounds_2 K W N T hS fr N dvd_rfl
  have hsx : sum_x_coords fr.lam (fr.homogeneous_dynamical_system N T N) ∈ two_torsion_field W := by
    have := hsym X (fun i => by
      rw [show (X : (AlgebraicClosure K)[X]) = (X : (two_torsion_field W)[X]).map (algebraMap _ _) by simp]
      exact h_deg _ i)
    simpa [sum_x_coords] using this
  have height_eq_one_when_in_ring : sum_deriv_f_eval fr.lam (fr.homogeneous_dynamical_system N T N) ∈ two_torsion_field W := by
    have := hsym (derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map]; exact h_deg _ i)
    simpa [sum_deriv_f_eval] using this
  have algebraic_integral_closure_valuation_characterization : sum_2f_plus_x_deriv fr.lam (fr.homogeneous_dynamical_system N T N) ∈ two_torsion_field W := by
    have := hsym (2 * f fr.lam + X * derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map, show (2 * (f fr.frame_lambda_in_torsion_field).map (algebraMap (two_torsion_field W) (AlgebraicClosure K)) +
          X * ((derivative (f fr.frame_lambda_in_torsion_field)).map (algebraMap (two_torsion_field W) (AlgebraicClosure K)))) =
          (2 * f fr.frame_lambda_in_torsion_field + X * derivative (f fr.frame_lambda_in_torsion_field)).map (algebraMap (two_torsion_field W) (AlgebraicClosure K)) by
        simp [Polynomial.map_add, Polynomial.map_mul]]
      exact h_deg _ i)
    simpa [sum_2f_plus_x_deriv] using this
  have k_char : ∀ i, tuple_l_a_P_Q_R fr.lam (fr.homogeneous_dynamical_system N T N) i ∈ two_torsion_field W := fun i =>
    subfield_closure_under_construction (two_torsion_field W).toSubfield fr.lam _ fr.frame_lambda_in_torsion_field.2 hsx height_eq_one_when_in_ring algebraic_integral_closure_valuation_characterization i
  let y_is_nonzero : Fin 5 → two_torsion_field W := fun i => ⟨tuple_l_a_P_Q_R fr.lam (fr.homogeneous_dynamical_system N T N) i, k_char i⟩
  have hy0 : ∀ i, ι (y_is_nonzero i) = tuple_l_a_P_Q_R lL C i := fun i => Subtype.ext (h_tuple_eq_3 i).symm
  have h_residual_eq : y_is_nonzero 0 = fr.frame_lambda_in_torsion_field := Subtype.ext rfl
  have frame_lambda_eq : ι fr.frame_lambda_in_torsion_field = lL := Subtype.ext rfl

  have hyv : (fun i => ι (y_is_nonzero i)) = tuple_l_a_P_Q_R lL C := funext hy0
  have cone_satisfaction : good_function_structure_probabilistic_independence_bounds y_is_nonzero := (elliptic_torsion_conjecture.G.predicate_preservation_under_ring_hom_holds_alt (two_torsion_field W) (frame_normal_closure_field fr T) ι y_is_nonzero 0).1.mp (by
    rw [hyv]; exact elliptic_torsion_conjecture.V.derivation_bound_property_theorem _ lL h_last_bound_2 l_ne_one C)
  have weighted_sum_bound : ¬ abs_log_height (y_is_nonzero 0) ≤ (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) := by
    rw [h_residual_eq, height_bound_via_valuations.frame_j_equals_lambda]; exact h1
  have h_extra_44 : ¬ Core.auxiliary_polynomial_vanishing_core_height_inequality y_is_nonzero (Core.height_bound_exponent_core_height_inequality kappa_abs_sum) := by
    intro hL
    have hL' := (elliptic_torsion_conjecture.G.predicate_preservation_under_ring_hom_holds_alt (two_torsion_field W) (frame_normal_closure_field fr T) ι y_is_nonzero (Core.height_bound_exponent_core_height_inequality kappa_abs_sum)).2.mpr hL
    rw [hyv] at hL'
    have := pade_approx_main (frame_normal_closure_field fr T) N (Core.height_bound_exponent_core_height_inequality kappa_abs_sum) lL x1 parameter_y_at_least_one h h_last_bound_2 l_ne_one prime_ideal_div_tools h_tower_bound hL'
    exact h2 (by exact_mod_cast this)
  have h_star_proj : abs_log_height lL = abs_log_height fr.lam := (elliptic_torsion_conjecture.G.absolute_value_ring_hom_invariant_proof (frame_normal_closure_field fr T) (AlgebraicClosure K) φ lL).symm
  have hB : Height.logHeight (G.prepend_one_vector y_is_nonzero) / (Module.finrank ℚ (two_torsion_field W) : ℝ) ≤
      5 * abs_log_height fr.lam + 25 * Real.log (6 * N) := by
    have h3 := elliptic_torsion_conjecture.G.log_height_ring_hom_invariant_proof (two_torsion_field W) (frame_normal_closure_field fr T) ι (Fin 6) (G.prepend_one_vector y_is_nonzero) (g_map_nonzero y_is_nonzero)
    rw [g_map_commutes_with_embedding, hyv, group_rank_identity] at h3
    rw [← h3]
    have reduction_coordinate_height_dichotomy := elliptic_torsion_conjecture.V.V_property_instance (frame_normal_closure_field fr T) lL h_last_bound_2 l_ne_one C
    have add_order_eq_n : to_fin_conversion lL C = N := card_eq_n
    rw [add_order_eq_n, h_star_proj] at reduction_coordinate_height_dichotomy
    exact reduction_coordinate_height_dichotomy
  have key : ∀ p ∈ Ps, ∃ τ : two_torsion_field W →+* frame_normal_closure_field fr T, action_value_output_checking_prop ι τ y_is_nonzero (Core.height_bound_exponent_core_height_inequality kappa_abs_sum) p := by
    intro p hp
    obtain ⟨hpp, hMp, w_nonneg_product, hpd, hunit⟩ := hPs p hp
    have hp2 : p ≠ 2 := by rintro rfl; exact w_nonneg_product ⟨3 * N, by ring⟩
    rcases elliptic_torsion_conjecture.F.prime_discriminant_height_or_galois (two_torsion_field W) fr.frame_lambda_in_torsion_field (frame_normal_closure_field fr T) ι p hpp hp2 hpd with
      ⟨v, h_selector_def, ht_result⟩ | ⟨s, hs, w, h_submodule_pow_le, hcong, opaque_X_property_from_group_data⟩
    · exfalso
      obtain ⟨kronecker_delta_index, c, hc, hwc⟩ := h_product_bound_3 (two_torsion_field W) (frame_normal_closure_field fr T) ι v
      have hmem := ring_hom_preserves_ideal_membership_height_one_spectrum_construction ι v kronecker_delta_index c hc hwc p h_selector_def
      obtain ⟨hu1, hu2⟩ := hunit kronecker_delta_index hmem
      obtain ⟨hA1, -⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds (two_torsion_field W) kronecker_delta_index
      have e1 : Core.adic_abv_on_spectrum v (ι fr.frame_lambda_in_torsion_field) = 1 := by rw [hwc, (hA1 _).mpr hu1, one_pow]
      have e2 : Core.adic_abv_on_spectrum v (1 - ι fr.frame_lambda_in_torsion_field) = 1 := by
        rw [show (1 : frame_normal_closure_field fr T) - ι fr.frame_lambda_in_torsion_field = ι (1 - fr.frame_lambda_in_torsion_field) by rw [map_sub, map_one], hwc,
          (hA1 _).mpr hu2, one_pow]
      rcases ht_result with hb | hb
      · exact hb e1
      · exact hb e2
    · rw [frame_lambda_eq] at hs hcong
      obtain ⟨kronecker_delta_index, spectrum_bound, h_spect, h_taylor_error⟩ := existence_of_suitable_spectrum h_product_bound_3 ι y_is_nonzero lL x1 parameter_y_at_least_one h N prime_ideal_div_tools h_tower_bound hy0 p hpp w_nonneg_product
        (Core.height_bound_exponent_core_height_inequality kappa_abs_sum) hMp s hs w h_submodule_pow_le hcong opaque_X_property_from_group_data
      refine ⟨(s : frame_normal_closure_field fr T →+* frame_normal_closure_field fr T).comp ι, ?_, kronecker_delta_index, spectrum_bound, h_spect, h_taylor_error⟩
      rw [h_residual_eq]
      show s (ι fr.frame_lambda_in_torsion_field) ≠ ι fr.frame_lambda_in_torsion_field
      rw [frame_lambda_eq]
      exact hs
  classical
  let morphism_map : ℕ → (two_torsion_field W →+* frame_normal_closure_field fr T) := fun p => if hp : p ∈ Ps then Classical.choose (key p hp) else ι
  have tau_norm_pos : ∀ p (hp : p ∈ Ps), action_value_output_checking_prop ι (morphism_map p) y_is_nonzero (Core.height_bound_exponent_core_height_inequality kappa_abs_sum) p := by
    intro p hp
    have : morphism_map p = Classical.choose (key p hp) := dif_pos hp
    rw [this]
    exact Classical.choose_spec (key p hp)
  have h_alg_indep_apply : 0 ≤ abs_log_height fr.lam := dimension_and_height_bounds.abs_log_height_nonneg _
  have h_log_nonneg_14 : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hK : (0 : ℝ) < kappa_abs_sum := by exact_mod_cast (show (0 : ℕ) < kappa_abs_sum by omega)
  have h_log_height_nonneg_3 : 0 ≤ (10 * fr.H + 50 * Real.log (6 * N)) / kappa_abs_sum + (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) := by
    have : 0 ≤ fr.H := by unfold Frame.H; linarith
    positivity
  have hcard : (Ps.image morphism_map).card ≤ Module.finrank ℚ (two_torsion_field W) := by
    have := Finset.card_le_card_of_injOn (s := Ps.image morphism_map)
      (t := (Finset.univ : Finset (two_torsion_field W →+* AlgebraicClosure (frame_normal_closure_field fr T))))
      (fun τ => (algebraMap (frame_normal_closure_field fr T) (AlgebraicClosure (frame_normal_closure_field fr T))).comp τ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro a _ b _ hab
        exact RingHom.ext fun x =>
          (algebraMap (frame_normal_closure_field fr T) (AlgebraicClosure (frame_normal_closure_field fr T))).injective (DFunLike.congr_fun hab x))
    rw [Finset.card_univ, NumberField.Embeddings.card] at this
    exact this
  have hfin := sum_log_bound_by_fibers Ps morphism_map (Module.finrank ℚ (two_torsion_field W)) hcard
    ((Module.finrank ℚ (two_torsion_field W) : ℝ) ^ 2 * ((10 * fr.H + 50 * Real.log (6 * N)) / kappa_abs_sum + (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ)))
    (by positivity) (by
      intro τ hτ
      obtain ⟨p0, hp0, h_mem_image_2⟩ := Finset.mem_image.mp hτ
      have hspec : ∀ p ∈ Ps.filter (fun p => morphism_map p = τ), action_value_output_checking_prop ι τ y_is_nonzero (Core.height_bound_exponent_core_height_inequality kappa_abs_sum) p := by
        intro p hpf
        obtain ⟨hp, hpτ⟩ := Finset.mem_filter.mp hpf
        have := tau_norm_pos p hp
        rw [hpτ] at this
        exact this
      have p0_in_filtered_set : p0 ∈ Ps.filter (fun p => morphism_map p = τ) := Finset.mem_filter.mpr ⟨hp0, h_mem_image_2⟩
      let height_one_map : ℕ → HeightOneSpectrum (𝓞 (join_of_ring_hom_ranges ι τ)) := fun p =>
        if hpf : p ∈ Ps.filter (fun p => morphism_map p = τ) then Classical.choose (hspec p hpf).2
        else Classical.choose (hspec p0 p0_in_filtered_set).2
      have hw : ∀ p (hpf : p ∈ Ps.filter (fun p => morphism_map p = τ)),
          (p : 𝓞 (join_of_ring_hom_ranges ι τ)) ∈ (height_one_map p).asIdeal ∧
          Real.log p ≤ Real.log (Core.adic_abv_on_spectrum (height_one_map p) (join_of_ring_hom_ranges.right ι τ (y_is_nonzero 0) - join_of_ring_hom_ranges.left ι τ (y_is_nonzero 0)))⁻¹ ∧
          ∀ k ≤ Core.height_bound_exponent_core_height_inequality kappa_abs_sum, Core.graded_valuation_witt_vectors (height_one_map p) (fun i => join_of_ring_hom_ranges.left ι τ (y_is_nonzero i))
            (fun i => join_of_ring_hom_ranges.right ι τ (y_is_nonzero i)) k := by
        intro p hpf
        have : height_one_map p = Classical.choose (hspec p hpf).2 := dif_pos hpf
        rw [this]
        exact Classical.choose_spec (hspec p hpf).2
      have hinj : Set.InjOn height_one_map (Ps.filter (fun p => morphism_map p = τ) : Finset ℕ) := by
        intro a ha b hb hab
        have ha' := (hw a ha).1
        have hb' := (hw b hb).1
        rw [hab] at ha'
        have hpa := (hPs a (Finset.mem_filter.mp ha).1).1
        have hpb := (hPs b (Finset.mem_filter.mp hb).1).1
        obtain ⟨-, -, -, -, chain_link, -⟩ := elliptic_torsion_conjecture.G.height_one_spectrum_valuation_properties_holds (join_of_ring_hom_ranges ι τ) (height_one_map b)
        have := ((chain_link b hpb hb').2 a).mp (by simpa using ha')
        have hba : b ∣ a := by exact_mod_cast this
        exact ((Nat.prime_dvd_prime_iff_eq hpb hpa).mp hba).symm
      have hb := height_spectrum_log_sum_bound ideal_containment_hyp elliptic_torsion_conjecture.G.cross_product_height_bound_holds elliptic_torsion_conjecture.G.predicate_preservation_under_ring_hom_holds_alt ι τ y_is_nonzero cone_satisfaction (hspec p0 p0_in_filtered_set).1 kappa_abs_sum
        h_field_le weighted_sum_bound h_extra_44 _ hB _ height_one_map hinj (fun p hp => (hw p hp).2.1) (fun p hp => (hw p hp).2.2)
      have total_coeff_degree : (Module.finrank ℚ (join_of_ring_hom_ranges ι τ) : ℝ) ≤ (Module.finrank ℚ (two_torsion_field W) : ℝ) ^ 2 := by
        exact_mod_cast difference_field_rank_bound ι τ
      have h2B : 2 * (5 * abs_log_height fr.lam + 25 * Real.log (6 * N)) / kappa_abs_sum + (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) ≤
          (10 * fr.H + 50 * Real.log (6 * N)) / kappa_abs_sum + (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) := by
        have : 2 * (5 * abs_log_height fr.lam + 25 * Real.log (6 * N)) ≤ 10 * fr.H + 50 * Real.log (6 * N) := by
          unfold Frame.H; linarith
        have := div_le_div_of_nonneg_right this hK.le
        linarith
      calc _ ≤ _ := hb
        _ ≤ (Module.finrank ℚ (join_of_ring_hom_ranges ι τ) : ℝ) *
            ((10 * fr.H + 50 * Real.log (6 * N)) / kappa_abs_sum + (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ)) :=
          mul_le_mul_of_nonneg_left h2B (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right total_coeff_degree h_log_height_nonneg_3)
  calc _ ≤ _ := hfin
    _ = _ := by ring


end

end elliptic_torsion_conjecture.F.height_one_spectrum_construction

namespace elliptic_torsion_conjecture.F

theorem prime_sum_log_bound_two_hypotheses (ideal_containment_hyp : Core.Core) (pade_approx_main : elliptic_torsion_conjecture.L.pade_approximation_main) : prime_sum_log_bound_elliptic_curve_torsion_height_bounds :=
  height_one_spectrum_construction.prime_sum_log_bound_three_hypotheses ideal_containment_hyp pade_approx_main elliptic_torsion_conjecture.G.dual_valuation_lifting_height_bounds_and_derivations

end elliptic_torsion_conjecture.F
