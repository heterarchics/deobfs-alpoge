import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace log_height_bound_on_extensions

theorem laurent_derivative_of_linear_plus_X {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hahn_algebra_map_single_zero]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def derivation_restrict_to_int {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (norm_quotient_bound : Derivation F L M) : Derivation ℤ L M where
  toFun := norm_quotient_bound
  map_add' := norm_quotient_bound.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (norm_quotient_bound x)
    exact (map_zsmul norm_quotient_bound n x).trans h1.symm
  map_one_eq_zero' := norm_quotient_bound.map_one_eq_zero
  leibniz' := norm_quotient_bound.leibniz

theorem int_derivation_agrees_with_F_derivation {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (norm_quotient_bound : Derivation F L M) (f : L) :
    derivation_restrict_to_int norm_quotient_bound f = norm_quotient_bound f := rfl

theorem product_order_zero_coeff_product {F : Type} [Field F] {Y W : F⸨X⸩} {b c : F} (hY : Y.order = 0)
    (hb : Y.coeff 0 = b) (corollary_Q : b ≠ 0) (hW : W.order = 0) (hc : W.coeff 0 = c) (hc0 : c ≠ 0) :
    (Y * W).order = 0 ∧ (Y * W).coeff 0 = b * c := by
  have log_height_nonneg_4 : Y ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hb; exact corollary_Q hb.symm
  have h_w_nonneg : W ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hc; exact hc0 hc.symm
  refine ⟨by rw [HahnSeries.order_mul log_height_nonneg_4 h_w_nonneg, hY, hW, add_zero], ?_⟩
  have := HahnSeries.coeff_mul_order_add_order Y W
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hY, hW, add_zero] at this
  rw [this, hb, hc]

theorem quotient_constant_term_of_order_zero {F : Type} [Field F] (c : F) {Z : F⸨X⸩} {z : F} (morphism_evaluation_at_points : Z.order = 0)
    (hz : Z.coeff 0 = z) (norm_nonneg_z : z ≠ 0) : (algebraMap F F⸨X⸩ c / Z).coeff 0 = c / z := by
  have h_z_nonneg : Z ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hz; exact norm_nonneg_z hz.symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hC : algebraMap F F⸨X⸩ c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have q_le_exp_z : algebraMap F F⸨X⸩ c / Z * Z = algebraMap F F⸨X⸩ c := div_mul_cancel₀ _ h_z_nonneg
  have zero_character_bounded_denominator : algebraMap F F⸨X⸩ c / Z ≠ 0 := div_ne_zero hC h_z_nonneg
  have add_order_eq_n : (algebraMap F F⸨X⸩ c / Z).order = 0 := by
    have h1 := HahnSeries.order_mul zero_character_bounded_denominator h_z_nonneg
    rw [q_le_exp_z, morphism_evaluation_at_points, add_zero, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h1
    rw [LaurentSeries.algebraMap_apply]
    exact h1.symm
  have h2 := HahnSeries.coeff_mul_order_add_order (algebraMap F F⸨X⸩ c / Z) Z
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, add_order_eq_n, morphism_evaluation_at_points, hz, add_zero, q_le_exp_z] at h2
  have h3 : (algebraMap F F⸨X⸩ c).coeff 0 = c := by simp [LaurentSeries.algebraMap_apply]
  rw [h3] at h2
  rw [eq_div_iff norm_nonneg_z, ← h2]

theorem order_one_mul_scalar {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {θ : F⸨X⸩} (c : F)
    (h : laurent_series_derivative_span_condition 1 A θ) : laurent_series_derivative_span_condition 1 A (algebraMap F F⸨X⸩ c * θ) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      h.1 n hn, smul_zero]
  · have := Submodule.smul_mem _ (algebraMap F A c) h.2
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem finite_place_integer_bound_valuation_bounds_and_contradictions {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (z : ℤ) :
    v (z : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v]
  have := FinitePlace.norm_le_one F v.maximalIdeal (z : 𝓞 F)
  simpa using this

theorem unique_threshold_index {m1 double_poly_map : ℝ≥0∞} (h1 : m1 < ⊤) (h2 : double_poly_map < ⊤) :
    ∃ s : ℕ, 0 < s ∧ 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m1) ≤ 1 ∧
      16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * double_poly_map) ≤ 1 := by
  have t : ∀ m : ℝ≥0∞, m < ⊤ → ∀ᶠ s : ℕ in atTop, 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m) ≤ 1 := by
    intro m hm
    have h0 : Tendsto (fun s : ℕ => ((s ^ 2 : ℕ) : ℝ≥0∞)⁻¹) atTop (nhds 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h3 : Tendsto (fun s : ℕ => 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m)) atTop (nhds 0) := by
      have := ENNReal.Tendsto.const_mul (a := 16) (ENNReal.Tendsto.mul_const h0 (Or.inr hm.ne))
        (Or.inr ENNReal.ofNat_ne_top)
      simp only [zero_mul, mul_zero] at this
      refine this.congr fun s => ?_
      simp [Nat.cast_pow, ENNReal.inv_pow]
    exact (h3.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  obtain ⟨s, ⟨hs1, pfaffian_as_determinant_of_submatrix⟩, hs0⟩ := (((t m1 h1).and (t double_poly_map h2)).and (eventually_gt_atTop 0)).exists
  exact ⟨s, hs0, hs1, pfaffian_as_determinant_of_submatrix⟩

theorem order_one_from_derivation_condition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (loc : main_wit_existence_statement) (g : ℕ) (j : K →ₐ[F] F⸨X⸩) (hgen : transcendental_growth_condition F K g)
    (ht : ∃ t, (j t).order = 1) (norm_quotient_bound : Derivation F F⸨X⸩ F⸨X⸩)
    (hD0 : ∀ f, norm_quotient_bound f = LaurentSeries.derivative F f) (s : Set K) (f x : K) (hx : norm_quotient_bound (j x) = 1)
    (h : ∀ (M : Type) [AddCommGroup M] [Module K M] (D : Derivation ℤ K M)
      (O : ValuationSubring K), has_rational_expansion O D s (f • D x)) :
    laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) (j f) := by
  let _ : Algebra K F⸨X⸩ := (j : K →+* F⸨X⸩).toAlgebra
  let D : Derivation ℤ K F⸨X⸩ :=
    { toFun := fun u => norm_quotient_bound (j u)
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun n u => by
        simp only [RingHom.id_apply]
        rw [map_zsmul j n u, map_zsmul norm_quotient_bound n (j u)]
      map_one_eq_zero' := by
        show norm_quotient_bound (j 1) = 0
        rw [map_one]
        exact norm_quotient_bound.map_one_eq_zero
      leibniz' := fun a b => by
        show norm_quotient_bound (j (a * b)) = a • norm_quotient_bound (j b) + b • norm_quotient_bound (j a)
        rw [map_mul, norm_quotient_bound.leibniz]
        rfl }
  have hD : ∀ u, D u = norm_quotient_bound (j u) := fun u => rfl
  refine loc F K g j hgen ht (j f) fun O _ => ?_
  have hm := h F⸨X⸩ D O
  have e : f • D x = j f := by
    rw [hD, hx, Algebra.smul_def, mul_one]
    rfl
  rw [has_rational_expansion, e] at hm
  refine AddSubgroup.closure_mono ?_ hm
  rintro m ⟨a, ha, u, hu, -, rfl⟩
  refine ⟨a, ha, u, hu, ?_⟩
  rw [Algebra.smul_def, hD, hD0]
  rfl

theorem ring_hom_commutes_aeval_laurent_series_derivations_and_scaling_bounds {A B : Type} [Ring A] [Ring B] (f : A →+* B) (x : A) (p : ℤ[X]) :
    f (aeval x p) = aeval (f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

end log_height_bound_on_extensions

theorem condition_holds_2 : condition_5 := by
  intro valuation_ext_2 loc eval2_zero_iff_eventually_zero h_intro_51 law two existence_result term_xvznur h_condition_10 n r α β B hn hFH
  obtain ⟨N, hN, bilinear_form_action_on_basis⟩ := h_condition_10 n hn
  obtain ⟨R, hR, homogeneous_submodule_as_span⟩ := term_xvznur n hn
  obtain ⟨N', hN', hsep⟩ := existence_result n hn
  have h_integral_sep := (hsep ℂ (by exact_mod_cast hN')).2
  rw [Polynomial.map_mul] at h_integral_sep
  have h_of_mul_left := h_integral_sep.of_mul_left
  have h_last_component_33 : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)).natDegree = 3 := by
    have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)) = X ^ 3 - C 2 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      rw [← map_ofNat C 2]
    rw [this, Polynomial.natDegree_X_pow_sub_C]
  have hm1 := law.2 _ h_of_mul_left h_last_component_33.ge
  have exponential_inverse_for_level_two := law.2 _ h_integral_sep (by
    rw [Polynomial.natDegree_mul h_of_mul_left.ne_zero h_integral_sep.of_mul_right.ne_zero]
    omega)
  obtain ⟨s, hs0, hs1, pfaffian_as_determinant_of_submatrix⟩ := log_height_bound_on_extensions.unique_threshold_index hm1 exponential_inverse_for_level_two
  set M : ℤ := N * (small (n + 1) : ℤ) with matrix_def_proof
  have hM : M ≠ 0 := mul_ne_zero hN (by exact_mod_cast (Nat.factorial_pos _).ne')
  refine ⟨|α| * r * Real.log |(M : ℝ)| + B + r * Real.log R + r * Real.log s, ?_⟩
  intro F _ _ a b c hr hb hc hab hac
  obtain ⟨K, _, _, x, y, w, j, hy2, exists_lift_with_decomposition, h_im_le_flatness, h_nilpotent, witness_decomposition, hgen, h_main_bound_4⟩ :=
    bilinear_form_action_on_basis F a b c hb hc hab hac
  obtain ⟨S, hS, hS0, hS1⟩ := valuation_ext_2.nonvanishing_spectrum_set F M hM
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, h_im_le_flatness.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, commutator_in_r⟩ := valuation_ext_2.conjunction_2 F K (n + 1) j (Nat.succ_pos n) hgen ht
  have h_height_bound_23 : ∀ v ∉ S, height_bounds_product_formula (n + 1) (valuation_adjoin_subalgebra j) v.1 := by
    intro v frame_derivative_formula
    have h1 := hS v frame_derivative_formula
    have hN1 := log_height_bound_on_extensions.finite_place_integer_bound_valuation_bounds_and_contradictions v N
    have hs1 := log_height_bound_on_extensions.finite_place_integer_bound_valuation_bounds_and_contradictions v (small (n + 1) : ℤ)
    rw [matrix_def_proof, Int.cast_mul, map_mul] at h1
    have valuation_bound_submodule_2 : 0 ≤ v N := apply_nonneg _ _
    have hs0 : 0 ≤ v ((small (n + 1) : ℤ) : F) := apply_nonneg _ _
    have e1 : v (N : F) = 1 := by nlinarith
    have e2 : v ((small (n + 1) : ℤ) : F) = 1 := by nlinarith
    exact commutator_in_r v (by exact_mod_cast e2) (h_main_bound_4 v e1)
  have hle := hFH F F hr (valuation_adjoin_subalgebra j) S hpc h_height_bound_23 1 one_pos
  simp only [Module.finrank_self, Nat.cast_one, one_mul] at hle
  obtain ⟨norm_quotient_bound, hD0⟩ := valuation_ext_2.leibniz F
  have rep_zero_witness : norm_quotient_bound (j x) = 1 := by rw [hD0, h_im_le_flatness.1, log_height_bound_on_extensions.laurent_derivative_of_linear_plus_X]
  have hyw := log_height_bound_on_extensions.product_order_zero_coeff_product h_im_le_flatness.2.1 h_im_le_flatness.2.2.1 h_im_le_flatness.2.2.2 h_nilpotent.2.1 h_nilpotent.2.2.1 h_nilpotent.2.2.2
  have log_height_nonneg_4 : j y ≠ 0 := by
    intro h0
    have := h_im_le_flatness.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have h_w_nonneg : j w ≠ 0 := by
    intro h0
    have := h_nilpotent.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hc this.symm
  have h_sq_eq_product : j y ^ 2 = j x ^ 3 - 2 := by rw [← map_pow, hy2, map_sub, map_pow, map_ofNat]
  have h_choose_9 : y * w ≠ 0 := by
    intro h0
    apply mul_ne_zero log_height_nonneg_4 h_w_nonneg
    rw [← map_mul, h0, map_zero]
  have opaque_X_property_from_group_data : ∀ f : K, j f ∈ Subfield.closure (valuation_adjoin_subalgebra j : Set F⸨X⸩) := by
    intro f
    obtain ⟨e, he0, he, hef⟩ := (valuation_ext_2.cardinality_delta_norm_bounds F K (n + 1) j hgen ht).2.2 f
    have h1 : j e ∈ valuation_adjoin_subalgebra j := Algebra.subset_adjoin ⟨e, he, rfl⟩
    have h2 : j (e * f) ∈ valuation_adjoin_subalgebra j := Algebra.subset_adjoin ⟨e * f, hef, rfl⟩
    have poly_subst_rename : j e ≠ 0 := (_root_.map_ne_zero j).mpr he0
    have : j f = j (e * f) / j e := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure {j x, j y, j w} ≤ Subfield.closure (valuation_adjoin_subalgebra j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [opaque_X_property_from_group_data x, opaque_X_property_from_group_data y, opaque_X_property_from_group_data w]
  set θ := j ((R : K) / (y * w)) with hθ
  set θ' := j ((R : K) / y) with h_theta_2
  have h_theta_mem : θ = (R : F⸨X⸩) / (j y * j w) := by rw [hθ, map_div₀, map_natCast, map_mul]
  have h_prim_component : θ' = (R : F⸨X⸩) / j y := by rw [h_theta_2, map_div₀, map_natCast]
  have h_siegel_exists : θ.coeff 0 = R / (b * c) := by
    rw [h_theta_mem, ← map_natCast (algebraMap F F⸨X⸩) R]
    exact log_height_bound_on_extensions.quotient_constant_term_of_order_zero _ hyw.1 hyw.2 (mul_ne_zero hb hc)
  have h_coeff_zero_2 : θ'.coeff 0 = R * c / (b * c) := by
    rw [h_prim_component, ← map_natCast (algebraMap F F⸨X⸩) R,
      log_height_bound_on_extensions.quotient_constant_term_of_order_zero _ h_im_le_flatness.2.1 h_im_le_flatness.2.2.1 h_im_le_flatness.2.2.2]
    field_simp
  have h_laurent_span_cond : laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) θ :=
    log_height_bound_on_extensions.order_one_from_derivation_condition loc (n + 1) j hgen ht norm_quotient_bound hD0 {x, y, w} _ x rep_zero_witness
      fun M _ _ D O => (homogeneous_submodule_as_span K M D O x y w h_choose_9 hy2 exists_lift_with_decomposition).2
  have h_derivative_span : laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) θ' :=
    log_height_bound_on_extensions.order_one_from_derivation_condition loc (n + 1) j hgen ht norm_quotient_bound hD0 {x, y, w} _ x rep_zero_witness
      fun M _ _ D O => (homogeneous_submodule_as_span K M D O x y w h_choose_9 hy2 exists_lift_with_decomposition).1
  have hint : ∀ v : FinitePlace F, integer_valued_on_kernel 1 (valuation_adjoin_subalgebra j) θ v.1 ∧
      integer_valued_on_kernel 1 (valuation_adjoin_subalgebra j) θ' v.1 := by
    intro v
    have hs' := fun O => homogeneous_submodule_as_span F⸨X⸩ F⸨X⸩ (log_height_bound_on_extensions.derivation_restrict_to_int norm_quotient_bound) O (j x) (j y) (j w)
      (mul_ne_zero log_height_nonneg_4 h_w_nonneg) h_sq_eq_product (by
        rw [← map_pow, exists_lift_with_decomposition]
        exact log_height_bound_on_extensions.ring_hom_commutes_aeval_laurent_series_derivations_and_scaling_bounds (j : K →+* F⸨X⸩) x (frame_implies_derivative_nonvanishing n))
    refine ⟨fun O _ => ?_, fun O _ => ?_⟩
    · obtain ⟨u, hu, complex_sign_to_zmod2⟩ := eval2_zero_iff_eventually_zero F⸨X⸩ (log_height_bound_on_extensions.derivation_restrict_to_int norm_quotient_bound) O _ _ (hs' O).2
      refine ⟨u, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hu, ?_⟩
      rw [log_height_bound_on_extensions.int_derivation_agrees_with_F_derivation, log_height_bound_on_extensions.int_derivation_agrees_with_F_derivation, rep_zero_witness, smul_eq_mul, mul_one,
        hD0] at complex_sign_to_zmod2
      rw [pow_one, h_theta_mem]
      exact complex_sign_to_zmod2
    · obtain ⟨u, hu, complex_sign_to_zmod2⟩ := eval2_zero_iff_eventually_zero F⸨X⸩ (log_height_bound_on_extensions.derivation_restrict_to_int norm_quotient_bound) O _ _ (hs' O).1
      refine ⟨u, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hu, ?_⟩
      rw [log_height_bound_on_extensions.int_derivation_agrees_with_F_derivation, log_height_bound_on_extensions.int_derivation_agrees_with_F_derivation, rep_zero_witness, smul_eq_mul, mul_one,
        hD0] at complex_sign_to_zmod2
      rw [pow_one, h_prim_component]
      exact complex_sign_to_zmod2
  set k : F := (s : F)⁻¹ with hk
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0.ne'
  have h_intro_121 : (R : F) ≠ 0 := by exact_mod_cast hR
  have galois_root_ge_one : (R : F⸨X⸩) ≠ 0 := by
    rw [← map_natCast (algebraMap F F⸨X⸩)]
    exact (_root_.map_ne_zero _).2 h_intro_121
  have wronskian_valuation_bounds : y ^ 2 = aeval x ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F)) := by
    rw [hy2, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_sub, map_pow,
      Polynomial.aeval_X, map_ofNat]
  have term_rlfrrq : (y * w) ^ 2 = aeval x (((X ^ 3 - 2) * frame_implies_derivative_nonvanishing n : ℤ[X]).map (Int.castRingHom F)) := by
    rw [mul_pow, hy2, exists_lift_with_decomposition, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_mul, map_sub,
      map_pow, Polynomial.aeval_X, map_ofNat]
  have trace_adjoin_simple : hahn_series_embedding_condition j x (y * w) a (b * c) :=
    ⟨h_im_le_flatness.1, by rw [map_mul]; exact hyw.1, by rw [map_mul]; exact hyw.2, mul_ne_zero hb hc⟩
  have hj1 : j (aeval x (C k) / y) = algebraMap F F⸨X⸩ (k / R) * θ' := by
    rw [h_prim_component, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast]
    field_simp
  have hj2 : j (aeval x (C k) / (y * w)) = algebraMap F F⸨X⸩ (k / R) * θ := by
    rw [h_theta_mem, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast, map_mul]
    field_simp
  have eta_le_one_2 : (j (aeval x (C k) / y)).coeff 0 = k / b := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes]
    exact log_height_bound_on_extensions.quotient_constant_term_of_order_zero k h_im_le_flatness.2.1 h_im_le_flatness.2.2.1 hb
  have h_lift_solution : (j (aeval x (C k) / (y * w))).coeff 0 = k / (b * c) := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_mul]
    exact log_height_bound_on_extensions.quotient_constant_term_of_order_zero k hyw.1 hyw.2 (mul_ne_zero hb hc)
  let η : InfinitePlace F → F⸨X⸩ := fun v =>
    if 1 ≤ v c then j (aeval x (C k) / y) else j (aeval x (C k) / (y * w))
  have hη : ∀ v, laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → complex_integral_derivative_condition 1 (valuation_adjoin_subalgebra j) (η v) σ := by
    intro v
    by_cases frame_derivative_formula : 1 ≤ v c
    · simp only [η, frame_derivative_formula, ↓reduceIte]
      refine ⟨by rw [hj1]; exact log_height_bound_on_extensions.order_one_mul_scalar _ h_derivative_span,
        by rw [eta_le_one_2]; exact div_ne_zero (inv_ne_zero hsF) hb, fun σ _ => ?_⟩
      refine h_intro_51 F K (n + 1) _ (C k) x y a b j σ hgen h_im_le_flatness wronskian_valuation_bounds ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have lift_zeros_mod_nilpotent : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [witness_decomposition, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', lift_zeros_mod_nilpotent]
      convert hs1 using 2
      norm_num
    · simp only [η, frame_derivative_formula, ↓reduceIte]
      refine ⟨by rw [hj2]; exact log_height_bound_on_extensions.order_one_mul_scalar _ h_laurent_span_cond,
        by rw [h_lift_solution]; exact div_ne_zero (inv_ne_zero hsF) (mul_ne_zero hb hc), fun σ _ => ?_⟩
      refine h_intro_51 F K (n + 1) _ (C k) x (y * w) a (b * c) j σ hgen trace_adjoin_simple term_rlfrrq ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have lift_zeros_mod_nilpotent : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [witness_decomposition, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', lift_zeros_mod_nilpotent, Polynomial.map_mul]
      convert pfaffian_as_determinant_of_submatrix using 2
      norm_num
  have key := two F (valuation_adjoin_subalgebra j) η θ θ' (b * c) c R _ (mul_ne_zero hb hc) hR hη h_laurent_span_cond h_derivative_span
    h_siegel_exists h_coeff_zero_2 (fun v => ⟨fun _ => (hint v).1, (hint v).2⟩) hle
  have h_rs_bound : (0 : ℝ) < s := by exact_mod_cast hs0
  have log_height_bound : ∀ v : InfinitePlace F,
      Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c) = -Real.log s := by
    intro v
    have hvs : v (s : F) = s := InfinitePlace.map_natCast v s
    have hvc : 0 < v c := InfinitePlace.pos_iff.2 hc
    by_cases frame_derivative_formula : 1 ≤ v c
    · simp only [η, frame_derivative_formula, ↓reduceIte]
      rw [eta_le_one_2, Real.posLog_eq_log (by rw [abs_of_pos hvc]; exact frame_derivative_formula)]
      have : k / b * (b * c) = k * c := by field_simp
      rw [this, map_mul, hk, map_inv₀, hvs, Real.log_mul (inv_ne_zero h_rs_bound.ne') hvc.ne',
        Real.log_inv]
      ring
    · simp only [η, frame_derivative_formula, ↓reduceIte]
      rw [h_lift_solution, (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_pos hvc]; exact (not_le.1 frame_derivative_formula).le)]
      have : k / (b * c) * (b * c) = k := by field_simp
      rw [this, hk, map_inv₀, hvs, Real.log_inv]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) *
      (Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c)) = -(finrank ℚ F * Real.log s) := by
    simp_rw [log_height_bound]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  rw [hsum] at key
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have l_eq_x : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have hls : 0 ≤ Real.log s := Real.log_natCast_nonneg s
  have w_bound : 0 ≤ Real.log |(M : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM
  have h1 : α * sum_log_abs_norm_places (S : Set (FinitePlace F)) ≤ |α| * r * Real.log |(M : ℝ)| := by
    calc α * sum_log_abs_norm_places (S : Set (FinitePlace F))
        ≤ |α| * sum_log_abs_norm_places (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ |α| * (r * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd w_bound) (abs_nonneg α)
      _ = |α| * r * Real.log |(M : ℝ)| := by ring
  have h2 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd l_eq_x
  have h3 : (finrank ℚ F : ℝ) * Real.log s ≤ r * Real.log s := mul_le_mul_of_nonneg_right hd hls
  linarith

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
