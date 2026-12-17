import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace height_bound_via_subalgebra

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

theorem subalgebra_image_eq_self {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) :
    bounded_height_framework.height_bound_conjectures_2.cast_succ_2 A F = A := by
  have : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y; ext n; simp
  simp only [bounded_height_framework.height_bound_conjectures_2.cast_succ_2, this, Set.image_id]
  exact Algebra.adjoin_eq _

theorem valuation_lt_one_for_ideal_element {F : Type} [Field F] (w : AbsoluteValue F ℝ) (O : ValuationSubring F⸨X⸩)
    (hO : ∀ c, algebraMap F F⸨X⸩ c ∈ O ↔ w c ≤ 1) (a : F) (ha : w a < 1) :
    O.valuation (algebraMap F F⸨X⸩ a) < 1 := by
  refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO a).2 ha.le)) fun h1 => ?_
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  have hinv : algebraMap F F⸨X⸩ a⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ (w.pos ha0)] at h2
  linarith

end height_bound_via_subalgebra

theorem conjunction_hypotheses_chain_a_holds : main_hypothesis_chain_a_mordell_heights_and_laurent_derivatives := by
  intro h_intro_var_8 subfield_gen adjoin_element_of_sequence gen red generalized_eigenspace_mul_pow nonvanishing_series_implies_property conjecture_torsion_bound_via_field_extension sum F _ _ e R G N a b p hN hR h_gen_bound hb hab hp nonvanishing_log_representation
  set G' := G.map (Int.castRingHom F) with hG'
  obtain ⟨K, _, _, x, y, h_intro_var3⟩ := subfield_gen F G'
  have cone_satisfaction : degree_preservation_with_transcendental (e + 1) G' := h_gen_bound F (by exact_mod_cast hN)
  have hgen : transcendental_growth_condition F K (e + 1) := gen F K (e + 1) G' x y cone_satisfaction h_intro_var3
  have hb2 : b ^ 2 = G'.eval a := by
    rw [hab, Polynomial.aeval_def, hG', Polynomial.eval_map, algebraMap_int_eq]
  obtain ⟨j, hj⟩ := adjoin_element_of_sequence F K G' x y cone_satisfaction.1 cone_satisfaction.2.1 (by rw [cone_satisfaction.2.2.1]; omega) h_intro_var3 a b hb hb2
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, h_main_bound_4⟩ := h_intro_var_8.conjunction_2 F K (e + 1) j (Nat.succ_pos e) hgen ht
  refine ⟨valuation_adjoin_subalgebra j, hpc,
    fun w h_eval_eq_one hws => h_main_bound_4 w hws (red F K (e + 1) G N x y w h_gen_bound h_eval_eq_one h_intro_var3), fun h hle => ?_⟩
  rw [height_bound_via_subalgebra.subalgebra_image_eq_self] at hle
  have opaque_X_property_from_group_data : ∀ f : K, j f ∈ Subfield.closure (valuation_adjoin_subalgebra j : Set F⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (h_intro_var_8.cardinality_delta_norm_bounds F K (e + 1) j hgen ht).2.2 f
    have h1 : j c ∈ valuation_adjoin_subalgebra j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ valuation_adjoin_subalgebra j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j f = j (c * f) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure {j x, j y} ≤ Subfield.closure (valuation_adjoin_subalgebra j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [opaque_X_property_from_group_data x, opaque_X_property_from_group_data y]
  obtain ⟨norm_quotient_bound, hD0⟩ := generalized_eigenspace_mul_pow F
  have rep_zero_witness : height_bound_via_subalgebra.derivation_restrict_to_int norm_quotient_bound (j x) = 1 := by
    rw [height_bound_via_subalgebra.int_derivation_agrees_with_F_derivation, hD0, hj.1, height_bound_via_subalgebra.laurent_derivative_of_linear_plus_X]
  have hY : j y ≠ 0 := by
    intro h0
    have := hj.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have h_bound_plus_kappa : j y ^ 2 = G.eval₂ (Int.castRingHom F⸨X⸩) (j x) := by
    rw [← map_pow, h_intro_var3.2.1, ← Polynomial.aeval_algHom_apply, hG', Polynomial.aeval_def,
      Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have h_degree_bound_29 : ∀ q : F[X], q.natDegree + 1 ≤ e + 1 →
      laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) (j (aeval x q / y)) ∧
        (j (aeval x q / y)).coeff 0 = q.eval a / b :=
    fun q hq => nonvanishing_series_implies_property F K (e + 1) G' q x y a b j cone_satisfaction h_intro_var3 hgen hj hq
  let η : InfinitePlace F → F⸨X⸩ := fun v => j (aeval x (p v) / y)
  let h_quotient_surj : FinitePlace F → F[X] := fun v => if v a < 1 then C (R : F) else C (R : F) * X ^ e
  let θ : FinitePlace F → F⸨X⸩ := fun v => j (aeval x (h_quotient_surj v) / y)
  have h_q_in_omega_set : ∀ v, (h_quotient_surj v).natDegree + 1 ≤ e + 1 := by
    intro v
    simp only [h_quotient_surj]
    split_ifs
    · simp
    · have := Polynomial.natDegree_C_mul_X_pow_le (R : F) e
      omega
  have h_siegel_exists : ∀ v, (θ v).coeff 0 = R * (if v a < 1 then 1 else a ^ e) / b := by
    intro v
    rw [(h_degree_bound_29 _ (h_q_in_omega_set v)).2]
    simp only [h_quotient_surj]
    split_ifs <;> simp
  have hη : ∀ v, laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → complex_integral_derivative_condition 1 (valuation_adjoin_subalgebra j) (η v) σ := by
    intro v
    obtain ⟨total_coeff_degree, kernel_nonzero, hm⟩ := hp v
    have hq : (p v).natDegree + 1 ≤ e + 1 := by omega
    obtain ⟨h1, h2⟩ := h_degree_bound_29 _ hq
    refine ⟨h1, by rw [h2]; exact div_ne_zero kernel_nonzero hb, fun σ hσ => ?_⟩
    apply conjecture_torsion_bound_via_field_extension F K (e + 1) G' (p v) x y a b j cone_satisfaction h_intro_var3 hgen hj hq σ
    rw [hG', Polynomial.map_map, RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ)]
    exact hm σ hσ
  have hθ : ∀ v : FinitePlace F, laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧
      integer_valued_on_kernel 1 (valuation_adjoin_subalgebra j) (θ v) v.1 := by
    intro v
    refine ⟨(h_degree_bound_29 _ (h_q_in_omega_set v)).1, ?_, fun O hO => ?_⟩
    · rw [h_siegel_exists]
      have hR' : (R : F) ≠ 0 := by exact_mod_cast hR
      split_ifs with frame_derivative_formula
      · simpa using div_ne_zero hR' hb
      · have ha : a ≠ 0 := by
          rintro rfl
          exact frame_derivative_formula (by simp)
        exact div_ne_zero (mul_ne_zero hR' (pow_ne_zero _ ha)) hb
    · obtain ⟨l_ne_one, linear_le_tower⟩ := nonvanishing_log_representation F⸨X⸩ (height_bound_via_subalgebra.derivation_restrict_to_int norm_quotient_bound) O (j x) (j y) hY h_bound_plus_kappa
      simp only [pow_one]
      by_cases frame_derivative_formula : v a < 1
      · obtain ⟨u, hu, complex_sign_to_zmod2⟩ := linear_le_tower (height_bound_via_subalgebra.valuation_lt_one_for_ideal_element v.1 O hO a frame_derivative_formula)
        refine ⟨u, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hu, ?_⟩
        rw [rep_zero_witness, mul_one, height_bound_via_subalgebra.int_derivation_agrees_with_F_derivation, hD0] at complex_sign_to_zmod2
        convert complex_sign_to_zmod2 using 2
        simp [θ, h_quotient_surj, frame_derivative_formula]
      · obtain ⟨u, hu, complex_sign_to_zmod2⟩ := l_ne_one
        refine ⟨u, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hu, ?_⟩
        rw [rep_zero_witness, mul_one, height_bound_via_subalgebra.int_derivation_agrees_with_F_derivation, hD0] at complex_sign_to_zmod2
        convert complex_sign_to_zmod2 using 2
        simp [θ, h_quotient_surj, frame_derivative_formula]
  obtain ⟨hfin, hsum⟩ := sum F a b e R (fun v => (θ v).coeff 0) hb hR h_siegel_exists
  have key := hle η θ hη hθ hfin
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hq : (p v).natDegree + 1 ≤ e + 1 := by have := (hp v).1; omega
    rw [(h_degree_bound_29 _ hq).2, map_div₀, Real.log_div (InfinitePlace.pos_iff.2 (hp v).2.1).ne'
      (InfinitePlace.pos_iff.2 hb).ne']
  have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v b) - e * log⁺ (v a)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e2]
  rw [e1] at key
  linarith

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
