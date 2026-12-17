import Proofs.eight_fold_decomposition_transfer
import Proofs.structured_decomposition_exists
import Proofs.ramification_finiteness_2
import Proofs.forcing_amm_lemma

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

namespace automorphism_specialization_and_degree_bounds

open AlgebraicGeometry CategoryTheory

section
variable [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ] {K L : intermediate_field_Q_abelian_variety_classification}

theorem ring_aut_in_image_of_algebra_map (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : is_g_invariant_measurable σ L) : σ ∈ galois_stabilizer_spec.stabilizer_of_fixed_point ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) '' (K : Set algebraic_closure_Q_galois_stabilizer_arithmetic)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact h ⟨x, le hx⟩

theorem ring_aut_fixes_embedding (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : is_g_invariant_measurable σ L) : (σ : ℂ →+* ℂ).comp (lift_to_extended_index K) = lift_to_extended_index K :=
  RingHom.ext fun x => h ⟨x, le x.2⟩

theorem specialization_equiv_spec_map {A : bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme K} {σ : ℂ ≃+* ℂ} (hσ : (σ : ℂ →+* ℂ).comp (lift_to_extended_index K) = lift_to_extended_index K)
    {P P' : A.morphism_group (lift_to_extended_index K)} : equivalent_under_automorphism σ P P' ↔
      (Additive.toMul P').left = Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ (Additive.toMul P).left := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro e
    exact ⟨hσ, Over.OverMorphism.ext e.symm⟩

end

theorem discr_bound_unramified (K L : field_structure_def) [NumberField K] [NumberField L] (D : ℕ) (S : Finset (rule_entry K)) (le : K ≤ L)
    (hD : finrank ℚ L ≤ D) (h : ∀ w ∉ S, ¬ derivation_structure_standard_etale_charts w D.factorial → ∀ g, galois_ramification_condition w g → ∀ z ∈ L, g.1 z = z) :
    Real.log |(discr L : ℝ)| ≤ D * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
      (D.factorial + discriminant_bound_number_field.discriminant_error_bound D : ℕ)) := by
  have r := discriminant_bound_number_field.discr_bound_field_extension K L D S le hD h
  set Y := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  have Y₀ : 0 ≤ Y := add_nonneg (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _) (by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _)
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have F₀ : (0 : ℝ) ≤ ((D.factorial + discriminant_bound_number_field.discriminant_error_bound D : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hL] at r
  calc _ ≤ (Y / finrank ℚ K + _) * finrank ℚ L := r
    _ ≤ (Y + _) * finrank ℚ L := by gcongr; exact div_le_self Y₀ hK
    _ ≤ (Y + _) * D := by gcongr
    _ = _ := mul_comm _ _

theorem product_bound_c_times_three_Q_pow_thirteen (G D : ℕ) : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4) * tower_exponent_bound_matrix_quadratic_forms G 4 ≤ degree_bound_formula_eight_fold_decomposition_main G D := by
  simp only [degree_bound_formula_eight_fold_decomposition_main, extended_index_type_sieve_bilinear_intersection_axioms, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h₁ : 4 ^ G * 4 ^ G ≤ G + tower_exponent_bound_matrix_quadratic_forms G 4 + 16 ^ G + D := by
    rw [← mul_pow]
    norm_num
    omega
  have h₂ : tower_exponent_bound_matrix_quadratic_forms G 4 ≤ G + tower_exponent_bound_matrix_quadratic_forms G 4 + 16 ^ G + D :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  generalize G + tower_exponent_bound_matrix_quadratic_forms G 4 + 16 ^ G + D = t at h₁ h₂ ⊢
  calc 4 ^ G * 4 ^ G * tower_exponent_bound_matrix_quadratic_forms G 4 ≤ t * t := Nat.mul_le_mul h₁ h₂
    _ ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (2 * t + 14) := Nat.pow_le_pow_right (by omega) (by omega)

theorem two_m_pow_four_bound (G M d : ℕ) (G₀ : G ≠ 0) (d₀ : d ≠ 0) : 2 * M ^ 4 ≤ d * factorial_bound_gkn G 1 M := by
  unfold factorial_bound_gkn
  calc 2 * M ^ 4 = 2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1 := by ring
    _ ≤ (2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1) ^ (2 * G) := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.self_le_factorial _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero d₀)

theorem bound {d_a_param C' D F₁ F₂ : ℕ} {s iterated_shift_composition lie_algebra_map_abbrev hgt ln : ℝ} (h_one_le : 1 ≤ d_a_param) (s₀ : 0 ≤ s) (h_shift_nonneg : 0 ≤ iterated_shift_composition) (h_lie_map_nonneg : 0 ≤ lie_algebra_map_abbrev)
    (tower_degree_lower_bound : lie_algebra_map_abbrev ≤ D * (s + iterated_shift_composition + (F₁ + F₂ : ℕ))) (hh : hgt ≤ C' * (1 + lie_algebra_map_abbrev)) (hn : ln ≤ d_a_param * (1 + hgt)) :
    max ln lie_algebra_map_abbrev ≤ (d_a_param * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) : ℕ) * (1 + s + iterated_shift_composition) := by
  push_cast at tower_degree_lower_bound ⊢
  have one_le_cast_2 : (1 : ℝ) ≤ d_a_param := Nat.one_le_cast.2 h_one_le
  have C₀ : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have D₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have F₀ : (0 : ℝ) ≤ F₁ + F₂ := by positivity
  set R := (1 + (D : ℝ) * (1 + F₁ + F₂)) * (1 + s + iterated_shift_composition)
  have hQ : 1 + lie_algebra_map_abbrev ≤ R := by
    have : (D : ℝ) * (F₁ + F₂) * (s + iterated_shift_composition) ≥ 0 := by positivity
    nlinarith
  have R₁ : 1 ≤ R := le_add_of_nonneg_right h_lie_map_nonneg |>.trans hQ
  have e : (d_a_param : ℝ) * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) * (1 + s + iterated_shift_composition) = d_a_param * (C' + 1) * R := by ring
  rw [e]
  refine max_le ?_ ?_
  · calc ln ≤ d_a_param * (1 + hgt) := hn
      _ ≤ d_a_param * (1 + C' * (1 + lie_algebra_map_abbrev)) := by gcongr
      _ ≤ d_a_param * ((C' + 1) * (1 + lie_algebra_map_abbrev)) := by gcongr; nlinarith
      _ ≤ d_a_param * (C' + 1) * R := by rw [mul_assoc]; gcongr
  · calc lie_algebra_map_abbrev ≤ R := by linarith
      _ = 1 * 1 * R :=      by ring
      _ ≤ d_a_param * (C' + 1) * R := by gcongr; linarith

end automorphism_specialization_and_degree_bounds

open AlgebraicGeometry CategoryTheory automorphism_specialization_and_degree_bounds in
theorem choose_subfamily : admits_eight_fold_decomposition → bilinear_form_lattice_transfer → relation_transfer_via_period → field_extension_realization → torsion_action_triviality → existence_of_independent_map_eight_fold_decomposition_main_2 → norm_degree_bound →
    filtration_transfer_main → triviality_implies_triviality := by
  intro principal main_result_83 trivial_proposition_holds_eight_fold_decomposition_main kernel inertia h_inertia denom build_monic_poly embedding_structure_valuation_independence_properties M₀ C mono h_continuous_bound theta K _ A S good
    h_g_ne_zero_2
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) := ⟨(IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom⟩
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ := e.toAlgebra
  let B : proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨U, t, u, hu⟩ := existence_of_structured_decomposition_matrix_quadratic_forms B (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨m, ⟨carlson_prop⟩⟩ := (shafarevich_conjecture_main_theorem.2 K B e).choose_spec 16 (by decide) dvd_rfl
  obtain ⟨k, ⟨Z⟩⟩ := namespace_composition_height_approximation_main K B e m carlson_prop.lift_coefficient_tuple U t u hu
  obtain ⟨X, hX⟩ := witness_map_surjectivity K B e m carlson_prop.lift_coefficient_tuple U t u hu k Z
  have inf := inertia K B e m carlson_prop.lift_coefficient_tuple U t u hu k Z X hX
  have weight_function_algebraic_independence_transformed_family := main_implication_height_approximation_main main_result_74
  have sU := implies_main_property_height_approximation_main main_result_74
  have lift := (main_theorem_implication_height_approximation_main main_result_74 weight_function_algebraic_independence_transformed_family sU) K B e m carlson_prop.lift_coefficient_tuple U t u hu k Z X hX
  set G := 8 * dim B with hG
  set M := modified_multiplicity M₀ G with hM
  obtain ⟨W, ψ, χ, i₀, hsum⟩ := principal _ _ _ X
  have sl := main_result_83 _ _ _ X _ W ψ χ i₀ hsum
  have G₀ : G ≠ 0 := mul_ne_zero (by norm_num) h_g_ne_zero_2
  have M₀' : M ≠ 0 := mul_ne_zero (h_continuous_bound G) (by positivity)
  have log_height_division_bound : 4 * (tower_exponent_bound_matrix_quadratic_forms G 4).factorial ∣ M := dvd_mul_left _ _
  obtain ⟨L, _, z, hKL, total_coeff_degree, h_product_rule_2, hzi, h_extra_63⟩ := kernel K e G M W G₀ M₀' (dvd_mul_of_dvd_right (dvd_mul_right 4 _) _)
    (sl.1 e inf.1)
  obtain ⟨⟨f, hf⟩, not_indep_x⟩ := h_inertia G M L z hzi M₀' log_height_division_bound
  set D := finrank ℚ K * factorial_bound_gkn G 1 M with hD
  obtain ⟨n, n₀, hn, height_sum_bound_root_of_unity_height, u₀, l, Φ, heq⟩ := denom G M L z hzi M₀' log_height_division_bound f D hf total_coeff_degree
  have hθ := theta G M M₀' (dvd_mul_right _ _) L z
  rw [h_product_rule_2] at hf not_indep_x height_sum_bound_root_of_unity_height heq
  have opaque_X_property_from_group_data : ∀ w ∉ S, ¬ derivation_structure_standard_etale_charts w D.factorial → ∀ g : stabilizer_of_intermediate_field K, galois_ramification_condition w g → ∀ x ∈ L, g.1 x = x := by
    intro w hw h_denominator_bound g ⟨E, hE⟩ x hx
    obtain ⟨σ, hσ⟩ := group_action_lifting.T.over_morphism_nonempty e g.1
    have alg_closure_automorphism : σ ∈ galois_stabilizer_spec.stabilizer_of_fixed_point (e '' (K : Set algebraic_closure_Q_galois_stabilizer_arithmetic)) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hσ, g.2 y hy]
    have h_good_reduction : ramification_condition_ramification_uniformization B w := fun g' ⟨E', h_k_exists_2⟩ j P hj hP => by
      let γ : algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[ℚ] algebraic_closure_Q_galois_stabilizer_arithmetic := AlgEquiv.ofRingEquiv (f := g'.1) fun q => by
        rw [eq_ratCast (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic), map_ratCast]
      exact good w hw γ (fun y => g'.2 y y.2) ⟨E'.p, E'.prime, E'.e, E'.above, fun y hy => by
        have := h_k_exists_2 y hy
        rwa [pow_one] at this⟩ j P (by simpa [derivation_structure_standard_etale_charts] using hj) hP
    have mono_product_construction := (sl.2 ⟨σ, alg_closure_automorphism⟩).2 E.p E.prime.1 (inf.2 w E g ⟨σ, alg_closure_automorphism⟩ h_good_reduction hE hσ)
    have value_function_pullback_along_sigma : D < E.p := by
      by_contra h
      exact h_denominator_bound ((divisibility_iff_dvd E _).2 (Nat.dvd_factorial E.prime.1.pos (not_lt.1 h)))
    have hp : ¬ E.p ∣ 2 * M ^ 4 := fun h => by
      have := Nat.le_of_dvd (by positivity) h
      have := two_m_pow_four_bound G M (finrank ℚ K) G₀ finrank_pos.ne'
      omega
    have mem := (h_extra_63 ⟨σ, alg_closure_automorphism⟩).2 fun y hy => mono_product_construction _ y hp hy
    apply e.injective
    rw [← hσ]
    exact mem _ ⟨x, hx, rfl⟩
  have surj : Function.Surjective Z.cover := by
    intro P
    obtain ⟨v, rfl⟩ := hu.surj P
    obtain ⟨R, hR⟩ := Z.symm_implies.lift_equiv_from_images
    refine ⟨R.symm (Z.linear⁻¹ *ᵥ v), ?_⟩
    rw [Z.opens_range_cover, ← hR, R.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ Z.det_ne_zero.isUnit, one_mulVec]
  choose x hx using surj
  have h_real_eq : ∀ a, χ.real ((ψ i₀).real a) = a := by
    obtain ⟨d, d₁, hd⟩ := hsum.scalar
    intro a
    rw [hd, d₁, one_smul]
  have iff : ∀ σ (h : is_g_invariant_measurable σ L) b b', W.equivariant_ratio_condition ⟨σ, ring_aut_in_image_of_algebra_map hKL h⟩ b b' ↔ equivariant_ratio_condition (evaluate_period_matrix W.Ω) σ b b' :=
    fun σ h b b' => trivial_proposition_holds_eight_fold_decomposition_main G _ W ⟨σ, ring_aut_in_image_of_algebra_map hKL h⟩ b b' ((h_extra_63 ⟨σ, ring_aut_in_image_of_algebra_map hKL h⟩).1 (ring_aut_in_image_of_algebra_map le_rfl h))
  refine ⟨e.toAlgebra, L, ‹_›, V (Fin G), extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4, inferInstance, inferInstance, G, tower_exponent_bound_matrix_quadratic_forms G 4, n,
    ⟨{ p := evaluate_period_matrix W.Ω
       down := Z.cover.comp χ.real.toAddMonoidHom
       up := fun a => (ψ i₀).real (x a)
       f := f
       le := hKL
       ne := n₀
       p_ne_zero_padic_valuation_properties := fun b h => by
         obtain ⟨i, hi⟩ := (adjoined_subfield _ _ _ W 4 (by norm_num) ⟨2, rfl⟩).2.1 b
         exact hi (congrFun h i)
       down_up := fun a => by
         change Z.cover (χ.real ((ψ i₀).real (x a))) = a
         rw [h_real_eq]
         exact hx a
       decomposition_mono := fun σ h b => (weight_function_algebraic_independence_transformed_family _ _ _ W ⟨σ, ring_aut_in_image_of_algebra_map hKL h⟩ b).imp fun b' hb => (iff σ h b b').1 hb
       decomp_closed_sub := fun σ h b b' c c' hb hc => (iff σ h _ _).1 (implication_chain_10 main_result_74 weight_function_algebraic_independence_transformed_family sU _ _ _ W _ _ _ _ _
         ((iff σ h _ _).2 hb) ((iff σ h _ _).2 hc))
       nonvanishing_at_points := fun σ h b b' hb => (specialization_equiv_spec_map (ring_aut_fixes_embedding hKL h)).2
         ((lift.2.2 ⟨σ, ring_aut_in_image_of_algebra_map hKL h⟩ _ _).1 ((sl.2 ⟨σ, ring_aut_in_image_of_algebra_map hKL h⟩).1 b b' ((iff σ h b b').2 hb)))
       decomposition_prop := fun σ h a a' ha => (iff σ h _ _).1 (log_integral_estimates.inner_product_preservation (hsum.embedding i₀)
         ((lift.2.2 ⟨σ, ring_aut_in_image_of_algebra_map hKL h⟩ _ _).2 (by
           have h₁ := congrArg valuation_ring_structure.additive_spec_hom_left_component (hx a)
           have h₂ := congrArg valuation_ring_structure.additive_spec_hom_left_component (hx a')
           exact h₂.trans (((specialization_equiv_spec_map (ring_aut_fixes_embedding hKL h)).1 ha).trans (congrArg (_ ≫ ·) h₁.symm)))))
       period_matrix_algebraicity_bound_instance := height_sum_bound_root_of_unity_height
       dependent := not_indep_x
       equations := ⟨u₀, l, Φ, heq⟩
       build_monic_poly := by
         obtain ⟨b, hb₁, hb₂, hd3⟩ := build_monic_poly K B e m carlson_prop.lift_coefficient_tuple U t u hu k Z X G W χ f hX
           (fun a => ⟨_, h_real_eq a⟩) hf
         obtain ⟨χ', hχ'⟩ := (embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).2.2.1 (Z.cover (χ.real b)) hd3
         exact ⟨b, χ', hb₁, hb₂, hχ'⟩ }⟩, ?_, ?_⟩
  · exact (product_bound_c_times_three_Q_pow_thirteen G D).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · have h_lie_map_nonneg : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _
    have hh : logHeight z.y ≤ C (G + M + D) * (1 + Real.log |(discr L : ℝ)|) :=
      hθ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (by omega))) (by linarith))
    exact bound (Nat.one_le_pow _ _ (by positivity)) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
      (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) h_lie_map_nonneg (discr_bound_unramified K L D S hKL total_coeff_degree opaque_X_property_from_group_data) hh hn

end matrix_quadratic_forms_2.field_jacobian_criterion_main
