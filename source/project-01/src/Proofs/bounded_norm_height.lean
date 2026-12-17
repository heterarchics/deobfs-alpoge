module
public import Proofs.trace_dual_basis_extension
public import Proofs.birational_bundle_growth

@[expose] public section

noncomputable section
open bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds NumberField IntermediateField
  Polynomial
open scoped NNReal ENNReal
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open schmidt_subspace_valuation

def bounded_norm_condition : Prop := reduction_to_base_case fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t => ∀ (m₀ r : ℕ) (θ θ' : Fin r → dual_algebraic_closure_Q),
  m₀ ≠ 0 → dual_basis_structure_valuation_extension_main_theorems K L m₀ θ θ' → ∀ c ∈ integral_form_conductor_set K (𝓞 K) (eval_2 K φ x),
    s.v ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

theorem implies_bounded_norm_condition : verification_structure_A → valuation_algebraic_independence_characterization → auxiliary_system_monotonicity → valuation_subfield_extension_existence → derivation_valuation_bound_valuation_extension_main_theorems →
    valuation_integer_subalgebra_existence → dual_uniqueness_and_galois → derivation_sum_sign_property → valuation_fixed_point_under_galois → countable_subfield_closure_and_independence → trivial_square_zero_spec → bounded_norm_condition := by
  intro hK all_evals_vanish h_theta_transform_3 h_context h_intro_var2 hSI h_approximation_2 h_formally_smooth_7 h_matrix_eq h_intro_var_70 h_threshold_le_t _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _
    ψ s hψ hx hφ m₀ _ _ _ hm₀ hd c hc
  obtain ⟨u₀, l, Φ, q_exists⟩ := 𝒞.equations
  have hn : n ≠ 0 := 𝒞.ne
  obtain ⟨L', _, J', _, θ, θ', existence_n_tau, hroots, hdiag⟩ := hd.cons_zero_extend hn fun i => (q_exists i).1
  obtain ⟨⟨w, T, hT⟩, h_cover_6⟩ := all_evals_vanish s (Fin G × J')
  obtain ⟨h_main_17, hwc, hint, h_basis_bound⟩ := h_cover_6 w T hT
  have quadratic_form_real_part_nonnegativity : (n : dual_algebraic_closure_Q) ≠ 0 := Nat.cast_ne_zero.2 hn
  set u : Fin G → ℂ := fun i => (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, θ j • T (i, j) with hu
  have h_alg_indep_3 : AlgebraicIndependent dual_algebraic_closure_Q fun i : Fin G =>
      ∑ j, algebraMap dual_algebraic_closure_Q ℂ (θ j) * T (i, j) := by
    have h := hdiag.conjugate_pairwise_independent (fun _ : Unit => 1) h_main_17 (fun _ _ _ => rfl) fun r r' _ => rfl
    exact h.comp (fun i : Fin G => ((), i)) (fun i i' hii => by simpa using hii)
  have alg_indep_dual : AlgebraicIndependent dual_algebraic_closure_Q u := by
    have h := alg_indep_affine_transform h_alg_indep_3 (fun i => (u₀ i : dual_algebraic_closure_Q)) (pow_ne_zero 2 quadratic_form_real_part_nonnegativity)
    convert h using 1
    funext i
    simp [u, Algebra.smul_def]
  obtain ⟨b, χ, corollary_Q, hbu, hχ⟩ := (h_intro_var_70 K A L W ι G δ n 𝒞).2 u alg_indep_dual
  set y : ι → ℂ := fun i => MvPolynomial.aeval u (l i) * boltzmann_factor 𝒞.p 𝒞.f b i with hy
  have bounded_integral_power_and_root : ∀ i, (Φ i).eval₂ (MvPolynomial.aeval u).toRingHom (y i) = 0 := by
    intro i
    have h := (q_exists i).2 b corollary_Q
    rw [hbu] at h
    exact h
  have bound_applied := fun i => h_matrix_eq L L' G δ n u₀ (l i) (Φ i) J' θ s w T u (y i) (q_exists i).1 hn existence_n_tau
    (hroots i)
    (fun j => (hdiag.rational_linear_map_integrality j).2.1) hT (fun i => rfl) (bounded_integral_power_and_root i)
  have h_val_ne_zero_4 : s.v (n : dual_algebraic_closure_Q) ≠ 0 := (Valuation.ne_zero_iff _).2 quadratic_form_real_part_nonnegativity
  have hlu : ∀ i, MvPolynomial.aeval u (l i) ≠ 0 := by
    intro i h
    have h1 := (bound_applied i).1
    rw [h, map_zero] at h1
    exact h_val_ne_zero_4 (le_antisymm h1 zero_le)
  have h_ratio_in_oval : ∀ i, s.v n * w (boltzmann_factor 𝒞.p 𝒞.f b i) ≤ 1 := by
    intro i
    calc s.v n * w (boltzmann_factor 𝒞.p 𝒞.f b i)
          ≤ w (MvPolynomial.aeval u (l i)) * w (boltzmann_factor 𝒞.p 𝒞.f b i) := by
          gcongr; exact (bound_applied i).1
      _ = w (y i) := (map_mul w _ _).symm
      _ ≤ 1 := (bound_applied i).2.1
  set m : ℕ := m₀ * n ^ (Fintype.card ι * δ) with hm
  have hm0 : (m : dual_algebraic_closure_Q) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero hm₀ (pow_ne_zero _ hn))
  have val_ne_zero_x : s.v (m : dual_algebraic_closure_Q) ≠ 0 := (Valuation.ne_zero_iff _).2 hm0
  set β : ℝ≥0 := (s.v (m : dual_algebraic_closure_Q) * s.v (n : dual_algebraic_closure_Q) ^ 2)⁻¹ with hβ
  choose E hE using fun k : Fin G => derivation_on_algebraically_independent h_theta_transform_3 h_main_17
    (fun a : Fin G × J' => if a.1 = k then algebraMap dual_algebraic_closure_Q ℂ (θ' a.2 / (n : dual_algebraic_closure_Q) ^ 2) else 0)
  have trunc_error_bound_2 : ∀ k i, E k (u i) = if k = i then 1 else 0 := by
    intro k i
    have h1 : u i = algebraMap dual_algebraic_closure_Q ℂ (u₀ i : dual_algebraic_closure_Q) + ((n : dual_algebraic_closure_Q) ^ 2) • ∑ j, θ j • T (i, j) := by
      simp [u, Algebra.smul_def]
    rw [h1, map_add, Derivation.map_algebraMap, zero_add, Derivation.map_smul, map_sum]
    simp only [Derivation.map_smul, hE]
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, Algebra.smul_def, ← map_mul, ← map_sum]
      rw [← map_one (algebraMap dual_algebraic_closure_Q ℂ)]
      congr 1
      rw [← hdiag.one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    · simp [Ne.symm hki, hki]
  have h_w_bound_3 : ∀ k a, w (E k (T a)) ≤ β := by
    intro k a
    rw [hE]
    split_ifs
    · rw [hwc, map_div₀, map_pow, hβ, div_eq_mul_inv, mul_inv]
      gcongr
      have h1 : s.v ((m : dual_algebraic_closure_Q) * θ' a.2) ≤ 1 := hint _ (hdiag.rational_linear_map_integrality a.2).2.2
      rw [map_mul] at h1
      exact (NNReal.le_inv_iff_mul_le val_ne_zero_x).2 (by rwa [mul_comm])
    · simp
  set E₀ : Subfield ℂ := Subfield.closure (Set.range (lift_to_extended_index K) ∪ Set.range T) with h_disjoint_surj_2
  have h_30 : ∀ a, T a ∈ E₀ := fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
  have cone_height_bound : ∀ c, lift_to_extended_index K c ∈ E₀ := fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have h_countable_2 : Countable E₀ := by
    have := number_field_countable_algebraic_dependence_and_number_fields K
    exact subfield_closure_countable_algebraic_dependence_and_number_fields ((Set.countable_range _).union (Set.countable_range _))
  have hu_basis : ∀ i, u i ∈ adjoin dual_algebraic_closure_Q (Set.range T) := fun i =>
    add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (sum_mem fun j _ =>
        IntermediateField.smul_mem _ (subset_adjoin _ _ (Set.mem_range_self (i, j)))))
  have h_yh : ∀ i, algebraic_over_adjoined u (y i) := fun i => monic_polynomial_root_is_algebraically_dependent (q_exists i).1.monic (bounded_integral_power_and_root i)
  obtain ⟨Z, h_quadratic_eq, threshold_bound_4⟩ := submodule_integer_basis_existence L'
  obtain ⟨N, M, I, h_nonneg_14, trace_zero_2, hIN, h_e_le_m, hMI, h_intersection_bound⟩ := h_context w E₀ (Finset.univ.image y ∪ Z) h_countable_2 (by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact algebraic_dependence_implies_is_algebraic_algebraic_dependence_and_number_fields h_30 (algebraic_dependence_transitivity hu_basis (h_yh i))
    · obtain ⟨q, rfl⟩ := h_quadratic_eq z hz
      exact algebraic_dependence_implies_is_algebraic_algebraic_dependence_and_number_fields h_30 (adjoin_ratios_in_field (IntermediateField.algebraMap_mem _ q)))
  have hIM : ∀ σ ∈ I, ∀ z ∈ M, σ z = z := fun σ hσ z hz => (hMI z).1 hz σ hσ
  have h_subset_2 : ∀ σ ∈ I, ∀ a, σ (T a) = T a := fun σ hσ a => hIM σ hσ _ (h_e_le_m (h_30 a))
  have hIK : ∀ σ ∈ I, ∀ c, σ (lift_to_extended_index K c) = lift_to_extended_index K c := fun σ hσ c => hIM σ hσ _ (h_e_le_m (cone_height_bound c))
  have smul_is_unit_submodule : ∀ σ ∈ I, ∀ i,
      σ (u i) = (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, σ (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * T (i, j) := by
    intro σ hσ i
    simp [u, map_add, map_mul, map_sum, Algebra.smul_def, h_subset_2 σ hσ]
  have h_g_invariant_transfer : ∀ ρ : ℂ ≃+* ℂ, is_g_invariant_measurable ρ L' → is_g_invariant_measurable ρ L := fun ρ h c => h ⟨c, existence_n_tau c.2⟩
  have h_ring_hom_fixed_pt : ∀ ρ ∈ I, is_g_invariant_measurable ρ L' → ∀ i, ρ (u i) = u i := by
    intro ρ hρ h_rho_3 i
    rw [smul_is_unit_submodule ρ hρ i]
    simp only [u, Algebra.smul_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap dual_algebraic_closure_Q ℂ (θ j) = lift_to_extended_index L' ⟨θ j, (hdiag.rational_linear_map_integrality j).1⟩ from rfl, h_rho_3]
  have hPL := hK.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)
  have char_comp_eq_lift : χ.comp (algebraMap K A.function_field_adjoin) = lift_to_extended_index K := (hPL.2.1 _ _ hχ).1
  have char_composition : ∀ ρ ∈ I, is_g_invariant_measurable ρ L' → (ρ : ℂ →+* ℂ).comp χ = χ := by
    intro ρ hρ h_rho_3
    have hhy_2 : ∀ i, ρ (y i) = y i := fun i => (bound_applied i).2.2 N ρ
      (trace_zero_2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      (threshold_bound_4 N fun z hz => trace_zero_2 _ (Finset.mem_union_right _ hz)) h_rho_3 (h_ring_hom_fixed_pt ρ hρ h_rho_3) (hIN ρ hρ)
    have h_r_le_r_prime : ∀ i, ρ (boltzmann_factor 𝒞.p 𝒞.f b i) = boltzmann_factor 𝒞.p 𝒞.f b i := by
      intro i
      have h1 : boltzmann_factor 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
        rw [eq_div_iff (hlu i)]
        simp only [y]
        ring
      rw [h1, map_div₀, hhy_2 i, ring_equiv_fixes_aeval (h_g_invariant_transfer ρ h_rho_3) (h_ring_hom_fixed_pt ρ hρ h_rho_3) (q_exists i).1.rational_linear_map_integrality.1]
    have hsend : equivariant_ratio_condition 𝒞.p ρ b b := by
      refine ⟨ρ (𝒞.p b (𝒞.f none)) / 𝒞.p b (𝒞.f none), funext fun i => ?_⟩
      have h2 : 𝒞.p b i = boltzmann_factor 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := by
        simp [boltzmann_factor, div_mul_cancel₀ _ corollary_Q]
      rw [Pi.smul_apply, smul_eq_mul, h2, map_mul, h_r_le_r_prime i]
      field_simp
    obtain ⟨h, hh⟩ := 𝒞.nonvanishing_at_points ρ (h_g_invariant_transfer ρ h_rho_3) b b hsend
    have h3 := (hPL.2.2.2 ℂ (ρ : ℂ →+* ℂ) (lift_to_extended_index K) h).2 _ _ hχ
    rw [hh] at h3
    exact (hPL.2.1 _ _ hχ).2 _ h3
  have h_sep_poly_exists : ∀ i, algebraic_over_adjoined u (boltzmann_factor 𝒞.p 𝒞.f b i) := by
    intro i
    have hl : algebraic_over_adjoined u (MvPolynomial.aeval u (l i)) := adjoin_ratios_in_field
      (IntermediateField.algebra_adjoin_le_adjoin dual_algebraic_closure_Q _ (by
        rw [← MvPolynomial.aeval_range]; exact ⟨l i, rfl⟩))
    have h1 : boltzmann_factor 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
      rw [eq_div_iff (hlu i)]
      simp only [y]
      ring
    rw [h1]
    refine algebraic_dependence_subfield_closure (S := {y i, MvPolynomial.aeval u (l i)}) ?_ _
      (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
    rintro z (rfl | rfl)
    exacts [h_yh i, hl]
  have sep_poly_exists : ∀ z, algebraic_over_adjoined u (χ z) := by
    have hBc : Countable (Subfield.closure (Set.range (lift_to_extended_index L) ∪
        Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2)) := by
      have := number_field_countable_algebraic_dependence_and_number_fields L
      exact subfield_closure_countable_algebraic_dependence_and_number_fields ((Set.countable_range _).union (Set.countable_range _))
    have h_subset_closure := (h_intro_var_70 K A L W ι G δ n 𝒞).1 _ hBc (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      |>.1 b χ hχ (fun i j => Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩))
    intro z
    refine algebraic_dependence_subfield_closure ?_ _ (h_subset_closure z)
    rintro z (⟨c, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact adjoin_ratios_in_field (IntermediateField.algebraMap_mem _ _)
    · have h1 : 𝒞.p b i / 𝒞.p b j = boltzmann_factor 𝒞.p 𝒞.f b i / boltzmann_factor 𝒞.p 𝒞.f b j := by
        simp only [boltzmann_factor]
        rw [div_div_div_cancel_right₀ corollary_Q]
      simp only
      rw [h1]
      refine algebraic_dependence_subfield_closure (S := {boltzmann_factor 𝒞.p 𝒞.f b i, boltzmann_factor 𝒞.p 𝒞.f b j}) ?_ _
        (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
      rintro z (rfl | rfl)
      exacts [h_sep_poly_exists i, h_sep_poly_exists j]
  obtain ⟨R, _, τ, hτ1, h_height_bound_18, h_coset_root_2, h_coset_root⟩ := coset_decomposition_of_fixing_subgroup I L'
  set t : Option R → Fin G → ℂ := fun r i => ∑ j, τ r (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * T (i, j) with ht
  have alg_indep_2 : AlgebraicIndependent dual_algebraic_closure_Q (Function.uncurry t) :=
    hdiag.conjugate_pairwise_independent τ h_main_17 (fun r r' => hIK _ (mul_mem (inv_mem (h_height_bound_18 r')) (h_height_bound_18 r))) h_coset_root_2
  set tau_comp_chi : Option R → A.function_field_adjoin →+* ℂ := fun r => (τ r : ℂ →+* ℂ).comp χ with h_last_cond
  have comp_eq_lift : ∀ r, (tau_comp_chi r).comp (algebraMap K A.function_field_adjoin) = lift_to_extended_index K := by
    intro r
    rw [h_last_cond, RingHom.comp_assoc, char_comp_eq_lift]
    ext c
    exact hIK _ (h_height_bound_18 r) c
  choose P hP using fun r => (hPL.1 (tau_comp_chi r) (comp_eq_lift r)).exists
  have h_is_algebraic_15 : ∀ r z, algebraic_over_adjoined (t r) (tau_comp_chi r z) := by
    intro r z
    refine algebraic_dependence_transitivity (fun i => ?_) (ring_equiv_preserves_convergence (τ r) (sep_poly_exists z))
    rw [smul_is_unit_submodule _ (h_height_bound_18 r) i]
    exact add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (subset_adjoin _ _ (Set.mem_range_self i)))
  obtain ⟨ζ, hζ, complex_sign_to_zmod2⟩ := h_formally_smooth_7 K A g φ x R (Fin G) t P tau_comp_chi hx hφ alg_indep_2 (fun r => ⟨hP r, h_is_algebraic_15 r⟩)
  have h_fixed_point_4 : ∀ σ ∈ I, ∀ z, σ (ζ z) = ζ z := by
    intro σ hσ z
    obtain ⟨π, hπ⟩ := h_coset_root σ hσ
    have h_sigma_12 : (σ : ℂ →+* ℂ).comp (lift_to_extended_index K) = lift_to_extended_index K := RingHom.ext (hIK σ hσ)
    have h_stabilizer_comap : ∀ r, A.morphism_group_map (σ : ℂ →+* ℂ) h_sigma_12 (P r) = P (π r) := by
      intro r
      have h_monic_nonvanishing : (τ (π r))⁻¹ * (σ * τ r) ∈ I := mul_mem (inv_mem (h_height_bound_18 _)) (mul_mem hσ (h_height_bound_18 r))
      have derived_fact := char_composition _ h_monic_nonvanishing (hπ r)
      have h1 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (lift_to_extended_index K) h_sigma_12).2 _ _ (hP r)
      have h2 : (σ : ℂ →+* ℂ).comp (tau_comp_chi r) = tau_comp_chi (π r) := by
        ext y
        have h4 := congrArg (fun f => τ (π r) (f y)) derived_fact
        change σ (τ r (χ y)) = τ (π r) (χ y)
        rw [← h4]
        change σ (τ r (χ y)) = τ (π r) ((τ (π r)).symm (σ (τ r (χ y))))
        rw [RingEquiv.apply_symm_apply]
      rw [h2] at h1
      exact (hPL.1 _ (comp_eq_lift (π r))).unique h1 (hP (π r))
    have hsum : A.morphism_group_map (σ : ℂ →+* ℂ) h_sigma_12 (∑ r, P r) = ∑ r, P r := by
      rw [map_sum]
      simp_rw [h_stabilizer_comap]
      exact Equiv.sum_comp π P
    have h3 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (lift_to_extended_index K) h_sigma_12).2 _ _ hζ
    rw [hsum] at h3
    exact congrArg (fun f => f z) ((hPL.2.1 _ _ hζ).2 _ h3)
  have jacobian_nondegenerate : ∀ k (r : R) i, E k (t (some r) i) = 0 := by
    intro k r i
    have submodule_bounded_integer_generator : ¬ is_g_invariant_measurable (τ (some r)) L' := by
      intro h
      have h' := h_coset_root_2 (some r) none (by rw [hτ1, inv_one, one_mul]; exact h)
      exact Option.some_ne_none r h'
    have log_height_bound_2 : ∀ j, E k (τ (some r) (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * T (i, j)) =
        τ (some r) (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * E k (T (i, j)) := by
      intro j
      obtain ⟨q, hq⟩ := ring_equiv_preserves_algebraic_integers (τ (some r)) (θ j)
      rw [hq, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    simp only [t, map_sum, log_height_bound_2, hE]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      calc ∑ j, τ (some r) (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * algebraMap dual_algebraic_closure_Q ℂ (θ' j / (n : dual_algebraic_closure_Q) ^ 2)
          = (∑ j, τ (some r) (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * algebraMap dual_algebraic_closure_Q ℂ (θ' j)) *
              algebraMap dual_algebraic_closure_Q ℂ ((n : dual_algebraic_closure_Q) ^ 2)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [div_eq_mul_inv, map_mul, mul_assoc]
        _ = 0 := by rw [hdiag.zero _ (hIK _ (h_height_bound_18 _)) submodule_bounded_integer_generator, zero_mul]
    · simp [hik]
  have h_extra_hypothesis_9 : ∀ z, ζ z ∈ M := fun z => (hMI _).2 fun σ hσ => h_fixed_point_4 σ hσ z
  have h_zeta_in_k : ζ.comp (algebraMap K A.function_field_adjoin) = lift_to_extended_index K := (hPL.2.1 _ _ hζ).1
  obtain ⟨O, hO, h_open_prop⟩ :=
    hSI K (Fin G × J') s w T E₀ M hT rfl h_e_le_m h_intersection_bound A.function_field_adjoin g x ζ hx h_zeta_in_k h_extra_hypothesis_9
  have hreg := hc O hO (fun r => O.algebraMap_mem r)
  have h_remainder_25 := fun k => h_intro_var2 K (Fin G × J') s w T E₀ M hT rfl h_e_le_m h_intersection_bound (E k) β (h_w_bound_3 k)
  have h_cont_diff_4 : tau_comp_chi none = χ := by
    rw [h_last_cond]
    simp only [hτ1]
    rfl
  have hbound : ∀ I' : Fin g → Fin G, s.v (c : dual_algebraic_closure_Q) * w (pullback_section_to_ring φ x χ (E ∘ I')) ≤ β ^ g := by
    intro I'
    have h_forall_b_y : ∀ k (c' : K), (E ∘ I') k (ζ (algebraMap K A.function_field_adjoin c')) = 0 := by
      intro k c'
      rw [← RingHom.comp_apply, h_zeta_in_k]
      exact Derivation.map_algebraMap _ _
    have h1 :=
      ((h_approximation_2 K A.function_field_adjoin g (algebraMap K A.function_field_adjoin c * φ) x ζ (E ∘ I') w β).1 h_forall_b_y).2
      (O : Set A.function_field_adjoin) (fun z hz => ⟨h_open_prop z hz, fun k => h_remainder_25 (I' k) _ (h_extra_hypothesis_9 z) (h_open_prop z hz)⟩)
      (by simpa only [eval_2, mul_smul] using hreg)
    have h2 : pullback_section_to_ring (algebraMap K A.function_field_adjoin c * φ) x ζ (E ∘ I') =
        lift_to_extended_index K c * pullback_section_to_ring φ x ζ (E ∘ I') := by
      simp only [pullback_section_to_ring, map_mul, mul_assoc]
      rw [← RingHom.comp_apply ζ, h_zeta_in_k]
    rw [h2, map_mul, show w (lift_to_extended_index K c) = s.v (c : dual_algebraic_closure_Q) from hwc _] at h1
    rcases complex_sign_to_zmod2 (E ∘ I') (fun k r i => jacobian_nondegenerate _ r i) with h | h <;> rw [h_cont_diff_4] at h
    · rwa [h] at h1
    · rwa [h, Valuation.map_neg] at h1
  have h_w_exists_3 := h_threshold_le_t K A L W ι G δ n 𝒞 g φ x F ψ s hψ hx hφ w b χ E corollary_Q (by rw [hbu]; exact alg_indep_dual) hχ
    hwc
    (fun z hz => h_basis_bound z (algebraic_dependence_transitivity hu_basis (by rw [hbu] at hz; exact hz))) h_ratio_in_oval
    (fun i j => by rw [hbu]; exact trunc_error_bound_2 i j)
  set V : ℝ≥0 := Finset.univ.sup fun I' : Fin g → Fin G => w (pullback_section_to_ring φ x χ (E ∘ I')) with hV
  have c_in_span : s.v (c : dual_algebraic_closure_Q) * V ≤ β ^ g := by
    by_cases hc0 : s.v (c : dual_algebraic_closure_Q) = 0
    · simp [hc0]
    · rw [mul_comm, ← le_div_iff₀ (pos_iff_ne_zero.2 hc0)]
      exact Finset.sup_le fun I' _ =>
        (le_div_iff₀ (pos_iff_ne_zero.2 hc0)).2 (by rw [mul_comm]; exact hbound I')
  have key : s.v (m : dual_algebraic_closure_Q) ^ g * s.v (n : dual_algebraic_closure_Q) ^ (2 * g) * (s.v (c : dual_algebraic_closure_Q) * V) ≤ 1 := by
    calc _ ≤ s.v (m : dual_algebraic_closure_Q) ^ g * s.v (n : dual_algebraic_closure_Q) ^ (2 * g) * β ^ g := by gcongr
      _ = 1 := by
        rw [hβ, inv_pow, pow_mul, ← mul_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero val_ne_zero_x (pow_ne_zero _    h_val_ne_zero_4)))]
  have hsplit :
      s.v (((m₀ : dual_algebraic_closure_Q) * (n : dual_algebraic_closure_Q) ^ (Fintype.card ι * δ + 6)) ^ g * (c : dual_algebraic_closure_Q)) =
        (s.v (m : dual_algebraic_closure_Q) ^ g * s.v (n : dual_algebraic_closure_Q) ^ (2 * g) * s.v (c : dual_algebraic_closure_Q)) *
          s.v (n : dual_algebraic_closure_Q) ^ (4 * g) := by
    simp only [hm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    ring
  rw [hsplit, ENNReal.coe_mul, mul_assoc, ENNReal.coe_pow]
  calc _ ≤ ((s.v (m : dual_algebraic_closure_Q) ^ g * s.v (n : dual_algebraic_closure_Q) ^ (2 * g) * s.v (c : dual_algebraic_closure_Q) : ℝ≥0) : ℝ≥0∞) * V := by
        gcongr
    _ ≤ 1 := by
        rw [← ENNReal.coe_mul, ENNReal.coe_le_one_iff]
        calc _ = s.v (m : dual_algebraic_closure_Q) ^ g * s.v (n : dual_algebraic_closure_Q) ^ (2 * g) * (s.v (c : dual_algebraic_closure_Q) * V) := by ring
          _ ≤ 1 := key

open Module in
theorem abelian_variety_data.height_bound_with_discriminant_ratio (k : verification_structure_A) [Algebra dual_algebraic_closure_Q ℂ] {K L : intermediate_field_Q_abelian_variety_classification} [NumberField K] [NumberField L]
    {A : proper_integral_group_scheme K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ} (𝒞 : abelian_variety_data A L W ι G δ n)
    (h0 : A.dim ≠ 0) {m} (hm : m.analytic_extension_into_cone) {H : ℝ} (hH : height_bound_property_smooth_frame_approximation_height_bounds m H) :
    derivation_restrictions_and_valuation K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n)) := by
  have S := seq_elem
  have extend : valuation_extends_to_complex := S.valuation_extends_to_complex_2 k
  have gauss_norm : valuation_algebraic_independence_characterization := S.birational_implies_valuation k extend
  have basis : valuation_comap_generator_property := S.implies_comap_generator k gauss_norm
  have fields : countable_subfield_closure_and_independence := S.main_implication_27 k S.automorphism_count_bound_property_instance
  have hD : bounded_norm_condition := implies_bounded_norm_condition k gauss_norm S.aux_monotonicity (S.galois_stabilizer_subgroup S.automorphism_count_bound_property_instance (S.inertia S.decomposition))
    (S.birational_implication k gauss_norm) (S.h_jacobian_criterion k gauss_norm basis (S.birational_implication_2 k gauss_norm basis)) S.dual_uniqueness_and_galois_instance
    (S.derivation_sign_prop k S.aux_monotonicity S.exchange) (S.galois_fixed_point gauss_norm) fields
    (S.tangent k S.aux_monotonicity S.exchange S.dual_uniqueness_and_galois_instance fields S.ratio_field_dependence_2 (S.numerator_witt_in_away k extend) S.derivation_bound_2)
  have hx := ((k.dual_module_height_product_formula_statement K A.function_field_adjoin A.dim).1 m).1
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  obtain ⟨m₀, r, θ, θ', hm₀, hd, e⟩ := exists_dual_basis_with_log_bound 𝒞.le
  obtain ⟨F, _, _, ψ, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hcov, pred_trace⟩ := S.invariant k S.aux_monotonicity S.dual_uniqueness_and_galois_instance (S.option_elim_rational k) K A m hm h0
  have h := S.constant_log_degree_bound k K A.function_field_adjoin F (algebraMap K dual_algebraic_closure_Q) ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat A.dim m
    ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _ (pow_ne_zero _ (mul_ne_zero hm₀ (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by
      simpa [Function.comp_def] using hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.function_field_adjoin) _ F ψ s nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hx pred_trace m₀ r θ θ'
        hm₀ hd c hc) hH le_rfl
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.2 hm₀)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 𝒞.ne)), Real.log_pow, e] at h
  exact ⟨h, fun 𝒩 hN => by rwa [k.polarization_data_result K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim (kahler_diff_finrank.finrank_omega_eq_g k.dual_frame_determinant_characterization_dual_height_bound_instances hx)]⟩

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
