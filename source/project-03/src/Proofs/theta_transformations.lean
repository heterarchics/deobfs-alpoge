import Proofs.factorial_product_bounds
import Proofs.bounded_system_power_series
import Proofs.bounded_function_space_membership
import Proofs.empty_module_22

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds multivariable_power_series_bounds

open private finite_card_bound evaluation_norm_map_identity norm_equality_via composed_eval_norm_identity derivative_root_of_unity_scaling from Proofs.complexity_bound_genus

variable {g M : ℕ}

private theorem fiber_bundle_construction (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) {O : Subring ℂ}
    (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O) (f : Option (Fin g) → connected_decomposition_group_action (Fin g) M) {P₀ : matrix_vector_pair g} (h₀ : symmetric_positive_definite_imaginary P₀.1) :
    ∃ (S : Type) (_ : Fintype S) (X : Schmidt_subspace_structure (Sym2 (Fin g) ⊕ Fin g) (connected_decomposition_group_action (Fin g) M) (connected_decomposition_group_action (Fin g) M) (connected_decomposition_group_action (Fin g) 2) S
      8 (4 * (g + 1))), X.conditions (complexity_bound_gN g M) ∧ X.Over O ∧ ∃ s : S, ∀ P : matrix_vector_pair g, symmetric_positive_definite_imaginary P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = theta_series_zero_linear_term M P.1 ∧ X.fibre s ξ = theta_series_with_shift_gaussian_theta_transformations_3 M P.1 P.2 ∧
          X.form s ξ = (M ^ (8 * (g + 1)) : ℕ) * det_option_matrix M f P ^ 4 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  obtain ⟨fin, card⟩ := finite_card_bound (g := g) hM isogeny_structure.twist_surjectivity
  let := Fintype.ofFinite {s : isogeny_structure g M // s.twist_surjectivity}
  obtain ⟨χ, hχ, ne⟩ := exists_character_nonvanishing_mod_M theta_quasi_periodicity_holds theta_nonvanishing_holds hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := isogeny_structure.exists_special (g := g) (M := M)
  obtain ⟨mv_poly_ring_weighted_homogeneity_frobenius_approximation, hR⟩ := main_theorem_nonzero_bound g
  have hC := main_norm_bound_natural g hM (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation)
  generalize hn : M ^ (8 * (g + 1)) = n
  let W (s : isogeny_structure g M) (P : matrix_vector_pair g) : ℂ :=
    (of fun i t : Option (Fin g) => s.prodLift_x P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (connected_decomposition_group_action (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ s : isogeny_structure g M, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1} (complexity_bound_gN g M) fun ξ =>
      prod_units_pow (sym2_finsupp_zero_or_m_sq g M) ξ ^ (4 * (g + 1)) * (n * W s (construct_lattice_from_symmetric_data M ξ) ^ 4) := fun s => by
    have k := s.determinant_height_bound_matrix_quadratic_forms hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin, hn] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold complexity_bound_gN; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : isogeny_structure g M) ξ, bounded_below_structure M (2 * explicit_nonzero_constant g) (construct_lattice_from_symmetric_data M ξ) →
      (∀ r t, ‖s.prodLift_x (construct_lattice_from_symmetric_data M ξ) r t‖ ≤ complexity_bound_gN g M) ∧
        ‖n * W s (construct_lattice_from_symmetric_data M ξ) ^ 4‖ ≤ complexity_bound_gN g M := fun s ξ hξ => by
    have k := fun r t => (evaluation_norm_map_identity hM s _ r t).trans_le (hC _ (bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * explicit_nonzero_constant g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ complexity_bound_gN g M := by
      rw [← hn]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * explicit_nonzero_constant g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : isogeny_structure g M} {P Q Z}, s.perm_preserves_agreement_sets P Q → t.perm_preserves_agreement_sets P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.prodLift_x Q (.inl a) (.inl (.inl false))) = c • (fun a => t.prodLift_x Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.prodLift_x Q (.inr b) (.inl (.inl true))) = d • (fun b => t.prodLift_x Z (.inr b) (.inl (.inl true))) ∧
      n * W s Q ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) * (n * W t Z ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.branch_scalar (.inl a) false).symm.trans (h₃.branch_scalar (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.branch_scalar (.inr b) true).symm.trans (h₃.branch_scalar (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← h₃.lead_from_matrix f, h₁.lead_from_matrix f,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : Schmidt_subspace_structure (Sym2 (Fin g) ⊕ Fin g) (connected_decomposition_group_action (Fin g) M) (connected_decomposition_group_action (Fin g) M) (connected_decomposition_group_action (Fin g) 2)
      {s : isogeny_structure g M // s.twist_surjectivity} 8 (4 * (g + 1)) :=
    { domain := {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data M ξ).1}
      reduced := {ξ | reduced_nonnegative_structure M (construct_lattice_from_symmetric_data M ξ)}
      base := fun s ξ a => s.1.prodLift_x (construct_lattice_from_symmetric_data M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.prodLift_x (construct_lattice_from_symmetric_data M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * W s.1 (construct_lattice_from_symmetric_data M ξ) ^ 4
      denominator := sym2_finsupp_zero_or_m_sq g M
      construct_lattice_data := χ
      isOpen := positivity_set_is_open_matrix_quadratic_forms_2
      isPreconnected := positivity_set_is_preconnected_matrix_quadratic_forms_2
      h_reduced_subset := fun ξ hξ => (reduced_nonnegative_structure.reduced hξ).symm_implies
      floor_scaled_value_in_interval := fun ξ hξ t ht => positivity_preserved_under_upward_shift_matrix_quadratic_forms_2 hξ ht
      bounded_expansion_exists := fun s a => ⟨_, by simpa using s.1.height_bound_2g_base_case hM (.inl a) false⟩
      h_bounded_order_expansion := fun s b => ⟨_, by simpa using s.1.height_bound_2g_base_case hM (.inr b) true⟩
      scaled_bounded := fun s => ⟨_, ex s.1⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨index_map_x, rfl⟩ := map_surjective_onto_symmetric hM k₁.1
        exact ⟨index_map_x, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := decomposition_via_lattice hM h₂ h₁
        obtain ⟨index_map_x, rfl⟩ := map_surjective_onto_symmetric hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, index_map_x, k₂, both h₃ k₃⟩
      upper := ⟨M ^ 2 * (4 * g + 8) * explicit_nonzero_constant g, complexity_bound_gN g M,
        {ξ | bounded_below_structure M (2 * explicit_nonzero_constant g) (construct_lattice_from_symmetric_data M ξ)}, fun ξ hξ => (hR M hM _ hξ).double_braid_map mv_poly_ring_weighted_homogeneity_frobenius_approximation,
        fun ξ hξ => bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation) hξ, fun ξ hξ B hB t ht => (hR M hM _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (reduced_nonnegative_structure.reduced hξ).exists_bounded_evaluation hL
        obtain ⟨b, hb⟩ := reduced_nonnegative_structure.exists_bounded_evaluation hξ hL
        obtain ⟨a, rfl⟩ := s.1.left_surjective a
        obtain ⟨b, rfl⟩ := s.1.right_surjective b
        exact ⟨⟨a, ha.trans_eq (composed_eval_norm_identity hM _ (reduced_nonnegative_structure.reduced hξ).symm_implies a).symm⟩, b,
          hb.trans_eq (evaluation_norm_map_identity hM s.1 (construct_lattice_from_symmetric_data M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := height_sublevel_set_is_compact (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_2 hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.symmetric_approximation_existence χ hχ (scaled_lattice_vector_matrix_quadratic_forms_2 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((composed_eval_norm_identity hM _ (reduced_nonnegative_structure.reduced hξ).symm_implies _).trans_le
          ((reduced_nonnegative_structure.reduced hξ).norm_bound_exponential_decay hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * trace_imaginary (construct_lattice_from_symmetric_data M ξ).1)]
      nonzero_nonone_preserved := by
        obtain ⟨ξ, rfl⟩ := map_surjective_onto_symmetric hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (norm_equality_via hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      reduced_bound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [map_additivity_matrix_quadratic_forms] at hc hd
        refine map_injective_matrix_quadratic_forms_2 hM ((reduced_nonnegative_structure.reduced hξ).derivative_uniqueness_implies_zero hL
          (map_output_is_symmetric v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.left_surjective b
          exact derivative_root_of_unity_scaling h4 (s.1.root_of_unity_inner_product (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.right_surjective b
          exact derivative_root_of_unity_scaling h4 (s.1.root_of_unity_inner_product (.inr a)) (hd a) }
  have two : (g + 2) ^ 2 + 2 * g ≤ complexity_bound_gN g M := le_trans (by nlinarith [Nat.zero_le (M ^ 2 + M)])
    (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold complexity_bound_gN; omega)
  have sized : X.conditions (complexity_bound_gN g M) :=
    { card := ⟨by omega, by unfold complexity_bound_gN; omega, by unfold complexity_bound_gN; omega, by
        rw [← Nat.card_eq_fintype_card, complexity_bound_gN]; omega⟩
      degree := le_trans (b := g * M ^ 2) (by simp [X, sym2_finsupp_zero_or_m_sq, Finsupp.degree_eq_sum])
        (by unfold complexity_bound_gN; omega)
      base := fun s a => by simpa using (s.1.height_bound_2g_base_case hM (.inl a) false).mono (B := complexity_bound_gN g M) (by omega)
      fibre := fun s b => by simpa using (s.1.height_bound_2g_base_case hM (.inr b) true).mono (B := complexity_bound_gN g M) (by omega)
      form := fun s => ex s.1
      upper := fun ξ hξ B hB t ht => by
        have k := (hR M hM _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation (le_trans (by unfold complexity_bound_gN; omega) hB) ht
        exact ⟨bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  have inside : X.Over O :=
    { base := fun s a => by simpa using s.1.lattice_element_is_in_module hO (.inl a) false
      fibre := fun s b => by simpa using s.1.lattice_element_is_in_module hO (.inr b) true
      form := fun s => by
        have k := s.1.det_in_intermediate_field hO (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
        simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          hn] at k
        exact k }
  refine ⟨_, _, X, sized, inside, ⟨o, o₁⟩, fun P hP => ?_⟩
  obtain ⟨ξ, rfl⟩ := map_surjective_onto_symmetric hM hP.1
  refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

private theorem differentiability_of_pairing {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (b : connected_decomposition_group_action (Fin g) M) :
    Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.gaussians_is_gaussian.alg_ev_map h (scaled_base_point b)
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have e : (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z b) = fun z => bilinear_form_evaluation_matrix_quadratic_forms b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    have e := congrFun (theta_inr_evaluation (P := (Ω, affine_transform Ω a)) h b) (.inl (.inl true))
    simp only [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_series_term_matrix_quadratic_forms,
      basis_expansion_function, one_mul] at e
    have e' := (symmetric_form_expansion h.1 (scaled_base_point b) a).symm.trans (f₂ a)
    rw [ofReal_one, one_mul] at e'
    rw [hP, e, mul_left_cancel₀ (complex_exp_ne_zero_complex_exponential_fundamentals _) e']
  rw [e]
  exact f₁.const_mul _

private theorem residue_formula {τ : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imag τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → derivation_rank_kernel_structure g M) :
    det_option_matrix M f (τ, z) = extended_jacobian_determinant M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, extended_jacobian_determinant, ← e, det_option_matrix]
  congr 1
  ext s t
  cases t with
  | none => simp [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms]
  | some j =>
    have d := ((differentiability_of_pairing h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem opaque_composition_denominator_property :
    level_denominator_property four_times_factorial_power_bound factorial_of_bound := by
  intro g
  refine ⟨by unfold four_times_factorial_power_bound def_factorial_power_bound; positivity, fun M hM hd => ⟨Nat.factorial_pos _, fun f => ?_⟩⟩
  have le : 4 * def_factorial_power_bound g ≤ M := Nat.le_of_dvd hM hd
  have h4 : 4 * M ^ 2 ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp _ h4
  generalize exp (2 * Real.pi * I / (4 * M ^ 2 : ℕ)) = ζ at hζ
  have key : exists_bounded_degree_vanishing_polynomial (exponential_product_bound_matrix_quadratic_forms g M) (complexity_bound_B (composite_bound_g_M g M) * (4 * M ^ 2) * 4 ^ g * 4)
      {d : matrix_vector_pair g × ℂˣ × ℂˣ | symmetric_positive_definite_imag d.1.1}
      (fun d => Sum.elim (fun c => (d.2.1 : ℂ) * theta_series_zero_linear_term M d.1.1 c)
        fun c => (d.2.2 : ℂ) * theta_series_with_shift_gaussian_theta_transformations_3 M d.1.1 d.1.2 c)
      fun d => d.2.1 ^ 2 * d.2.2 ^ (g + 1) * det_option_matrix M f d.1 := by
    rcases Set.eq_empty_or_nonempty {P : matrix_vector_pair g | symmetric_positive_definite_imag P.1} with e | ⟨P₀, h₀⟩
    · refine ⟨1, 1, one_ne_zero, Nat.succ_le_of_lt ?_, by simp, by simp,
        fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
      unfold exponential_product_bound_matrix_quadratic_forms auxiliary_degree_bound_multivariable_power_series_bounds
      positivity
    have := NeZero.mk h4
    obtain ⟨S, _, X, hA, hO, s, hX⟩ := fiber_bundle_construction (by omega) ((dvd_mul_right _ _).trans hd)
      (O := (Algebra.adjoin ℤ {ζ}).toSubring) (fun z hz => by
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
        exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) i) f h₀
    refine exists_bounded_degree_vanishing_polynomial.integral_elem_power_scaling (pow_ne_zero _ hM.ne') four_ne_zero ((X.polynomial_of_mvar_eval hA h4 hζ.pow_eq_one hO (by omega)
      (by omega) (e := 4 ^ g) (by positivity) ?_ s).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
      omega
    · obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX P hP
      refine ⟨(ξ, c, d), hξ, ?_, fun r => by simp only [e₁, e₂, MvPolynomial.aeval_X]⟩
      simp only [e₃]
      ring
  obtain ⟨q, h₁, h₂, h₃⟩ := key.integral_element_exists_monic_poly
  refine ⟨q, h₁, h₂, fun τ z s t hτ => ?_⟩
  rw [← residue_formula hτ]
  exact h₃ ((τ, z), s, t) hτ

end matrix_quadratic_forms
