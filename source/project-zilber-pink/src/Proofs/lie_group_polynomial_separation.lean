import Proofs.arithmetic_function_properties
import Proofs.lie_group_approximation
import Proofs.valuation_matrix_height

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_two_properties uniform_separation_constant_exists)
open frobenius_lift_framework (graded_structure)
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing MvPolynomial
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.bounded_degree_polynomial_separation {n l : ℕ} (H : graded_structure n l) (σ : Std H) {R₀ : ℕ} (hR : fast_growing_bounds_algebraic.growth_param_conditions R₀) (sz : Sc R₀ H.L) : ∃ c ≤ structure_equiv_lift R₀ 5, 0 < c ∧ ∀ _ : lie_algebra_basis_structure l,
    ∃ 𝒬 : Finset (MvPolynomial (Fin n) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure R₀ 3) ∧ ∀ (k : Type) [Field k], base_change_data c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : vec_2 _ k,
    cartan_involution_structure H y → cartan_involution_structure H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y := by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  classical
  obtain ⟨c1, _, c0, h1⟩ := uniform_separation_constant_exists σ hR sz
  obtain ⟨c2, _, -, h2⟩ := exists_bound_for_two_properties σ sz hT.1
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : vec_2 n k, ∃ t, structure_lt_m H y t := fun k _ _ u y =>
    let ⟨γ, δ, t_is_divisible_by_p⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.group_action_reach_target δ (t_is_divisible_by_p ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have h_gamma_nonneg := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom h_gamma_nonneg.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((poly_product_map_compat _ _ _).trans (ht.is_lift_unique h_gamma_nonneg this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := poly_product_map_compat (integralClosure A K).val.toRingHom (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact dot_product_single_basis j t ▸ e ▸ ht.int _ h_gamma_nonneg.tohypothesis_structure_nonzero_weights b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : vec_2 n k) s, structure_lt_m H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, bound_iterated, k_leq_R_bound⟩ := toZModPow_injective (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := alg_closure_extends_to_alg_closed (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (bound_iterated _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using k_leq_R_bound (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := structure_lt_m.val δ (y := β' ∘ X) (by
      have := ht.map e h_gamma_nonneg.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have sum_bounded_by_next_growth := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at sum_bounded_by_next_growth
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (σ.finite_set_of_standard_forms (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, poly_product_map_compat, poly_product_map_compat, t1]), poly_product_map_compat, poly_product_map_compat]
    exact (hs.map lam (h2 k u).1.two).is_lift_unique (γ.map (residue O)) sum_bounded_by_next_growth
  refine ⟨c1 + c2, by omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, fast_growing_bounds_algebraic.algebraic_group_decomposition.coeff_degree_and_magnitude_bounds σ sz hR (ex ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit)
    (key ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit), fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (map_matrix_preserves_group φ γ.two ((K_equals_G_when_two_is_unit γ.two).le hg)), by
      rwa [← mulVec_mulVec, map_matrix_mul_vec_commute]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.admissible_decomposition (y := y) a
  obtain ⟨s', hs'⟩ := σ.admissible_decomposition (y := y') a'
  obtain ⟨ω, one_le_I_one, one_le_two_pow_nat⟩ := exists_element_matching_valuation_algebraic_group_decomposition (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.linear_map_lift_to_group_element (Λ := ⊤) (by simpa using one_le_I_one)
  obtain ⟨g', -, eta2_over_eta3_cubed, -⟩ := γ.G_has_inverses g1
  refine ⟨g, γ.element_of_group_in_normalizer ⟨g1, w, g2, by simpa using one_le_I_one⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [ad_subtractive_simultaneous_diagonalization_lie, (γ.group_G_le_weight_submonoid g1).1.ad_linear_expansion eta2_over_eta3_cubed, hs, hs', show g * digit_weighted_with_piecewise_gamma H s = digit_weighted_with_piecewise_gamma H s' * g from Matrix.ext fun p q => ?_, mul_assoc, eta2_over_eta3_cubed, mul_one, sub_self]
  rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (one_le_two_pow_nat _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]
end almost_complex_lattice_automorphic.algebraic_group_decomposition
namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix
open matrix_degree_bounded (le_pow_base_bound)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.lie_action_trivial_implies_in_group {N l : ℕ} (H : frobenius_lift_framework.graded_structure N l) (hs : algebraic_group_decomposition.Std H) {R₀ : ℕ} (hR : fast_growing_bounds_algebraic.growth_param_conditions R₀) (sz : fast_growing_bounds_algebraic.algebraic_group_decomposition.Sc R₀ H.L) : ∃ c ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.structure_equiv_lift R₀ 3, ∀ (k : Type) [Field k] [IsAlgClosed k],
    algebraic_group_decomposition.base_change_data c (⊤ : Subring k) → ∀ ψ : sq_matrix N k, Lie.is_good_transform H.L ψ → (∀ y, algebraic_group_decomposition.cartan_involution_structure H y → ψ *ᵥ y = y) → ψ ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k) := by
  obtain ⟨c, b, -, c1⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.exists_bound_for_two_properties hs sz (fast_growing_bounds_algebraic.algebraic_group_decomposition.R_at_least_99 hR)
  refine ⟨c, b, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.at_4
  refine algebraic_group_decomposition.torus_in_group_G (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.weight_decomposition_group_membership {N l : ℕ} (H : frobenius_lift_framework.graded_structure N l) (hs : algebraic_group_decomposition.Std H) {R₀ : ℕ} (hR : fast_growing_bounds_algebraic.growth_param_conditions R₀) (sz : fast_growing_bounds_algebraic.algebraic_group_decomposition.Sc R₀ H.L) :
    ∃ c ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.structure_equiv_lift R₀ 3, ∀ (k : Type) [Field k], algebraic_group_decomposition.base_change_data c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : sq_matrix N k),
      g ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k) → weight_compatible_matrix H μ g → g ∈ algebraic_group_decomposition.G H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, _ : c1 ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.structure_equiv_lift R₀ 3, -, hc1⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.structure_equiv_lift R₀ 3, -, norm_inv_two_complex_le_one⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.tower_one_lower_bound N l H hs R₀ hR sz
  refine ⟨max c1 c2, by omega, fun k _ h_theta_param μ g hg hgr => ?_⟩
  have commutation_relation_equality_condition := isIntRing_antitone_in_bound (le_max_left _ _) h_theta_param
  have term_iyyhuq := isIntRing_antitone_in_bound (le_max_right _ _) h_theta_param
  obtain ⟨-, wronskian_valuation_bounds, hx1⟩ := hc1 ⊤ k ⊤ commutation_relation_equality_condition
  obtain ⟨-, h_last_component_5, -⟩ := hc1 (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) k ⊤ commutation_relation_equality_condition
  obtain ⟨height_galois_inv, -, g', -, hgg'⟩ := wronskian_valuation_bounds g hg
  have differentiability_of_matrix_determinant : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, h_estimate⟩ := (norm_inv_two_complex_le_one ⊤ k term_iyyhuq μ g height_galois_inv).2 inferInstance hg (lead_is_unit_of_unit_det μ g hgr differentiability_of_matrix_determinant)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, algebraic_group_decomposition.x H i a * algebraic_group_decomposition.x H i b = algebraic_group_decomposition.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, boolean_component_weight, valuation_increase⟩ := filtered_element_has_inverse hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp valuation_increase
  obtain ⟨-, -, m', hm', hmm'⟩ := h_last_component_5 m hm
  have m_mul_one : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have h_weight_compat_2 : weight_compatible_matrix H μ m' := (filtered_group_membership_decomposition ⊤ m' hm').2
  have surj_witness_2 : strictly_lower_weight H (-μ) (u - 1) := unit_minus_one_strictly_lower ⊤ ⊤ (-μ) u hu
  have h_matrix_identity_2 : strictly_lower_weight H μ (v - 1) := unit_minus_one_strictly_lower ⊤ ⊤ μ v boolean_component_weight
  have u_expression : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [h_estimate]; simp only [mul_assoc]
  have poly_nonvanishing : strictly_lower_weight H μ (g * (v - 1) * m') := strictly_lower_right_mul_by_upper (strictly_lower_left_mul_by_upper hgr h_matrix_identity_2) h_weight_compat_2
  have e : u = g * m' + g * (v - 1) * m' := by rw [u_expression]; noncomm_ring
  have hg' : weight_compatible_matrix H μ (g * m') := weight_compatible_mul hgr h_weight_compat_2
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := surj_witness_2 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := poly_nonvanishing i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, m_mul_one, mul_one]
  rw [this]; exact hm
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.symplectic_equivalence_of_matrices {N l : ℕ} (H : frobenius_lift_framework.graded_structure N l) (hs : algebraic_group_decomposition.Std H) {R₀ : ℕ} (hR : fast_growing_bounds_algebraic.growth_param_conditions R₀) (sz : fast_growing_bounds_algebraic.algebraic_group_decomposition.Sc R₀ H.L) :
    ∃ c ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.structure_equiv_lift R₀ 7, ∃ 𝒬 : Finset (MvPolynomial (Fin N) ℤ), (∀ Q ∈ 𝒬, Q.totalDegree ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure R₀ 3 ∧ ∀ m, |Q.coeff m| ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.product_dimension_structure R₀ 3) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k], algebraic_group_decomposition.base_change_data c (⊤ : Subring k) → ∀ g : sq_matrix N k,
        (g ∈ algebraic_group_decomposition.G H ⊤ ⊤ ↔ Lie.is_good_transform H.L g ∧ ∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, _ : c1 ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.structure_equiv_lift R₀ 3, -, hc1⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.rel N l H hs R₀ hR sz
  obtain ⟨c2, _ : c2 ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.structure_equiv_lift R₀ 7, -, norm_inv_two_complex_le_one⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.gamma_in_level3_implies_L_property N l H hs R₀ hR sz
  obtain ⟨abs_le_one_cases, _, -, hc3⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.bounded_degree_polynomial_separation H hs hR sz
  obtain ⟨main_result_step_three, _ : main_result_step_three ≤ fast_growing_bounds_algebraic.algebraic_group_decomposition.structure_equiv_lift R₀ 4, -, h_c_sq_bound⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.double_unipotent_decomposition N l H hs R₀ hR sz
  obtain ⟨linear_bound_coefficient, _, h_applied_10⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.lie_action_trivial_implies_in_group H hs hR sz
  obtain ⟨𝒟, h_norm_bound_6, h_lambda_decay⟩ := norm_inv_two_complex_le_one ⊤
  obtain ⟨𝒬, h_witness_79, valuation_matrix⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max abs_le_one_cases main_result_step_three)) linear_bound_coefficient, by have := fast_growing_bounds_algebraic.algebraic_group_decomposition.constant_coeff_preserves_vanishing_pair hR sz; omega, 𝒬, h_witness_79, fun k _ _ h_theta_param g => ?_⟩
  have commutation_relation_equality_condition : algebraic_group_decomposition.base_change_data c1 (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  have term_iyyhuq : algebraic_group_decomposition.base_change_data c2 (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  have encoding_structure_2 : algebraic_group_decomposition.base_change_data abs_le_one_cases (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  have encoding_structure : algebraic_group_decomposition.base_change_data main_result_step_three (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  have ad_polynomial_vanishes : algebraic_group_decomposition.base_change_data linear_bound_coefficient (⊤ : Subring k) := isIntRing_antitone_in_bound (by omega) h_theta_param
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ commutation_relation_equality_condition
  obtain ⟨h_rat_in_o, h_sign_map⟩ := valuation_matrix k encoding_structure_2
  have term_osxqzu : ∀ h ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => h_rat_in_o Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (matrix_polynomial_invariance_iff g Q).mpr (term_osxqzu g hg Q hQ)⟩
  rintro ⟨height_galois_inv, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (matrix_polynomial_invariance_iff g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, ceil_t_pow, degree_le_x, e⟩, -⟩ := (h_lambda_decay k term_iyyhuq g).mp height_galois_inv
  rw [hKG] at degree_le_x
  obtain ⟨-, -, nonneg_kk, hkk', ceil_t_pow_result⟩ := hG ceil_t_pow degree_le_x
  have h_le_k : nonneg_kk * ceil_t_pow = 1 := mul_eq_one_comm.mp ceil_t_pow_result
  set φ := g * nonneg_kk with hφ
  have hφg : φ * ceil_t_pow = g := by rw [hφ, mul_assoc, h_le_k, mul_one]
  have h_lie_descent : Lie.is_good_transform H.L φ := Lie_condition_mul height_galois_inv (hG nonneg_kk hkk').1
  have phi_property_2 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q h_witness_exists_2 y
    rw [hφ, ← mulVec_mulVec, hQ' Q h_witness_exists_2, term_osxqzu nonneg_kk hkk' Q h_witness_exists_2]
  obtain ⟨b, -, hb⟩ := term_iyyhuq
  have h_phi_ne_zero_2 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, ceil_t_pow_result, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have h_wt_dot_eq : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [h_phi_ne_zero_2] at hij
    refine h_norm_bound_6 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, h_n_exists, h_up_result⟩ := (h_c_sq_bound ⊤ k encoding_structure).2.2
  have existence_special_eigenvector : ∀ y, algebraic_group_decomposition.cartan_involution_structure H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, h_eval_eq_one, hw⟩ := h_sign_map y (φ *ᵥ y) hy (matrix_preserves_weight_condition hs φ h_wt_dot_eq y hy) fun P hP => (phi_property_2 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := h_up_result w h_eval_eq_one
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, torus_element_acting_trivially ⊤ t ht y hy]⟩
  set P : sq_matrix N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, algebraic_group_decomposition.cartan_involution_structure H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have h_deriv_approx : ∀ y, algebraic_group_decomposition.cartan_involution_structure H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, h_w_exists_3⟩ : ∃ w ∈ 𝒩, ∀ y, algebraic_group_decomposition.cartan_involution_structure H y → φ *ᵥ y = w *ᵥ y := by
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, y_ne_zero⟩ := kernel_nonzero w.1 w.2
      apply y_ne_zero
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, h_deriv_approx y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := existence_special_eigenvector (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have h_mem_decomp : w₀ ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k) := (h_n_exists hw₀).1
  obtain ⟨h_first_component_3, -, w₀', h_fifth_component, h_galois_result_2⟩ := hG w₀ h_mem_decomp
  have h_mul_eq_one_3 : w₀' * w₀ = 1 := mul_eq_one_comm.mp h_galois_result_2
  have hψ : w₀' * φ ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring k) := by
    refine h_applied_10 k ad_polynomial_vanishes (w₀' * φ) (Lie_condition_mul (hG w₀' h_fifth_component).1 h_lie_descent) fun y hy => ?_
    rw [← mulVec_mulVec, h_w_exists_3 y hy, mulVec_mulVec, h_mul_eq_one_3, one_mulVec]
  have : g = w₀ * (w₀' * φ) * ceil_t_pow := by rw [← mul_assoc, h_galois_result_2, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem h_mem_decomp hψ) degree_le_x
end almost_complex_lattice_automorphic.evaluation_subspace
