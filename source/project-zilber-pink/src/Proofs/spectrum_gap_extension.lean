import Proofs.factorial_invertibility_bound
import Proofs.orbit_separation_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
open almost_complex_lattice_automorphic.algebraic_group_decomposition.graded_hopf_weight_torus
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.at_4 : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) ring_closure_property rfl := by
  intro n l H σ R₀ hR sz
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c₀, _, hc₀⟩ := exists_bound_for_factorial_bound_arithmetic_structure_2 σ sz hT.1
  choose op base_result_concludes_main_package h_k_le_d using σ.weight_inverse_exists
  have h_k_z_eq : ∀ i, almost_complex_lattice_automorphic.transpose_relation H.L ℤ i (op i) ≠ 0 := fun i h => h_k_le_d i (by
    have : almost_complex_lattice_automorphic.transpose_relation H.L ℝ i (op i) = ((almost_complex_lattice_automorphic.transpose_relation H.L ℤ i (op i) : ℤ) : ℝ) := by simp [almost_complex_lattice_automorphic.transpose_relation]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, _, hc1⟩ : ∃ c1 ≤ structure_equiv_lift R₀ 3, ∀ i : Fin n, (almost_complex_lattice_automorphic.transpose_relation H.L ℤ i (op i)).natAbs ≤ c1 :=
    ⟨_, le_rfl, fun i => (sz.transpose_relation _ _).iterated_power_tower_bounded_height_finiteness hT.1 ((by omega : 4 ≤ R₀).trans (Nat.le_self_pow (by omega) R₀))⟩
  refine ⟨c₀ + c1 + 2, by beta_reduce; omega, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : graded_hopf_algebra_structure H O := let δ := hc₀ _ (by omega) O hu; ⟨δ.1, δ.2, δ.3, δ.4, δ.5⟩
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (almost_complex_lattice_automorphic.transpose_relation H.L O i (op i)) := fun i _ => by
    have : almost_complex_lattice_automorphic.transpose_relation H.L O i (op i) = ((almost_complex_lattice_automorphic.transpose_relation H.L ℤ i (op i) : ℤ) : O) := by simp [almost_complex_lattice_automorphic.transpose_relation]
    rw [this]
    exact is_unit_mod_p_adic hu (h_k_z_eq i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => cartan_decomposition_modulo_ideal γ base_result_concludes_main_package hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact adic_fixed_point_existence I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy
end almost_complex_lattice_automorphic.algebraic_group_decomposition
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing PowerSeries
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.uniform_separation_constant_exists {n l : ℕ} {H : graded_structure n l} (σ : Std H) {R₀ : ℕ} (hR : fast_growing_bounds_algebraic.growth_param_conditions R₀) (sz : Sc R₀ H.L) : ∃ c ≤ structure_equiv_lift R₀ 3 + structure_equiv_lift R₀ 4, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    unit_separated_ring H k ∧ graded_hopf_algebra_structure H k ∧ ∀ Λ, conjugacy_and_deformation_property H k Λ :=
  let ⟨c, p, a, b⟩ := exists_bound_for_two_properties σ sz (fast_growing_bounds_algebraic.algebraic_group_decomposition.R_at_least_99 hR); let ⟨d, q, _, e⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.at_4 n l H σ R₀ hR sz
  ⟨c + d, add_le_add p q, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (differential_order.factorial_unit_implies (differential_order.factorial_le_tower_exp (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
open fast_growing_bounds_algebraic.algebraic_group_decomposition (uniform_separation_constant_exists)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.at_5 : state_type_bounded_approximation_arrays (structure_equiv_lift · 5) separable_element rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, c0, hc⟩ := uniform_separation_constant_exists σ hR sz
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, t_is_divisible_by_p⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.decomposition_with_commuting_factors δ (t_is_divisible_by_p Λ), fun y h => K_equals_G_when_two_is_unit γ.two ▸ γ.semisimple_ad_reach_zero δ (t_is_divisible_by_p Λ) h,
    fun t a t' b h c e => (γ.conjugating_element_in_subgroup δ a b c e).imp fun s f => ⟨γ.element_of_group_in_normalizer f.1, f.2⟩⟩
end almost_complex_lattice_automorphic.algebraic_group_decomposition
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open fast_growing_bounds_algebraic.algebraic_group_decomposition (uniform_separation_constant_exists)
open IsLocalRing MvPolynomial
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.action_preserves_membership : state_type_bounded_approximation_arrays (structure_equiv_lift · 5) product_in_number_field rfl := fun n l H σ R₀ hR sz => by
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
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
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
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open fast_growing_bounds_algebraic.algebraic_group_decomposition (uniform_separation_constant_exists)
open IsLocalRing
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.to_witness : state_type_bounded_approximation_arrays (structure_equiv_lift · 5) primitive_root_conjugation rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c1, _, c0, h1⟩ := uniform_separation_constant_exists σ hR sz
  obtain ⟨c2, _, -, h2⟩ := exists_bound_for_two_properties σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ τ e ζ ok exists_derivative_operator pr integer_matrix_one t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', t_is_divisible_by_p⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have sum_bounded_by_next_growth : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ exists_derivative_operator.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← normalized_eval_congruence] at hn
  obtain ⟨h, a1, _, a2, u, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := γ'.decomposition_with_commuting_factors δ' (t_is_divisible_by_p Λ) (map_matrix_preserves_group _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 a2
  obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := γ'.triangular_decomposition_triviality (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, trace_JAJA (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [trace_JAJA, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow ackermann_bound_by_A, ← (γ'.G_is_in_domain a1).1.mul_left_inj, ← (SemiconjBy.pow_right a_le_t_minus_invR_times_J_with_Q e).eq, ← q, ← iterated_twist_commutes_with_map sum_bounded_by_next_growth, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (mem_all_levels_implies_zero (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.up_positive_definite_criterion.1 a3).2 fun j ih => by
    have := mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition (differential_order.cone_closed_under_addition_root_group_frobenius Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.up_positive_definite_criterion.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, k_leq_R_bound, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [differential_order.diagonal_torus_element_root_group_frobenius, diagonal_pow, f, differential_order.prod_pow_units_single] using congrFun₂ bound_iterated b b)
  replace a1 := G_over_A_lifts_to_top _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have total_scale : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← sum_bounded_by_next_growth, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, integer_matrix_one]; simp)))))
  obtain ⟨d, d1, d2, d3, D4_vec_mul_injective⟩ : ∃ d, d = H.nat_poly_bound_growth_bound_predicates (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, torus_in_group_G (differential_order.mem_T _ _), by rw [phi_map_matrix_commutes, total_scale], by rw [power_le_exp_ge_two, integer_matrix_one, one_in_span]⟩
  obtain ⟨d', complex_sum_bounded_by, derivation_six_is_zero, -⟩ := γ.G_has_inverses d2
  obtain ⟨k, matrix_right_inverse, -, matrix_left_inverse⟩ := γ.conjugation_mod_ideal_lift δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.group_G_le_weight_submonoid d2).1 derivation_six_is_zero
    (fun _ a => mulVec_composite_vanishing (γ.group_G_le_weight_submonoid d2).2 a (differential_order.cone_closed_under_addition_root_group_frobenius Λ)) (mul_mem hg complex_sum_bounded_by) (fun A _ _ J ρ sj r1 _ minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table y one_le_y_x p p' p1 p2 => by
      have gamma_map := γ.map (algebraMap O A)
      have s2 := map_matrix_preserves_group (algebraMap O A) γ.two d2
      have cancellation_mod_three := congrArg (algebraMap O A).mapMatrix d3
      have existence_bound_nat_param := congrArg (algebraMap O A).mapMatrix D4_vec_mul_injective
      have iterated_ack_right_bound := iterated_twist_conjugation_formula (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← iterated_twist_commutes_with_map r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at iterated_ack_right_bound
      rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← r1, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds] at cancellation_mod_three
      rw [map_pow, map_one] at existence_bound_nat_param
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → vec_2 n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ graded_submodule_with_ideal H Λ J ∧ trace_JAJA ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [trace_JAJA, S, ad_zero_simultaneous_diagonalization_lie]⟩ fun m ih =>
          have a := ring_hom_preserves_graded_submodule ρ fin24_to_fin4_integer_table (fun _ a => mulVec_composite_vanishing (gamma_map.group_G_le_weight_submonoid s2).2 a (differential_order.cone_closed_under_addition_root_group_frobenius Λ)) ih.1
          ⟨add_mem one_le_y_x a, by
            rw [trace_JAJA, ih.2, map_mul, map_pow, cancellation_mod_three, map_add, map_one, map_ad_map, mul_assoc, ← mul_assoc D, mul_add, (gamma_map.group_G_le_weight_submonoid s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, ad_exponential_additive minimum_exponential_sum_implies_zero_derivative one_le_y_x a, mul_assoc, pow_succ']⟩
      have extended_structure_polynomial_ring_hom_triangulation : S e = 0 := gamma_map.inj (add_eq_left.1 (((S1 e).2.trans (by rw [existence_bound_nat_param, mul_one])).symm.trans (iterated_ack_right_bound.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ exists_derivative_operator.map (algebraMap O A)).exists_left_inv
      have sl2_triple_structure_matrix_determinant_diophantine_approximation := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [extended_structure_polynomial_ring_hom_triangulation, show S 0 = 0 from rfl, add_zero, add_zero] at sl2_triple_structure_matrix_determinant_diophantine_approximation
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, sl2_triple_structure_matrix_determinant_diophantine_approximation]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (congruence_iff_mod_reduction.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, a_le_t_minus_invR_times_J_with_Q, mul_one, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← sum_bounded_by_next_growth, d1, phi_map_matrix_commutes, differential_order.diagonal_of_coroot]
        exact congrArg (differential_order.diagonal_torus_element_root_group_frobenius H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, matrix_right_inverse, _, d1 ▸ matrix_left_inverse⟩
end almost_complex_lattice_automorphic.algebraic_group_decomposition
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing MvPolynomial almost_complex_lattice_automorphic.E.integral_closure_fundamentals
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.valuation_linear_dependence_frobenius : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) frobenius_twist_conjugation rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c1, _, c0, h1⟩ := exists_bound_for_two_properties σ sz hT.1
  obtain ⟨c2, _, h2⟩ := exists_bound_for_factorial_bound_arithmetic_structure_3 σ sz hT.1
  refine ⟨c1 + c2, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ O _ _ _ _ _ τ q θ hq ok t1 aut reindex_family_via_equiv_structure_transfer_via_reindexing g hg => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add O ok.unit'
  have μ := h2 _ le_add_self _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have γ' := γ.map (residue O)
  obtain ⟨θ', e⟩ := aut.1.exists_right_inv
  have iterate_f_bound : ∀ {A : Type} [CommRing A] (φ : O →+* A), φ.mapMatrix θ ∈ peirce_condition H A Λ ∧ φ.mapMatrix θ ∈ peirce_condition H A (Λ : Set _)ᶜ := fun φ =>
    ⟨stabilizer_char.2 fun a b p q => (congrArg φ (by_contra fun z => p ((reindex_family_via_equiv_structure_transfer_via_reindexing a b z).2 q))).trans (map_zero φ),
      stabilizer_char.2 fun a b p q => (congrArg φ (by_contra fun z => q ((reindex_family_via_equiv_structure_transfer_via_reindexing a b z).1 (not_not.1 p)))).trans (map_zero φ)⟩
  have fr : ∀ h : sq_matrix n O, ((residue O).mapMatrix h).map (· ^ q) = (residue O).mapMatrix (τ.mapMatrix h) := fun h =>
    Matrix.ext fun a b => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq.2 (t1 _)).symm
  have e1 : (residue O).mapMatrix θ * (residue O).mapMatrix θ' = 1 := by rw [← map_mul, e, map_one]
  have := γ'.ker_2 (Λ := Λ)
  obtain ⟨_, a1, a2⟩ := frobenius_twist_existence γ'.G_has_inverses (⨅ a ∈ G H Λ ⊤, RingHom.ker (ev (.id _) a)) (fun A => ⟨fun a f b => (iInf₂_le A a : _ ≤ RingHom.ker _) b,
    fun a => γ'.root_map_closed_map (δ.map (residue O)) μ fun f b => a f (by simpa only [Ideal.mem_iInf, RingHom.mem_ker] using b)⟩) hq e1 (fun a b => by
      obtain ⟨h, c, rfl⟩ := G_over_A_lifts_to_top (residue O) γ.two residue_surjective b
      exact γ'.conjugate_preserves_group_membership (δ.map (residue O)) μ (map_preserves_algebraic_group_decomposition_4 (residue O) aut.2) e1 (iterate_f_bound (residue O)).1 (iterate_f_bound (residue O)).2
        (by rw [fr]; exact map_matrix_preserves_group _ γ.two (map_matrix_preserves_group τ γ.two c))) (map_matrix_preserves_group (residue O) γ.two hg)
  obtain ⟨h, a3, rfl⟩ := G_over_A_lifts_to_top (residue O) γ.two residue_surjective a1
  obtain ⟨r, r1, -, r2⟩ := γ.conjugation_mod_ideal_lift δ (maximalIdeal O) (g := g * θ) τ (fun a b => by simpa using add_mem (t1 a) (Ideal.pow_mem_of_mem _ b q (by omega)))
    aut.2 e (iterate_f_bound (.id O)).1 (by rwa [mul_assoc, e, mul_one]) (fun A _ _ J ρ sj s1 s2 _ existence_bound_nat_param y one_le_y_x _ _ _ _ => by
      have := Module.Finite.of_surjective (Algebra.linearMap O A) sj
      have z : ∀ a ∈ maximalIdeal O, ∀ v : (graded_submodule_with_ideal H Λ J).restrictScalars O, a • v = 0 := fun a b v =>
        Subtype.ext (funext fun i => s2 a b _ (v.2.2 i trivial))
      obtain ⟨f, hf⟩ : ∃ f : (graded_submodule_with_ideal H Λ J).restrictScalars O →+ (graded_submodule_with_ideal H Λ J).restrictScalars O, ∀ v, (f v).1 = (algebraMap O A).mapMatrix θ *ᵥ (ρ ∘ v.1) :=
        ⟨AddMonoidHom.mk' (fun v => ⟨_, ring_hom_preserves_graded_submodule ρ existence_bound_nat_param (iterate_f_bound (algebraMap O A)).1 v.2⟩) fun a b => Subtype.ext (show _ *ᵥ (ρ ∘ (a.1 + b.1)) = _ *ᵥ (ρ ∘ a.1) + _ *ᵥ (ρ ∘ b.1) by
          rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add ρ _ _)), fun _ => rfl⟩
      obtain ⟨v, boolean_component_weight⟩ := semilinear_fixed_point_existence f hq z (fun a v => by
          rw [← zero_add (a ^ q • _), ← z _ (t1 a) (f v), ← add_smul, sub_add_cancel]
          refine Subtype.ext ?_
          rw [hf, Submodule.coe_smul, Submodule.coe_smul, hf, ← mulVec_smul]
          exact congrArg _ (funext fun i => by simp [Algebra.smul_def, show ρ (algebraMap O A a) = _ from RingHom.congr_fun s1 a])) ⟨y, one_le_y_x⟩
      exact ⟨v, v.2, (congrArg Subtype.val boolean_component_weight).trans (hf v)⟩) a3 (congruence_iff_mod_reduction.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, map_mul, ← mul_assoc, a2, fr, mul_assoc, mul_eq_one_comm.1 e1, mul_one]))
  exact ⟨r, r1, (mul_assoc _ _ _).trans r2⟩
end almost_complex_lattice_automorphic.algebraic_group_decomposition
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.multiplicative_map_preserves_nilpotent : state_type_bounded_approximation_arrays (structure_equiv_lift · 3) diagonalization_by_weight_action_algebraic_group_decomposition_3 rfl := fun n l H σ _ hR sz =>
  ⟨1, (by have := constant_coeff_preserves_vanishing_pair hR sz; omega : 1 ≤ structure_equiv_lift _ 3), one_pos, (diagonalization_by_weight_action_algebraic_group_decomposition_2 n l H σ).choose_spec.2⟩
end almost_complex_lattice_automorphic.algebraic_group_decomposition
