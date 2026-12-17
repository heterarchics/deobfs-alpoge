import Proofs.bounded_system_complexity
import Proofs.lattice_root_decomposition

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.E
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Set
open automorphic_transfer_framework.S hiding alternating_form_hyperbolic_basis hermitian_complex_structure
open fast_growing_bounds_algebraic (growth_param_conditions A vanishing_ideal_cone_geometry coordinate_integrality fast_growing_structure iterate_99 bounded_integral_element_bounded_integrality neighborhood_structure)
open matrix_quadratic_form_bounds (inverse_sq_list)
open theta_series_lie_algebra (submodule_of_sub seminorm_axioms orbit_decomposition_axioms complex_conjugation_axioms extended_siegel_domain)
variable {n m g r i j a b R : ℕ} {D : theta_structure_torus_fourier_theta_series n} {F : ℕ → ℕ}

theorem pair_shift (l : inverse_sq_list) (M : seminorm_axioms) (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) {y₀ v₀ s₀} (h : is_admissible_sub D y₀) (boolean_component_weight : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) {L' : structure_alt_jac m} {α β}
    (A : weight_split_data D L' α β) (k : automorphic_data_structure_automorphic_equivariance_bounds D g r) (S : good_element_structure_valuation_integral_closure_convergence D k.χ) (p : ∀ j, automorphic_transfer_framework.S.hermitian_complex_structure D y₀ (bounded_of_le ℝ (k.χ j))) {transfer_structure_transfer_structure_and_integral_closure E ρ π e sg pr μ₀}
    (o : affine_set D μ₀ = affine_set D (iterated_twist D y₀ v₀ s₀)) : ∃ ε : embedding_data_automorphic_transfer_framework D μ₀ r ⟨⟨m, L', _, A.special_mu_set h⟩, transfer_structure_transfer_structure_and_integral_closure, E, ρ, π, e, sg, pr⟩ (D.u.map (k.s ℚ)),
      ε.ρ = k.ρ ℚ M ∧ ε.α = α := by
  have c : ∀ x i j, k.ρ ℚ M x (theta_series_lie_algebra.g_inverse_lipschitz g r (.inl i)) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j))) = (map_int_poly_to_rat ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [automorphic_data_structure_automorphic_equivariance_bounds.ρ, automorphic_data_structure_automorphic_equivariance_bounds.ρ₀, submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, automorphic_data_structure_automorphic_equivariance_bounds.v]
  have c' : ∀ (v : Fin r → vec_2 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inl i)) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j)))) =
      ∑ j, map_int_poly_to_rat ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ extended_siegel_domain g r ×ˢ almost_complex_lattice_automorphic.affine_set L' (map_int_poly_to_rat ℝ α *ᵥ y₀) ∧ unit_conjugate x.2 = I • map_int_poly_to_rat ℂ α *ᵥ μ ∧ theta_series_lie_algebra.to_onnf_abbrev x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.rho_of_ad_bracket M (perturbation_weight h) x⟩, ⟨A.matrix_full_rank, k.inj S M A h, ?_, fun x q => (A.alpha_x_zero_iff_orthogonal (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.F_j_maps_into_G u, (c' _).trans (k.matrix_image u)⟩⟩, fun s q d i => ?_⟩, rfl, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.rho_eq_s_on_G2 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.rho_eq_s_on_G2 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.a_is_weight_vector (perturbation_weight h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (theta_series_lie_algebra.central_element g r), ← vec_map_rat_cast_rat D.w, k.rho_decomposition, theta_series_lie_algebra.central_element,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.rho_inverse_characterization M).2 ⟨(k.r_zero_or_distance_one (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [invariance_under, q]; simp [iterated_power_tower_bounded_height_finiteness]
    · simp [e_operators_on_grade_zero w_is_grade_zero, k.alpha_mul_w_zero S]
  · have := k.rel (μ := μ) S M A h l block_matrix_type valuation_integral_closure_convergence p boolean_component_weight hs
    rw [o, show ∑ i, μ i • theta_series_lie_algebra.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.rho_expand_via_basis M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (inj_on l M block_matrix_type valuation_integral_closure_convergence q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.orthogonality_E_F, e_operators_on_grade_one (a j), e_operators_on_grade_one (b j), -mulVec_mulVec] using
      congrArg (map_int_poly_to_rat ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (e_operators_on_grade_two q).2.2, (e_operators_on_grade_zero (zero_w_in_G_zero w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.rho_eq_s_on_G2 M q, submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, automorphic_data_structure_automorphic_equivariance_bounds.s, e_operators_on_grade_two q, vec_map_rat_cast_rat] using d (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inl j))) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem A_9i_le_iterated_F (g : fast_growing_structure F) (B : growth_param_conditions R) (k : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j ((sc_from_growth g B).tower_10_pow_100 i) ≤ (sc_from_growth g B).tower_10_pow_100 k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  exact (infl_bound_via_A g (by omega) _).trans (Function.iterate_add_apply F m i R).ge
theorem valuation_bound_monotone_in_radius {K β : Type} [Field K] [fast_growing_bounds_algebraic.derivation_basis_structure K β] {x : β} (h : coordinate_integrality K a x) (l : a ≤ b) : coordinate_integrality K b x := fun j => denominator_monotone (h j) l
theorem square_upper_bound {σ τ : Type} {α : Matrix σ τ ℚ} (h : neighborhood_structure a α) (l : a ≤ b) : neighborhood_structure b α := fun i j => denominator_monotone (h i j) l
theorem lattice_predicate_monotone_in_bound {L : structure_alt_jac n} (h : fast_growing_bounds_algebraic.choice_admissibility L a) (l : a ≤ b) : fast_growing_bounds_algebraic.choice_admissibility L b := ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Nat.cast_le.2 l)⟩
theorem monotone_in_rank_bound {D : data_bundle_almost_complex_lattice_automorphic} (h : bounded_integral_element_bounded_integrality D a) (l : a ≤ b) : bounded_integral_element_bounded_integrality D b := ⟨h.1.trans l, lattice_predicate_monotone_in_bound h.2.1 l, valuation_bound_monotone_in_radius h.2.2 l⟩
theorem integrality_monotone {B : augmented_filter_structure g} (h : basis_good_condition B a) (l : a ≤ b) : basis_good_condition B b := ⟨monotone_in_rank_bound h.1 l, monotone_in_rank_bound h.2.1 l, monotone_in_rank_bound h.2.2.1 l, fun i => square_upper_bound (h.2.2.2 i) l⟩
theorem prime_ideal_height_lift {x : vec_2 n ℚ} (h : rational_bounded_by a x) (l : a ≤ b) : rational_bounded_by b x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem relation_implies_opaque_property {x : vec_2 n ℚ} (h : rational_bounded_by a x) : coordinate_integrality ℚ a x := fun i => prop_implies_succ (h i.1).1 (h i.1).2
theorem opaque_D_monotone_in_second_arg (h : choice_admissibility D a) (l : a ≤ b) : choice_admissibility D b := ⟨h.1.trans l, (lattice_predicate_monotone_in_bound ⟨h.1, h.2.1⟩ l).2, prime_ideal_height_lift h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ q => ⟨q.1, prime_ideal_height_lift q.2 l⟩)⟩
theorem event_relation_monotone_in_second_arg {μ₀} {B : augmented_filter_structure g} {𝔲} {e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲} (h : good_parameters_condition e a) (l : a ≤ b) : good_parameters_condition e b :=
  ⟨opaque_D_monotone_in_second_arg h.1 l, h.2.1.trans l, integrality_monotone h.2.2.1 l, square_upper_bound h.2.2.2.1 l, fun i => square_upper_bound (h.2.2.2.2.1 i) l, h.2.2.2.2.2.trans
    (Submodule.span_mono fun _ q => ⟨q.1, q.2.imp fun _ q => ⟨fun i j => (q.1 i j).trans (Nat.cast_le.2 l), q.2⟩⟩)⟩
theorem fiber_set_bounded_dependence_structure {s : Sc} (h : choice_admissibility D a) (l : a ≤ s.R) : bounded_by_s_class s D.L 0 ∧ algebraic_element ℚ s D.w 0 := ⟨⟨lattice_predicate_monotone_in_bound ⟨h.1, h.2.1⟩ l⟩, ⟨valuation_bound_monotone_in_radius (relation_implies_opaque_property h.2.2.1) l⟩⟩

theorem field_element_property_decomposition (x : main_hypotheses_bundle_automorphic_transfer_framework_3) (γ : fast_growing_structure F) (y0_in_domain_X : fast_growing_bounds_algebraic.covering_property_fast_growing_bounds_algebraic F) (from_y : basis_extension_statement F) : decomposition_existence_statement (iterate_99 F) := by
  rintro n D _ ⟨y₀, v₀, s₀, h₀, boolean_component_weight, hs, rfl⟩ R B submatrix_2
  obtain ⟨s, e⟩ : ∃ s, s = sc_from_growth γ B := ⟨_, rfl⟩
  have st : ∀ {j i} k, j + 9 * i ≤ 9 * k → A j (s.tower_10_pow_100 i) ≤ s.tower_10_pow_100 k := fun k l => e ▸ A_9i_le_iterated_F γ B k l
  have trace_zero_sl2_subalgebra : ∀ i, F (s.tower_10_pow_100 i) = s.tower_10_pow_100 (i + 1) := fun i => e ▸ ((sc_from_growth γ B).bounded_succ_instance i).symm
  rw [show iterate_99 F R = s.tower_10_pow_100 99 from e ▸ rfl]
  replace submatrix_2 : ∀ i, choice_admissibility D (s.tower_10_pow_100 i) := fun i => opaque_D_monotone_in_second_arg submatrix_2 (e ▸ (sc_from_growth γ B).up (i := 0))
  clear e
  have := fun i => (fiber_set_bounded_dependence_structure (s := sc_from_ack_two (s.f_preserves_bound i)) (submatrix_2 i) le_rfl).1
  have := fun i => (fiber_set_bounded_dependence_structure (s := sc_from_ack_two (s.f_preserves_bound i)) (submatrix_2 i) le_rfl).2
  obtain ⟨m, L', α, β, a, ⟨c1⟩, ⟨c2⟩⟩ := exists_good_lattice_and_roots (s := sc_from_ack_two (s.f_preserves_bound 0)) (D := D)
  replace c1 := lattice_predicate_monotone_in_bound c1 (st 7 (by omega))
  replace c2 := valuation_bound_monotone_in_radius c2 (st 8 (by omega))
  obtain ⟨_, o, abs_le_one_cases⟩ := y0_in_domain_X m L' _ (s.f_preserves_bound 7) c1 _ (a.special_mu_set h₀)
  obtain ⟨y, q, rfl, -⟩ := a.surj_onto_image h₀ o
  have h := has_relatively_compact_range.nondegenerate_implies_pure q
  rw [trace_zero_sl2_subalgebra] at abs_le_one_cases
  have : algebraic_element ℚ (sc_from_ack_two (s.f_preserves_bound 8)) α 0 := ⟨c2⟩
  have : algebraic_element ℝ (sc_from_ack_two (s.f_preserves_bound 8)) (map_int_poly_to_rat ℝ α *ᵥ y) 0 := ⟨abs_le_one_cases⟩
  have : algebraic_element ℝ (sc_from_ack_two (s.f_preserves_bound 15)) y 0 := ⟨valuation_bound_monotone_in_radius (implies_real_condition (s.f_preserves_bound 8) h a) (st 15 (by omega))⟩
  obtain ⟨r, nat_literal_bound, χ, p, S, main_result_step_three⟩ := integer_vector_existence_bijection_instance (s.f_preserves_bound 15) h
  replace main_result_step_three := valuation_bound_monotone_in_radius main_result_step_three (st 20 (by omega))
  have : sc_reaches_class s n 0 := ⟨(submatrix_2 0).1⟩
  have : sc_reaches_class s r 1 := ⟨nat_literal_bound.trans (count_in_set s _ _)⟩
  obtain ⟨_, _⟩ := fiber_set_bounded_dependence_structure (s := sc_from_ack 0 (s.f_preserves_bound 20)) (submatrix_2 20) le_rfl
  have : sc_reaches_class (sc_from_ack 0 (s.f_preserves_bound 20)) r 0 := ⟨count_in_set s _ 20⟩
  have : algebraic_element ℚ (sc_from_ack 0 (s.f_preserves_bound 20)) χ 0 := ⟨main_result_step_three⟩
  obtain ⟨g, shifted_finsupp_construction, k, rfl, linear_bound_coefficient⟩ := existence_of_structured_sequence (s := sc_from_ack 0 (s.f_preserves_bound 20)) h χ p
  have : sc_reaches_class s g 2 := ⟨shifted_finsupp_construction.trans (count_in_set s _ _)⟩
  have : sc_reaches_class (sc_from_ack_two (s.f_preserves_bound 22)) g 0 := ⟨count_in_set s _ 22⟩
  have : sc_reaches_class (sc_from_ack_two (s.f_preserves_bound 22)) r 0 := ⟨count_in_set s _ 22⟩
  have : algebraic_element ℚ (sc_from_ack_two (s.f_preserves_bound 22)) k.χ 0 := ⟨valuation_bound_monotone_in_radius main_result_step_three s.up⟩
  have : ∀ j, algebraic_element ℚ (sc_from_ack_two (s.f_preserves_bound 22)) (k.F j) 0 := fun j => ⟨valuation_bound_monotone_in_radius (linear_bound_coefficient j).1.al ((iterate_ack_le_ack_succ 4 _ _).trans
    ((ack_le_ack (by omega) (count_in_set s (s.tower_10_pow_100 20 + (20 * (r * n) + 20)) 21)).trans (st (j := 1) 22 (by omega))))⟩
  have main_result_final := solution_divisibility_and_nonvanishing (s := sc_from_ack_two (s.f_preserves_bound 22)) k fun j => (linear_bound_coefficient j).2
  obtain ⟨⟨_, transfer_structure_transfer_structure_and_integral_closure, E, ρ, π, e, sg, pr⟩, rfl, property_B_monotone_in_R⟩ := from_y g ⟨m, L', _, a.special_mu_set h⟩ _ (count_in_set s _ 8) ⟨s.f_preserves_bound 8, lattice_predicate_monotone_in_bound c1 s.up, abs_le_one_cases⟩
  obtain ⟨ε, e1, e2⟩ := pair_shift x.G.f.complexification_tensor_lift x.l.seminorm_axioms_2 x.l.orbit_decomposition_axioms_2 x.l.complex_conjugation_axioms_2 h boolean_component_weight hs a k S p (sg := sg) (pr := pr)
    (connectedComponentIn_eq ((height_bound_iff_monic_polynomial h₀ boolean_component_weight hs).2 ⟨y, q, _, boolean_component_weight, _, hs, rfl⟩))
  have := fun i : Fin n => (inferInstance : algebraic_element ℚ (sc_from_ack_two (s.f_preserves_bound 22)) (Pi.single i 1 : vec_2 n ℚ) 1)
  refine ⟨g, r, _, _, ε, submatrix_2 _, count_in_set s _ _, integrality_monotone property_B_monotone_in_R ((trace_zero_sl2_subalgebra 8).trans_le s.up), fun i j => (congrArg (vanishing_ideal_cone_geometry _ <| · i j) e2).mpr (denominator_monotone (c2 (i, j, ())) s.up),
    fun i => (congrArg (fun f : _ →ₗ[ℚ] _ => neighborhood_structure _ (f _)) e1).mpr (square_upper_bound (main_result_final _).2 (st 99 (by omega))),
    Submodule.map_le_iff_le_comap.2 ((submatrix_2 22).2.2.2.trans (Submodule.span_le.2 fun z o => ?_))⟩
  have : algebraic_element ℚ (sc_from_ack_two (s.f_preserves_bound 22)) z 1 := ⟨valuation_bound_monotone_in_radius (relation_implies_opaque_property o.2) (P.bound_A_monotone 1 _)⟩
  have : algebraic_element ℚ s (k.s ℚ z) 26 := ⟨valuation_bound_monotone_in_radius (main_result_final z).1.al (st 26 (by omega))⟩
  choose c hc using fun i j => den holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality (property_z_monotone_in_R s 26 (q := k.s ℚ z i j))
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (s.tower_10_pow_100 26).factorial_ne_zero)]
  refine Submodule.subset_span ⟨Submodule.smul_mem _ _ ⟨z, o.1, rfl⟩, of c, fun i j => bounded_integer_abs_le_R holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality ?_, Matrix.ext hc⟩
  rw [of_apply, hc]
  exact property_z_monotone_in_R s 99
end diophantine_approximation_bounds_7.E
