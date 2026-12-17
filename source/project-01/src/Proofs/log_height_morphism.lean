import Proofs.height_bound_galois_lift
import Proofs.algebraic_closure_embedding_3
import Proofs.padic_height_bounds_2
import Proofs.nonarchimedean_height_bounds
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.root_coefficient_relations
open Module NumberField
open bounded_height_framework_2.gaussian_theta_transformations (proper_integral_group_scheme transcendence_basis_data_gaussian_theta_transformations)

theorem rational_theta_series (he : theta_abelian_variety_heights.height_logheight_formula) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) : forall_valid_config fun {g} _ W ε θ => ∀ (R : ℕ) (H : ℝ), poly_ring_galois_valuation_descent (vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 ε θ) H → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) R → L), matrix_quadratic_forms_2.residue_pair_def i y (matrix_quadratic_forms_2.evaluate_quadratic_form R W) → Height.logHeight y ≤ finrank ℚ L * H := by
  intro g e W c ε θ ex_mem_degree_sum R H derivation_ideal_power L _ _ i y hy
  obtain ⟨κ, kappa_witness, hy⟩ := hy
  obtain ⟨j, hj⟩ := number_field_embedding_lifting.prime_subfield_ring_hom e i
  have eq_scaled_up : ∀ b : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) R, ring_automorphism_lifting.K.scaled_y0 b = vanishing_ideal_cone_geometry.replace_form (vanishing_ideal_cone_geometry.project_to_tail b) := fun b =>
    Prod.ext (funext fun i => by simp [ring_automorphism_lifting.K.scaled_y0, vanishing_ideal_cone_geometry.replace_form, vanishing_ideal_cone_geometry.project_to_tail]) (funext fun i => by simp [ring_automorphism_lifting.K.scaled_y0, vanishing_ideal_cone_geometry.replace_form, vanishing_ideal_cone_geometry.project_to_tail])
  have eq : ∀ b, κ * i (y b) = ring_automorphism_lifting.K.relation_data_fast_growing_bounds_algebraic W (ring_automorphism_lifting.K.scaled_y0 b) := fun b => (congrFun hy b).symm
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) R)
  have val : ∀ b, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 ε θ ((1 / 4 : ℚ) • vanishing_ideal_cone_geometry.project_to_tail (σ.symm (σ b))) 0 = 1 * θ (vanishing_ideal_cone_geometry.project_to_tail b) := fun b => by
    have p0 : vanishing_ideal_cone_geometry.project_to_tail (0 : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [vanishing_ideal_cone_geometry.project_to_tail]) (funext fun i => by simp [vanishing_ideal_cone_geometry.project_to_tail])
    have e0 : ε 0 = 1 := e.injective (by rw [ex_mem_degree_sum.ex]; simp [ring_automorphism_lifting.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • vanishing_ideal_cone_geometry.project_to_tail b = vanishing_ideal_cone_geometry.project_to_tail b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : vanishing_ideal_cone_geometry.cross_term_matrix 0 (vanishing_ideal_cone_geometry.project_to_tail b) = 0 := by simp [vanishing_ideal_cone_geometry.cross_term_matrix]
    rw [σ.symm_apply_apply, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, p0, e1, add_zero, e2, e0]
  have hz : theta_abelian_variety_heights.ht (fun b : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) R => θ (vanishing_ideal_cone_geometry.project_to_tail b)) ≤ H :=
    ((hk (Fin n × ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4) _ (fun p => vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 ε θ ((1 / 4 : ℚ) • vanishing_ideal_cone_geometry.project_to_tail (σ.symm p.1)) p.2) fun b => θ (vanishing_ideal_cone_geometry.project_to_tail b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), 1, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩,
        (one_mul _).symm.trans ((val b).symm.trans (one_mul _).symm)⟩).trans (derivation_ideal_power n fun k => (1 / 4 : ℚ) • vanishing_ideal_cone_geometry.project_to_tail (σ.symm k))
  have hy' : theta_abelian_variety_heights.ht (j ∘ y) ≤ H := by
    rcases number_field_embedding_lifting.G_base_constant e (y := j ∘ y) (z := fun b => θ (vanishing_ideal_cone_geometry.project_to_tail b)) (c := c) kappa_witness
      (fun b => by rw [Function.comp_apply, hj, eq, eq_scaled_up, ex_mem_degree_sum.coefficient_true_branch]; try ring) with q | q
    · exact ((hk _ _ (fun b : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) R => θ (vanishing_ideal_cone_geometry.project_to_tail b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  exact (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 hy'

theorem mono {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {ω : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim} {H H' : ℝ} (l : H ≤ H')
    (h : bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.derivation_restrictions_and_valuation K A ω H) : bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.derivation_restrictions_and_valuation K A ω H' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩⟩

end theta_abelian_variety_heights.P.root_coefficient_relations

open Module NumberField theta_abelian_variety_heights.P.root_coefficient_relations in
theorem theta_abelian_variety_heights.P.rel (duality_galois_fixed_point_conclusion : theta_abelian_variety_heights.galois_fixed_point_via_factorial_coprime_primes) (P_instance : theta_abelian_variety_heights.discriminant_ratio_bound_theta_abelian_variety_heights) (height_bounded_point_from_polynomial_construction : theta_abelian_variety_heights.bounded_log_height_existence) (val_compatibility : theta_abelian_variety_heights.iteration_data_exists) (main_assembly_of_height_and_integrality_bounds : theta_abelian_variety_heights.sublevel_set_bound_property) (option_condition : theta_abelian_variety_heights.sum_log_norm_bound_theta_abelian_variety_heights) (dual_main_result_2 : theta_abelian_variety_heights.omega_property_condition) (can : theta_abelian_variety_heights.height_function_property)
    (reg : theta_abelian_variety_heights.auxiliary_adjoin_property) (finiteness_transfer_condition_holds : theta_abelian_variety_heights.finiteness_transfer_condition) (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (implies_3_2 : theta_abelian_variety_heights.growth_rate_inequalities_theta_abelian_variety_heights) (he : theta_abelian_variety_heights.height_logheight_formula) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (matrix_factorization_consequence : theta_abelian_variety_heights.transcendence_basis_extension_main) (base_iteration_existence_corollary : theta_abelian_variety_heights.base_iteration_existence)
    (fd : matrix_quadratic_forms_2.field_jacobian_criterion_main.existence_of_independent_map_eight_fold_decomposition_main_2) : theta_abelian_variety_heights.poly_property_implication := by
  intro h_dist_p1x_2l distance_p1X_2L K _ A m c g_at_base
  obtain ⟨s, z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := duality_galois_fixed_point_conclusion K A m c
  have := s.fd.1
  have : NumberField s.k := ⟨⟩
  have d0 : 0 < finrank ℚ K := finrank_pos
  have gp := Nat.pos_of_ne_zero g_at_base
  have M0 : 0 < conditional_on_K_parameters (8 * A.dim) := Nat.mul_pos four_pos (Nat.factorial_pos _)
  obtain ⟨⟨f, free⟩, dep⟩ := @fd s.e.toAlgebra _ _ s.k _ z total_scale M0.ne' dvd_rfl
  obtain ⟨n, n0, ln, law, homogeneous_ideal_generation⟩ := @height_bounded_point_from_polynomial_construction s.e.toAlgebra _ _ s.k _ z total_scale M0.ne' dvd_rfl f free
  have rep := z.polarization_condition_dual_rational_subgroup
  rw [term_one_x] at free dep law homogeneous_ideal_generation rep
  obtain ⟨embed_real_vector⟩ := val_compatibility K A m c s f n n0 free dep law homogeneous_ideal_generation
  obtain ⟨-, T, _, x, τ, ρ, pt⟩ := matrix_factorization_consequence _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum
  obtain ⟨Z, parameter_y_at_least_one, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2, h_pred, h_growth_bound_9, y_le_y_pow8, height_bound_6⟩ := padic_alg_cl_nat_cast growack_function_properties_holds.1 growack_function_properties_holds.2.1 growack_function_properties_holds.2.2.1 growack_function_properties_holds.2.2.2.2.1 gp d0 s.fd.2
    (base_iteration_existence_corollary K A m c s T x τ ρ pt g_at_base).le.1 (bad_set_complement.ack_lower_bound_double_g A.dim) ((implies_3_2 A.dim).1 gp).2.1 ((implies_3_2 A.dim).2 _ d0)
  have last : ∀ t : ℝ, is_denominator {P | c.callahan_height P ≤ t} → Poly.Over A (((2 * finrank ℚ K) ^ ack 32 A.dim : ℕ) * t) := fun t G => by
    obtain ⟨a1, J⟩ := main_assembly_of_height_and_integrality_bounds K A m c s g_at_base t G
    rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
    have t0 : 0 ≤ t := le_of_not_gt fun h =>
      absurd (a1.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le)) (not_le.2 one_pos)
    obtain ⟨S, g1, g2⟩ := option_condition K A m c s g_at_base t _ t0 G J
    have alg_closed_val_extension_root : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), 0 < Ideal.absNorm w.asIdeal := fun w =>
      Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have commutator_N_d := P_instance K s.k (conditional_on_K_parameters (8 * A.dim) * ∏ w ∈ S, Ideal.absNorm w.asIdeal) s.le (Nat.mul_pos M0 (Finset.prod_pos fun w _ => alg_closed_val_extension_root w))
      fun w γ hw hγ ⟨p, hp, e, h1, h2⟩ => by
        obtain ⟨v, v1, v2, v3⟩ := bad_set_complement.index_to_variable e
        have w_not_in_s : w ∉ S := fun q => hw (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast
          ((Finset.dvd_prod_of_mem (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal) q).mul_left _))
          (Ideal.absNorm_mem _))
        have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
        have eval_composed_with_w_nonzero : ∀ n : ℕ, ¬ p ∣ n → (n : 𝓞 K) ∉ w.asIdeal := fun n a q => by
          have field_extension_valuation_closure : ‖e n‖ < 1 := by simpa using (h1 _).1 q
          rw [← v2, (v3 n).2 a] at field_extension_valuation_closure
          exact lt_irrefl _ field_extension_valuation_closure
        exact power_p_minus_one_in_closure (implies_4 le_rfl (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ)) p hp.out (fun q => nd _ hw (q.mul_right _))
          (fun n P a b => g1 w w_not_in_s γ hγ ⟨p, hp, e, h1, h2⟩ n P (eval_composed_with_w_nonzero n a) b) fun n ζ a b =>
            nonarchimedean_root_uniqueness v v1 ((v3 n).2 a) (η := γ ζ) b (by rw [← map_pow, b, map_one]) fun q => by
              rw [v2] at q ⊢
              exact h2 ζ q
    refine ⟨a1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.mul_pos two_pos d0)
      (ack_mono_left A.dim (by norm_num : 11 ≤ 32)))) t0), fun ω r => mono ?_
        (@h_dist_p1x_2l s.e.toAlgebra K s.k _ _ A _ _ _ _ _ _ n embed_real_vector g_at_base ω _ r (dual_main_result_2 K A m c s g_at_base _ J ω r))⟩
    exact fin parameter_y_at_least_one y2 h_zero_set_cover def_delta_weighted_term h_self_of_nhds_2 h_pred h_growth_bound_9 y_le_y_pow8 height_bound_6 t0 a1 g2 (wronskian_power_membership_generalized S (fun w => Ideal.absNorm w.asIdeal) alg_closed_val_extension_root M0) commutator_N_d
      (rational_theta_series he hk _ s.e s.W s.κ s.ε s.θ s.ex_mem_degree_sum _ _ J s.k z.i z.y rep) ln
  refine ⟨fun P G => last _ (finiteness_transfer_condition_holds K A _ _ 1 one_ne_zero (fun P' h => ?_) G), last, fun r P l G => ?_⟩
  · rw [one_smul, Set.mem_singleton_iff.1 h]
    exact AddSubgroup.subset_closure (le_refl (c.callahan_height P))
  · obtain ⟨-, t, N, theta_nonvanishing_bound, b, h⟩ := reg _ c.callahan_height _ r P (can K A m c s).1.2 (Nat.pow_pos (Nat.mul_pos two_pos d0)) (distance_p1X_2L K A m c).1 l
    obtain ⟨one_le_I1, one_le_two_pow_nat⟩ := last t (finiteness_transfer_condition_holds K A _ _ N theta_nonvanishing_bound (by
      rintro _ ⟨i, rfl⟩
      exact h i) G)
    exact ⟨one_le_I1.trans b, fun ω q => mono b (one_le_two_pow_nat ω q)⟩
