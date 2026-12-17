import Proofs.nilpotent_exponential
import Proofs.isometry_lattice_bounds
import Proofs.lie_algebra_weight_support

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.T
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition modulus_exponent_shifted K A MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data)
open frobenius_lift_framework (OpSubgroupStructure complex_structure_matrix map_int_to_rat)

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d M M' B : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {P Q Q' : triplet_structure e} {y y' : vec_2 D.n ℝ} {F F' : symplectic_change_of_basis e}
  {a a' k k' : sq_matrix D.n (contraction_like_map p)} {α : sq_matrix D.n ℚ} {c c' : refined_local_solution_data e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : sq_matrix e.s.N ℂ}
  {j Y : sq_matrix e.s.N e.w.V} {Z : vec_2 e.s.N e.w.V} {z : vec_2 e.s.N ℂ}
theorem coprime_power_reduction {i : ℕ} (u : multiplier_structure D D (d * p ^ i) α) (cd : d.Coprime p) (m : semiconj_map p α ∈ unit_approximation_set D p 3) : multiplier_structure D D (p ^ i) α := by
  have k : ∀ α : sq_matrix D.n ℚ, (∃ A, map_int_to_rat A = ((d * p ^ i : ℕ) : ℚ) • α) → (∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α)) → ∃ A, map_int_to_rat A = ((p ^ i : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ t => den_one_iff_int_mul.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · have e' : (p ^ i : ℕ) * α a b = Rat.divInt (A a b) d := by
          rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast left_ne_zero_of_mul u.1.ne'), mul_comm, Int.cast_natCast, ← mul_assoc,
            ← Nat.cast_mul]
          exact (congrFun₂ e a b).symm
        exact pl.ne_one (Nat.eq_one_of_dvd_coprimes cd (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
      · exact norm_le_one_denominator_coprime (q := ⟨⟨l, pl⟩, z⟩) (t _ a b) (by simpa only [Rat.den_natCast, one_mul] using ld.trans (Rat.mul_den_dvd _ _))
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := iff_integral_extension_automorphism.1 u
  exact iff_integral_extension_automorphism.2 ⟨pow_pos hasDerivAt_product_scaled.pos i, h1, h2, h3, k α h4 fun _ => modular_set_implies_condition m, k _ h5 fun q => det_inv_eq_inv_det (p := p) u ▸ integral_iff_unit_everywhere.1 m.2.2 q⟩
theorem set_implies_mem_2 (l : 3 ∣ M) (m : a ∈ unit_approximation_set D p M) : a ∈ unit_approximation_set D p 3 := ⟨m.1, rel_divisor_down l m.2.1, m.2.2⟩
theorem action_preserves_theta_and {v : frobenius_lift_framework.rule_entry p} {n : ℕ} {f γ} (l : 3 ∣ M) (u : complex_structure_matrix C v M n f) (g : γ ∈ D.tag_of M) (m : y ∈ D.X) (i) :
    f (multiplicative_action_instance γ y) / C.θ 3 (multiplicative_action_instance γ y) i ^ n = f y / C.θ 3 y i ^ n := by
  obtain ⟨s, s0, t⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y m _ (hom_group_action_equiv γ y ▸ (unit_for g).2.1.2 y m)).2 ⟨γ, set_antitone_in_M l g, rfl⟩
  rw [u.2.2 γ g y m s t, t, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
section
variable (h3 : 3 < p)
include h3
theorem coset_membership_ratio (u : a ∈ unit_approximation_set D p M) (u' : a' ∈ unit_approximation_set D p M) (m : k ∈ unit_approximation_set D p 3) (m' : k' ∈ unit_approximation_set D p 3) {b} (i : b ∈ unit_approximation_set D p 3)
    (t : p_adic_approximation_p_adic_valuation_galois_2 M (b * (a * k)) (a' * k')) : p_adic_approximation_p_adic_valuation_galois_2 M b (k' * k⁻¹) := by
  have := rel_mul_right (integral_iff_unit_everywhere.1 m.2.2) (relation_M_transitive (relation_M_symmetric (rel_mul_left (fun _ => modular_set_implies_condition i) (rel_mul_right (fun _ => modular_set_implies_condition m) u.2.1)))
    (relation_M_transitive t (rel_mul_right (fun _ => modular_set_implies_condition m') u'.2.1)))
  rwa [one_mul, one_mul, mul_assoc, right_inverse_in_units_set h3 m.1, mul_one] at this
theorem injective_hom_iff (L : OpSubgroupStructure p M) (r : lie_algebra_data M k P y F) : lie_algebra_data M k P y' F' ↔ ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y ∧ F' * le_pow_base_bound (int_vec_to_rat γ) = F := by
  obtain ⟨m, a, u, w⟩ := r
  refine ⟨fun ⟨_, a', u', w'⟩ => ?_, fun ⟨γ, g, s, t⟩ => ?_⟩
  · obtain ⟨d, cd, α, hk, t1, (t2 : a' * k = _ * (a * k)), sum_bounded_by_next_growth⟩ := eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds w) w'
    have i := mul_mem_of_mem h3 (modular_set_mul_closed (set_implies_mem_2 L.2.1 u) m) (t2 ▸ modular_set_mul_closed (set_implies_mem_2 L.2.1 u') m)
    obtain ⟨γ, g, rfl⟩ := lift_to_set_member hk cd L.1 L.2.2 ⟨i.1, right_inverse_in_units_set h3 m.1 ▸ coset_membership_ratio h3 u u' m m i (t2 ▸ congruent_mod_N_refl), i.2.2⟩
    exact ⟨γ, g, t1.trans (hom_group_action_equiv _ _), sum_bounded_by_next_growth⟩
  · have i := unit_in_level_set h3 (gamma_construction_in_special_set (set_antitone_in_M L.2.1 g))
    exact ⟨m, _, modular_set_mul_closed ⟨i.1, embed_det_is_unit g hasDerivAt_product_scaled, i.2.2⟩ u, eq_trans_idempotent_eigenvalue_bounds w (eq_from_gamma_data (set_antitone_in_M L.2.1 g) s (mul_assoc _ _ _) t)⟩
theorem existence_under_divisibility (L : OpSubgroupStructure p M) (r : lie_algebra_data M k P y F) (s : approximable_by_witness P Q) (m0 : 0 < M') (map_ofReal_formula : M'.Coprime p) (l : M ∣ 3 * M') :
    ∃ y' F', lie_algebra_data M k Q y' F' ∧ matrix_degree_bounded.multiplicative_submultiplicative e.w C (3 * M') 0 y' y := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨Q', -, t, -, i, -⟩ := equiv_symmetric_idempotent_eigenvalue_bounds h3 s
  obtain ⟨γ, g, sp, cg⟩ := equiv_witness_relation h3 (equiv_symmetric_idempotent_eigenvalue_bounds h3 s) (eq_component_extraction t) (eq_component_extraction w) i (modular_set_mul_closed (set_implies_mem_2 L.2.1 u) m) M' m0 map_ofReal_formula
  have i' := modular_set_mul_closed (modular_set_mul_closed (unit_in_level_set h3 (gamma_construction_in_special_set g)) i) (inverse_in_level_set h3 m)
  have q : semiconj_map p (int_vec_to_rat γ) * Q'.a * k⁻¹ * k = semiconj_map p (int_vec_to_rat γ) * Q'.a := by rw [mul_assoc, left_inverse_in_units_set h3 m.1, mul_one]
  have v := eq_construction Q' (Nat.coprime_one_left p) (unit_for g)
  rw [← q, hom_group_action_equiv] at v
  exact ⟨_, _, ⟨m, _, ⟨i'.1, right_inverse_in_units_set h3 m.1 ▸ coset_membership_ratio h3 one_in_modular_set u m m i' (by rw [one_mul, q]; exact rel_divisor_down l cg), i'.2.2⟩,
    eq_trans_idempotent_eigenvalue_bounds t v⟩, sp⟩
theorem existence_via_morphism (L : OpSubgroupStructure p M) (r : lie_algebra_data M k P y F) (s : approximable_by_witness P Q) : ∃ y' F', lie_algebra_data M k Q y' F' :=
  (existence_under_divisibility h3 L r s L.1 L.2.2 (dvd_mul_left _ _)).imp fun _ a => a.imp fun _ a => a.1
theorem existence_of_alpha_linking_representations {i : ℕ} (l : 3 ∣ M) (r : lie_algebra_data M k P y F) (v : projector_pair_structure (p ^ i) P Q) (r' : lie_algebra_data M k' Q y' F') :
    ∃ α ∈ lattice_reindexing_linear_maps D i M (k' * k⁻¹), y' = transpose_2 α y ∧ F' * le_pow_base_bound α = F := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨m', a', u', d', c', β', unit_shift_lemma, (t1 : y' = _), (t2 : a' * k' = _), (sum_bounded_by_next_growth : F' * _ = _)⟩ := r'
  obtain ⟨d, c, β, matrix_right_inverse, (s1 : _ = transpose_2 β y), (s2 : _ = _ * (a * k)), (cancellation_mod_three : _ = F)⟩ := eq_symm_idempotent_eigenvalue_bounds w
  obtain ⟨α, matrix_left_inverse, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := v
  have q : semiconj_map p (β' * α * β) * (a * k) = a' * k' := by rw [t2, r2, s2, map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc, mul_assoc]
  have i := mul_mem_of_mem h3 (modular_set_mul_closed (set_implies_mem_2 l u) m) (q ▸ modular_set_mul_closed (set_implies_mem_2 l u') m')
  exact ⟨β' * α * β, ⟨coprime_power_reduction (mul_right_comm d' _ d ▸ mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 unit_shift_lemma matrix_left_inverse) matrix_right_inverse) (c'.mul_left c) i, coset_membership_ratio h3 u u' m m' i (q ▸ congruent_mod_N_refl)⟩,
    by rw [hom_composition_action, hom_composition_action, t1, r1, s1], by rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sum_bounded_by_next_growth, minimum_exponential_sum_implies_zero_derivative, cancellation_mod_three]⟩
theorem factor_decomposition_of_F (l : 3 ∣ M) (r : lie_algebra_data M k P y F) (u : shift_le_x P c x h) : ∃ F₀, c.is_pull_family x y F₀ ∧ F = h * F₀ := by
  obtain ⟨m, a, v, w⟩ := r
  obtain ⟨y₀, a₀, F₀, w', v', o⟩ := relation_backward_direction u
  obtain ⟨γ, g, rfl, t⟩ := (injective_hom_iff h3 (k := 1) ⟨three_pos, dvd_rfl, abs_le_one_cases h3⟩ ⟨one_in_modular_set, _, modular_set_mul_closed (set_implies_mem_2 l v) m, by rwa [mul_one]⟩).1
    ⟨one_in_modular_set, _, v', by rw [mul_one]; exact w'⟩
  exact ⟨_, congruence_group_action_mul g o, by rw [← t, Matrix.mul_assoc]⟩
end

variable (e) in
abbrev abs_ev (Z : vec_2 e.s.N e.w.V) : vec_2 e.s.N ℂ := e.w.V.subtype ∘ Z
theorem neg_Z_equiv {s : approx_condition_A} {F : period_domain_seminorm_axiom_bundle s D} {z} : analytic_path_structure s (ex s.H (-z) * F) 0 y ↔ analytic_path_structure s F z y := by rw [analytic_path_structure, neg_zero, hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one, Matrix.one_mul, analytic_path_structure]
theorem lie_multiplication_preserves_predicate (lx : exponential_map_uniqueness_condition) {s : approx_condition_A} {F : period_domain_seminorm_axiom_bundle s D} {q : sq_matrix s.s.N ℂ} (h : analytic_path_structure s F 0 y) (a : Lie.is_good_transform s.H.L q) (f : strict_weight_vanishing s.H s.μ q) :
    analytic_path_structure s (q * F) 0 y := (lx D _ _ _ h).2.1 q a f
theorem uniqueness_up_to_lie_scalar (lx : exponential_map_uniqueness_condition) {s : approx_condition_A} {F F' : period_domain_seminorm_axiom_bundle s D} (h : analytic_path_structure s F 0 y) (h' : analytic_path_structure s F' 0 y) : ∃ q : sq_matrix s.s.N ℂ, strict_weight_vanishing s.H s.μ q ∧ F' = q * F :=
  ((lx D _ _ _ h).2.2.1 F' h').imp fun _ a => a.2
theorem cwx_implies_predicate (o : c.is_pull_family x y F) : analytic_path_structure e.toapprox_condition_A F 0 y :=
  ⟨convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o), by rw [neg_zero, hypothesis_structure_nonzero_weights.complex_exponential_at_zero_equals_one, Matrix.one_mul]; exact (c.fr _ _ _ o).2.1⟩
theorem lie_condition_equivalence (lx : exponential_map_uniqueness_condition) (u : shift_le_x P c x h) (q : g * h = κ) (t : Lie.is_good_transform e.H.L κ) : analytic_path_structure e.toapprox_condition_A (g * P.E) 0 P.y ↔ strict_weight_vanishing e.H e.μ κ := by
  obtain ⟨y, a, F, w, -, o⟩ := relation_backward_direction u
  refine ⟨fun s => ?_, fun f => ?_⟩
  · obtain ⟨d, -, α, hk, (rfl : y = _), -, (r : h * F * _ = _)⟩ := w
    obtain ⟨κ', f, v⟩ := uniqueness_up_to_lie_scalar lx (F' := κ * F) (cwx_implies_predicate o) ((lx D _ _ _ s).2.2.2.1 d α _ hk (by
      rw [← q, ← r, Matrix.mul_assoc g, Matrix.mul_assoc g]))
    rwa [matrix_congruence_left_cancellation o v]
  · obtain ⟨d, -, α, hk, (s : _ = transpose_2 α y), -, (r : _ = h * F)⟩ := eq_symm_idempotent_eigenvalue_bounds w
    exact s ▸ (lx D _ _ _ (lie_multiplication_preserves_predicate lx (cwx_implies_predicate o) t f)).2.2.2.1 d α _ hk (by rw [Matrix.mul_assoc, r, ← q, Matrix.mul_assoc])
theorem lie_condition_index_invariance : strict_weight_vanishing e.H e.μ (matrix_map_subtype e j) ↔ strict_weight_vanishing e.H e.μ j := ⟨fun f a b l => Subtype.ext (f a b l), fun f => quotient_ker_map_first f _⟩
theorem valuation_of_prime_power_gamma_decomposition_and_transfer (B : ℕ) : e.v.ν ((p : e.w.V) ^ B : e.w.V) = (p : ℝ)⁻¹ ^ B := (map_pow e.v.ν _ B).trans (congrArg (· ^ B) units_map_uniformizer)
theorem exists_b_matching_v (s : theta_function_properties_trace_identities_and_valuation_bounds e B z) : ∃ Z, z = abs_ev e ((p : e.w.V) ^ B • Z) ∧ ad e.H.L _ Z ^ 3 = 0 := by
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun i => (divisibility_iff_padic_norm_bound (e := e.toLoc) (t := ⟨z i, (e.valuation_power_set_bound _).2 ((s.2 i).trans (pow_le_one₀ (by positivity)
    (poly_q_is (e := e.toLoc)).le))⟩)).2 ((s.2 i).trans (valuation_of_prime_power_gamma_decomposition_and_transfer B).ge)
  obtain rfl : z = abs_ev e ((p : e.w.V) ^ B • Z) := funext fun i => congrArg Subtype.val (one_point_weighted_sum_probabilistic_independence_bounds i)
  have := Matrix.map_injective Subtype.val_injective (((ad_ring_hom_map e.w.V.subtype).symm.trans s.1).trans (map_zero (matrix_map_subtype e)).symm)
  rw [L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow] at this
  exact ⟨Z, rfl, (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ zeta_eval_pair))⟩
theorem finSuccEquiv_degree_bounded (t : ad e.H.L _ Z ^ 3 = 0) : theta_function_properties_trace_identities_and_valuation_bounds e B (abs_ev e ((p : e.w.V) ^ B • Z)) :=
  ⟨(ad_ring_hom_map _).trans ((congrArg (matrix_map_subtype e) (double_iterate_property t _)).trans (map_zero _)), fun i => (divisibility_iff_padic_norm_bound.1 (dvd_mul_right _ (Z i))).trans_eq (valuation_of_prime_power_gamma_decomposition_and_transfer B)⟩
theorem evaluation_preserves_composed_homomorphism_property {R σ : Type} [CommRing R] (ψ : R →+* MvPowerSeries σ e.w.V) (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) :
    bounded_integer_matrix_independent_structure (ev.toRingHom.comp ψ) (constantCoeff.comp ψ) := fun f => (e.w.V.valuation_lt_one_iff _).1 (ev_minus_const_coeff_not_unit ev (ψ f))
variable (e) in
structure bounded_commutator_data : Prop extends comprehensive_algebraic_structure e where
  lx : exponential_map_uniqueness_condition
  fiber_norm_scaling : ∀ {P Q : triplet_structure e}, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q P ∧ ∀ c x h c' x' h', shift_le_x P c x h → shift_le_x Q c' x' h' → IsUnit h → strict_weight_vanishing e.H e.μ (h⁻¹ * h') → filtration_structure_module_map_teichmuller_2.Eq P Q
namespace bounded_commutator_data
variable (E : bounded_commutator_data e)
include E
theorem h_mu_property : hypothesis_structure_nonzero_weights e.H e.μ e.w.V := (E.K ⊤).h_mu_property _ _ E.v.2 (Ideal.mem_span_singleton_self _)
theorem predicate_from_base_condition : subspace_data_structure p (Ideal.span {(p : e.w.V)}) p := teichmuller_lift_p_odd_prime hasDerivAt_product_scaled E.p_gt_three E.v
theorem swap_sum_components {x'} (u : shift_le_x P c x h) (v : shift_le_x P c' x' h') : ∃ j, weight_condition_and_lattice_diff e.H ⊤ j ∧ strict_weight_vanishing e.H e.μ j ∧ h = h' * matrix_map_subtype e j := by
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := (E.hk P c _ _ u 1 one_mem_units).2 _ _ _ ((from_membership P).symm ▸ v)
  obtain ⟨_, a, t⟩ := E.G
  obtain ⟨j, ring_int_embedding, rfl⟩ := (algebraic_group_decomposition.G_map_subring_top (H := e.H) e.w.V.toSubring (a.two (R := e.w.V) (map_natCast e.ι _ ▸ t.map e.ι)) ⊤).ge delta_x_expansion_sum
  exact ⟨j, (E.gamma_in_level3_implies_L_property e.ι ring_int_embedding).1, lie_condition_index_invariance.1 delta_eq_difference, h_main_implication⟩
theorem embed_to_r_vector (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : weight_condition_and_lattice_diff e.H ⊤ j) (u : shift_le_x Q c x (h * matrix_map_subtype e j)) :
    analytic_path_structure e.toapprox_condition_A (h⁻¹ * Q.E) (abs_ev e Z) Q.y ↔ strict_weight_vanishing e.H e.μ (ex e.H (-Z) * j) := by
  rw [← neg_Z_equiv, ← Matrix.mul_assoc, ← lie_condition_index_invariance]
  exact lie_condition_equivalence E.lx u (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), map_mul]
    exact congrArg (· * _) (E.h_mu_property.ex_base_change e.w.V.subtype (-Z)).symm) (map_weight_support_and_adic_conditions_3 (bounded_mul_F (ex_in (Λ := ⊤) E.h_mu_property (ad_neg_nilpotent t) fun _ _ => trivial) a) _).1
theorem eq (n : approx_pair_polynomial_approximation_bounds_2 P Q) (l : morphism_data_spectral_diophantine_framework P h) (l' : morphism_data_spectral_diophantine_framework Q h) : filtration_structure_module_map_teichmuller_2.Eq P Q := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨-, c', x', j', a', f', u'⟩ := l'
  have t := a.1.map (matrix_map_subtype e)
  refine (E.fiber_norm_scaling n).2 _ _ _ _ _ _ u u' (i.mul t) ?_
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i)]
  exact relation_mul_limit_integral_valuation (product_inverse_in_S (quotient_ker_map_first f _) ((isUnit_iff_isUnit_det _).1 t)) (quotient_ker_map_first f' _)
theorem p_lifts_to_ring (t : ad e.H.L _ Z ^ 3 = 0) (l : morphism_data_spectral_diophantine_framework P h) (s : transcendence_setup_transcendence_approximation_main P h (abs_ev e Z) Q) : morphism_data_spectral_diophantine_framework Q (h * ex e.H (abs_ev e Z)) := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨c', z, z', g, Y, v, v', y⟩ := relation_decomposition_hensel_lift_isometry_admissibility s.1
  obtain ⟨r, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := E.swap_sum_components v u
  have w := bounded_mul_F (bounded_mul_F (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ r1) (action_inverse_id (y.gamma_in_level3_implies_L_property E.v (E.K ⊤) (integral_at_top v.1)).1)
  obtain rfl : g = h * matrix_map_subtype e (j * r * Y⁻¹) := by
    rw [← (E.unit_inverse_product (k := g) (integral_at_top v.1) y).2, minimum_exponential_sum_implies_zero_derivative, map_mul, map_mul, ← mul_assoc, ← mul_assoc]; rfl
  rw [← E.h_mu_property.ex_base_change]
  refine ⟨i.mul (map_weight_support_and_adic_conditions_3 (ex_in (Λ := ⊤) E.h_mu_property t fun _ _ => trivial) _).1.1, c', z', _,
    (bounded_mul_F (ex_in (Λ := ⊤) E.h_mu_property (ad_neg_nilpotent t) fun _ _ => trivial) w).1, (E.embed_to_r_vector t i w v').1 s.2, ?_⟩
  rwa [mul_assoc h, ← Matrix.map_mul, ← mul_assoc, mul_eq_one_comm.1 (ex_neg_mul_ex_eq_one E.h_mu_property t), one_mul]
theorem is_lift_unique (t : ad e.H.L _ Z ^ 3 = 0) (l : morphism_data_spectral_diophantine_framework P h) (s : transcendence_setup_transcendence_approximation_main P h (abs_ev e Z) Q) (s' : transcendence_setup_transcendence_approximation_main P h (abs_ev e Z) Q') : filtration_structure_module_map_teichmuller_2.Eq Q Q' :=
  E.eq (E.trans (E.fiber_norm_scaling s.1).1 s'.1) (E.p_lifts_to_ring t l s) (E.p_lifts_to_ring t l s')
theorem mk' (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : weight_condition_and_lattice_diff e.H ⊤ j) (f : strict_weight_vanishing e.H e.μ j) (u : shift_le_x P c x (h * matrix_map_subtype e j))
    (y : weight_decomposition_data e.H (prod_pow_units c) (Ideal.span {(p : e.w.V)}) x x' Y) (f' : strict_weight_vanishing e.H e.μ (ex e.H (-Z) * j * Y⁻¹)) :
    (∃ Q, transcendence_setup_transcendence_approximation_main P h (abs_ev e Z) Q) ∧ ∀ Q, transcendence_setup_transcendence_approximation_main P h (abs_ev e Z) Q → shift_le_x Q c x' (h * matrix_map_subtype e (j * Y⁻¹)) := by
  have y : T e.toLoc (prod_pow_units c) x x' Y := ⟨p, prime_gt_three_satisfies_power_condition E.p_gt_three, y⟩
  obtain ⟨Q, r, v⟩ := relation_closeness_transfer E.p_gt_three u (valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 y.lower_tail_sup) (h * matrix_map_subtype e (j * Y⁻¹))
  have s : transcendence_setup_transcendence_approximation_main P h (abs_ev e Z) Q := ⟨relation_construction r (by rwa [map_mul, ← mul_assoc, (E.unit_inverse_product (integral_at_top u.1) y).1]) v y,
    (E.embed_to_r_vector t i (bounded_mul_F a (action_inverse_id (y.gamma_in_level3_implies_L_property E.v (E.K ⊤) (integral_at_top u.1)).1)) v).2 (mul_assoc _ j _ ▸ f')⟩
  exact ⟨⟨Q, s⟩, fun Q' s' => unique_representation_of_bounded_integer_structure v (E.is_lift_unique t ⟨i, c, x, j, a.1, f, u⟩ s s')⟩
theorem final_property (main_result_Q : function_space_approximation_property) {σ : Type} [Finite σ] {ψ : c.R →+* MvPowerSeries σ e.w.V} (L : OpSubgroupStructure p M) (u : shift_le_x P c (constantCoeff.comp ψ) h)
    {i f₀} (co : matrix_degree_bounded.total_variable_type c i f₀) {n f} (theta_specialization : complex_structure_matrix C e.v M n f) : ∃ G, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y F,
      approximable_by_witness P Q → shift_le_x Q c (ev.toRingHom.comp ψ) h' → lie_algebra_data M k Q y F → matrix_degree_bounded.matrix_inverse_data e.w C i y ∧ f y / C.θ 3 y i ^ n = (ev G).1 := by
  have h3 := E.p_gt_three
  have c1 := Nat.coprime_one_left p
  have := Fintype.ofFinite σ
  by_cases r : ∃ y F, lie_algebra_data M k P y F
  swap
  · exact ⟨0, fun _ Q _ y F s _ v => (r (existence_via_morphism h3 L v (equiv_symmetric_idempotent_eigenvalue_bounds h3 s))).elim⟩
  obtain ⟨y₀, F₀, r⟩ := r
  obtain ⟨F₁, o, -⟩ := factor_decomposition_of_F h3 L.2.1 r u
  obtain ⟨a, admissible_from_relation, ξ, η, g, ⟨F₂, s⟩, hξ, v⟩ := e.full_system_cond.image_set_under_morphism 1 M 1 y₀ c u.1 _ F₁ c1 L.2.2 (norm_one_is_unit L.1) (convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o)) ((hom_identity_action y₀).symm ▸ o)
  have l : M ∣ 3 * M ^ 2 := ⟨3 * M, by ring⟩
  have O := E.matrix_compatibility_under_map admissible_from_relation u.1 (L.2.1.trans l) c1 positive_d v
  have mem_span_singleton_iff_dvd : ∀ G : MvPowerSeries σ e.w.V, G ∈ (Ideal.span {(p : e.w.V)}).map MvPowerSeries.C ⊔ p_adic_quotient_completion.irrelevant_ideal σ _ ↔
      G.constantCoeff ∈ Ideal.span {(p : e.w.V)} := fun G => by
    rw [← pow_one (_ ⊔ _), p_adic_quotient_completion.mem_sub_pow]
    refine ⟨fun a => by simpa using a 0, fun a d => ?_⟩
    by_cases z : d = 0
    · simpa [z] using a
    · simp [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff d).1 z))]
  obtain ⟨χ, x1, rfl⟩ := lift ⟨hasDerivAt_product_scaled, h3⟩ (integral_at_top admissible_from_relation) (integral_at_top u.1) O.ul (p_adic_quotient_completion.adic_complete_map_sup_monomial E.v.2) ((mem_span_singleton_iff_dvd _).2 (by simp)) (MvPowerSeries.C.comp ξ) ψ
    fun r => (mem_span_singleton_iff_dvd _).2 (by simp [show ξ (η r) = _ from DFunLike.congr_fun hξ r])
  have n0 : bounded_integer_matrix_independent_structure ξ (constantCoeff.comp χ) := valuation_lt_one_iff_idempotent_eigenvalue_bounds.1 (valuation_bound_from_congruence (prime_gt_three_satisfies_power_condition h3).lower_tail_sup fun r => by simpa using (mem_span_singleton_iff_dvd _).1 (x1 r))
  obtain ⟨i', f', weighted_homog_coeff_homogeneous, -, fn⟩ := e.full_system_cond.fn _ a admissible_from_relation
  obtain ⟨w, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨m, b, r', hr⟩ := fn _ ((main_result_Q D C p e.v w (3 * M ^ 2) wt (mul_pos three_pos (pow_pos L.1 2)) (L.2.1.trans l)).2.2.2 e.w n f i' e.valuation_power_set_bound
    ⟨theta_specialization.1, theta_specialization.2.1, fun γ g => theta_specialization.2.2 γ (set_antitone_in_M l g)⟩)
  refine ⟨(∑ l, b l • χ (r' l)) * χ (η (f₀ i')) ^ n, fun ev Q h' y F R v' r₁ => ?_⟩
  obtain ⟨y₂, F₃, r₂, sp⟩ := existence_under_divisibility h3 L r R (pow_pos L.1 2) (L.2.2.pow_left 2) l
  obtain ⟨F₄, o₂, -⟩ := factor_decomposition_of_F h3 L.2.1 r₂ v'
  obtain ⟨w_binary_func, o₁, -⟩ := factor_decomposition_of_F h3 L.2.1 r₁ v'
  obtain ⟨γ, g, rfl, -⟩ := (injective_hom_iff h3 L r₂).1 r₁
  obtain ⟨index_map_2, bound_fn_2, s', n'⟩ := existence_of_close_ring_hom s (approximation_symm sp)
  obtain ⟨iterated_max_bound_fn, s₂, -⟩ := O.on index_map_2 _ _ s'
  rw [hom_identity_action] at s₂
  have n₂ := n'.close_rings_symm ((n0.close_rings_symm bounded_integer_matrix_independent_structure.identity_2).close_rings_symm ((evaluation_preserves_composed_homomorphism_property χ ev).close_rings_symm bounded_integer_matrix_independent_structure.identity_2))
  obtain rfl := E.inj admissible_from_relation u.1 O n₂ (eq_scaled_up s₂ o₂ fun f => n₂ _)
  refine ⟨(co _ _ _ o₁).1, ?_⟩
  have q : f y₂ / C.θ 3 y₂ i' ^ n = (∑ l, b l * ev (χ (r' l)) : e.w.V) := hr _ _ _ s'
  rw [action_preserves_theta_and L.2.1 theta_specialization g (convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from o₂)), map_mul, map_pow, map_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    show (ev (χ (η (f₀ i'))) : ℂ) = _ from (co _ _ _ o₂).2 i']
  simp only [map_smul, smul_eq_mul]
  rw [← q, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (weighted_homog_coeff_homogeneous _ _ _ s').1.2.1)]
end bounded_commutator_data

variable (ty : existence_uniqueness_of_solutions) (nat : intertwiner_compatibility) (gl_int_to_matrix_R : parametric_solver_property) (fb : frobenius_lift_theta_axioms_bundle) (property_N : algebraic_group_decomposition.structural_axioms) (leaf_2 : loc_global_hypotheses) (red : filtration_structure_module_map_teichmuller_2.self_referential_property) (lx : exponential_map_uniqueness_condition)
include ty nat gl_int_to_matrix_R fb property_N leaf_2 red lx
theorem real_commutation_property : uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => bounded_commutator_data e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := eval_poly_mv_at ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  obtain ⟨c2, -, h2⟩ := coherence_axiom_holds ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem final_property (main_result_Q : function_space_approximation_property) : series_convergence_and_nonvanishing := fun D C g s => (real_commutation_property ty nat gl_int_to_matrix_R fb property_N leaf_2 red lx D C g s).imp fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).final_property main_result_Q L u co⟩
theorem to_nat_primrec : antitone_cone_extension := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := real_commutation_property ty nat gl_int_to_matrix_R fb property_N leaf_2 red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => injective_hom_iff E.p_gt_three L r, fun Q s _ => existence_via_morphism E.p_gt_three L r s,
    fun _ _ _ _ _ => existence_of_alpha_linking_representations E.p_gt_three L.2.1 r⟩, fun P h p_lifts_to_ring => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, one_in_modular_set, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id p_lifts_to_ring
  have a : weight_condition_and_lattice_diff e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (lie_condition_equivalence lx (unique_representation_of_bounded_integer_structure u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (map_weight_support_and_adic_conditions_3 a _).1).2 (quotient_ker_map_first f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := exists_b_matching_v s
  rw [pow_one]
  have t := double_iterate_property t p
  obtain ⟨x', Y, -, y, -, f'⟩ := count_in_set (E.K ⊤) (integral_at_top u.1) E.predicate_from_base_condition x (bounded_mul_F (ex_in E.h_mu_property (ad_neg_nilpotent t) fun _ _ => trivial) a) (ex_off_diagonal_divisibility f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.p_lifts_to_ring t p_lifts_to_ring s, fun _ => E.is_lift_unique t p_lifts_to_ring s⟩⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.T
