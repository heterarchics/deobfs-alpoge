import Proofs.central_unit_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.A
open Matrix Filter Topology IsUltrametricDist almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module
open NormedSpace (exp)
open E (theta_linear_map submodule_extension_structure approx_pair_polynomial_approximation_bounds_2)
open lie_adjugation_intertwining (is_symplectic_form local_unipotent_approximation)
open E.mod_three_cancellation_stabilizer (beta_characterization_via_ring_hom)
variable {l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {π π' : sq_matrix D.n ℚ}

theorem approximate_diagonalization_unit_approximation_norm_bounds (r : projection_pair_data D.L π π') (mk : integral_extension_automorphism D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {y : vec_2 D.n ℝ} (hy : y ∈ D.X)
    (ny : ad D.L ℝ y * le_pow_base_bound ℝ π = le_pow_base_bound ℝ π * ad D.L ℝ y) {s s' : sq_matrix D.n ℚ_[l]} (i : s * s' = 1)
    (as : theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') s) {a : vec_2 D.n ℚ_[l]} (admissible_from_relation : a ∈ LinearMap.range (le_pow_base_bound ℚ_[l] π).mulVecLin) (le_add_dup : ‖a‖ ≤ 1)
    (h : ∀ b ∈ LinearMap.range (le_pow_base_bound ℚ_[l] π).mulVecLin, (ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) ∧
      (ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧ ∀ b' ∈ LinearMap.range (le_pow_base_bound ℚ_[l] π).mulVecLin, ad D.L ℚ_[l] a *ᵥ b' = 0 →
        ad D.L ℚ_[l] b *ᵥ b' = 0)) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ submodule_extension_structure D l M, ∃ (j : ℕ) (v v' w : sq_matrix D.n ℚ_[l]), 0 < j ∧ v * v' = 1 ∧ theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') v ∧ ‖v - 1‖ < ε ∧
      theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧ le_pow_base_bound ℚ_[l] τ = v * s ^ j * v' * w := by
  have nat_literal_bound := r.map ℚ_[l]
  obtain ⟨b, bound_iterated, dec⟩ := bounded_preimage_under_nilpotent_map (nat_literal_bound.p_adic_span_submodule a admissible_from_relation) fun x m => (h x m).1
  have coefficient_true_branch : ∀ (K : Type) [Field K] (P P' : sq_matrix D.n K), projection_pair_data D.L P P' → (transpose_relation D.L K).det ≠ 0 → ∀ x,
      ad D.L K ((P + P' * (1 - P)) *ᵥ x) * P = P * ad D.L K ((P + P' * (1 - P)) *ᵥ x) := fun K _ P P' r u x => by
    rw [add_mulVec, ← mulVec_mulVec, ad_additive_adjoint_structure_constants, add_mul, mul_add, r.sub, (r.implies_E u _).1, (r.implies_E u _).2]
  let V : Submodule ℝ (vec_2 D.n ℝ) := (topologically_generates (le_pow_base_bound ℝ π) 0).toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = π + π' * (1 - π) := ⟨_, rfl⟩
  have h_grid_option : le_pow_base_bound ℝ Θ = le_pow_base_bound ℝ π + le_pow_base_bound ℝ π' * (1 - le_pow_base_bound ℝ π) := by rw [hΘ, map_add, map_mul, map_sub, map_one]
  have ty : le_pow_base_bound ℝ Θ *ᵥ y = y := by
    rw [h_grid_option, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, (r.map ℝ).ad_projection _ ((r.map ℝ).multiplicative_action_instance ny), add_sub_cancel]
  have matrix_right_inverse : Continuous fun t : vec_2 D.n ℝ => le_pow_base_bound ℝ Θ *ᵥ t := continuous_const.matrix_mulVec continuous_id
  have kappa_injective := (matrix_right_inverse.subtype_mk (p := (· ∈ V)) fun t => ⟨h_grid_option ▸ coefficient_true_branch ℝ _ _ (r.map ℝ) (M_nonsingular D.mem) t, mul_zero _⟩).tendsto' y
    ⟨y, ny, mul_zero _⟩ (Subtype.ext ty)
  have matrix_left_inverse : Tendsto (fun t => ‖le_pow_base_bound ℚ_[l] π *ᵥ t - a‖) (𝓝 a) (𝓝 0) :=
    ((continuous_const.matrix_mulVec continuous_id).sub continuous_const).norm.tendsto' a 0
      (norm_eq_zero.2 (sub_eq_zero.2 (nat_literal_bound.lift_zero_mem.1 admissible_from_relation)))
  obtain ⟨t, ⟨⟨x, -, hx, iterate_99, commutator_defect_with_ab⟩, pd⟩, d1, d2⟩ := option_degree_weight ((kappa_injective.eventually (local_adjoint_action_vanishing (V := V) hy (fun x a z b => by
      show ad D.L ℝ (ad D.L ℝ x *ᵥ z) ∈ topologically_generates _ _
      rw [ad_antisymmetry_lie_algebra_adjoint_properties]; exact sub_mem ((topologically_generates (le_pow_base_bound ℝ π) 0).mul_mem' a b) ((topologically_generates (le_pow_base_bound ℝ π) 0).mul_mem' b a)) _ univ_mem)).and
      ((matrix_right_inverse.tendsto' y y ty).eventually (neg_identity_times_scalar_posdef_near (connectedComponentIn_subset _ _ hy))))
    (((matrix_left_inverse.const_mul (b ^ 4)).eventually (gt_mem_nhds ((mul_zero _).trans_lt (pow_pos (height_zero_real (l := l)) 3)))).and
      ((matrix_left_inverse.const_mul b).eventually (gt_mem_nhds ((mul_zero _).trans_lt e))))
  simp only [coercion_matrix_vec_compat] at commutator_defect_with_ab pd
  obtain ⟨v, ⟨boolean_component_weight, ev⟩, dvd_map⟩ := exists_close_unit_approximation admissible_from_relation ⟨_, rfl⟩ nat_literal_bound.p_adic_span_submodule bound_iterated le_add_dup (fun x m z m' => ((h x m.1).2 m.2).2 z m'.1 m'.2) dec d1.le
  obtain ⟨v', inv_apply_2, -⟩ := unit_has_bounded_inverse boolean_component_weight
  have volume_bound_measure := ad_transfer_to_pi_pi_prime boolean_component_weight fun x m => nat_literal_bound.low_map_injective (nat_literal_bound.lift_zero_mem.1 m)
  have i_component_plus := mul_eq_one_comm.1 inv_apply_2
  have twisted_coeval_term := hΘ ▸ coefficient_true_branch ℚ _ _ r (M_nonsingular D.mem) t
  have val_D_L : ∀ z, le_pow_base_bound ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => ((Θ *ᵥ t) i : ℚ_[l])) *ᵥ z = 0 →
      ∃ u ∈ LinearMap.range (le_pow_base_bound ℚ_[l] π).mulVecLin ⊓ proj_second_component D.L a, v *ᵥ u = z := fun z m hz => ev.ge ⟨nat_literal_bound.lift_zero_mem.2 m, by
    rwa [← nat_literal_bound.act' (by rw [← coercion_adjoint_compat, ← map_mul, twisted_coeval_term, map_mul]) m, coercion_matrix_vec_compat, mulVec_mulVec, hΘ, mul_add, ← mul_assoc, r.o, zero_mul, add_zero,
      r.id, ← coercion_matrix_vec_compat] at hz⟩
  obtain ⟨τ, h_tau_in_insert, j, w, ring_int_embedding, alpha_mul_w_zero, downward_map, h_ring_witness⟩ := p_adic_approximation_with_power r mk M0 c hx twisted_coeval_term iterate_99.1 commutator_defect_with_ab pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', ← mul_assoc v', i_component_plus, one_mul, mul_assoc, ← mul_assoc s, i, one_mul, inv_apply_2])
    ((volume_bound_measure.mul as).mul (volume_bound_measure.action_preserves_membership inv_apply_2)) (fun z m hz => by
      obtain ⟨u, mu, rfl⟩ := val_D_L z m hz
      refine ⟨by rw [mulVec_mulVec, mul_assoc, i_component_plus, mul_one, ← mulVec_mulVec, ((h u mu.1).2 mu.2).1], fun z' m' hz' => ?_⟩
      obtain ⟨u', mu', rfl⟩ := val_D_L z' m' hz'
      rw [← boolean_component_weight.1.commutator_x, ((h u mu.1).2 mu.2).2 u' mu'.1 mu'.2, mulVec_zero]) e
  exact ⟨τ, h_tau_in_insert, j, v, v', w, ring_int_embedding, inv_apply_2, volume_bound_measure, dvd_map.trans_lt d2, alpha_mul_w_zero, downward_map, by rw [h_ring_witness, conjugate_power_identity_adic_approximation_submonoids inv_apply_2 i_component_plus]⟩

omit [Fact l.Prime] in
theorem span_fixed_points_iff {K : Type} [Field K] [CharZero K] {U : nat_le_mul_class D.n} (h : ∀ x, x ∈ U ↔ π *ᵥ x = x) {z : vec_2 D.n K} :
    z ∈ Submodule.span K ((fun (x : vec_2 D.n ℚ) i => (x i : K)) '' (U : Set _)) ↔ le_pow_base_bound K π *ᵥ z = z :=
  ⟨fun m => (Submodule.span_le (p := LinearMap.eqLocus (le_pow_base_bound K π).mulVecLin LinearMap.id)).2 (by
    rintro _ ⟨x, m, rfl⟩; exact (coercion_matrix_vec_compat π x).trans (by rw [(h x).1 m]; rfl)) m,
    fun e => span_rational_characterization.2 fun φ => (h _).2 (by rw [← linear_map_commutes_with_matrix_vec_unit_approximation_norm_bounds, e])⟩

omit [Fact l.Prime] in
theorem property_derivation_unit_approximation_norm_bounds (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (extract_witness_from_existential_bounded_field_degree_framework : adjoint_span_condition) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) : local_unipotent_approximation := by
  intro D U y l _ M Z₀ ht M0 c mZ h_epsilon_zero ε₀ e₀
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨π, π', r, mU, floor_scaled_decay⟩ := exists_pi_pi_prime_for_U le_H_plus_one_times_pi field_descent_valuation_3 ht
  have nat_literal_bound := r.map ℚ_[l]
  have ny := (r.map ℝ).top_divides_y0 (M_nonsingular D.mem) (y := y) fun x => (span_fixed_points_iff mU).1 (ad_real_span_closure ht.1.2.2 _ ((span_fixed_points_iff mU).2 ((r.map ℝ).pp x)))
  obtain ⟨C, hC⟩ : ∃ C : Submonoid (sq_matrix D.n ℚ_[l]), ∀ g, g ∈ C ↔
      g ∈ closure (lifting_with_ring_hom D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') (pair_well_formed l D M) : Set (sq_matrix D.n ℚ_[l])) :=
    ⟨(lifting_with_ring_hom D.L _ _ (pair_well_formed l D M)).topologicalClosure, fun _ => Iff.rfl⟩
  obtain ⟨ε, e, e1, main_assembly_step⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := approximation_density_of_fixed_points (l := l) r M0 fun x m => extract_witness_from_existential_bounded_field_degree_framework D U y π π' ht r mU floor_scaled_decay x ((mU x).2 m)
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 (Metric.mem_closure_iff.2 fun ε' e' => ?_)⟩
    obtain ⟨g', ⟨_, ⟨γ, m, rfl⟩, k⟩, d'⟩ := H g a (d.le.trans (min_le_left _ _)) ε' e'
    exact ⟨g', ⟨_, ⟨_, integral_matrix_maps_to_congruence_group p0 m, (E.mod_three_cancellation_stabilizer.int_matrix_map_naturality γ).symm⟩, k⟩, by rwa [dist_comm, dist_eq_norm]⟩
  have h_morphism_2 : ∀ g g', theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') g → ‖g - 1‖ < ε → g * g' = 1 → g' ∈ C := fun g g' a d i => by
    obtain ⟨_, i', -, n'⟩ := unit_near_one_has_bounded_inverse (d.trans_le e1)
    rw [← left_inv_eq_right_inv (mul_eq_one_comm.1 i) i'] at n'
    refine main_assembly_step g' (a.action_preserves_membership i) ?_
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (fiber_norm_scaling n' _).trans_lt d
  have main : ∀ Z, le_pow_base_bound ℚ_[l] π *ᵥ Z = Z → IsNilpotent (ad D.L ℚ_[l] Z) → IsNilpotent.exp (ad D.L ℚ_[l] Z) ∈ C := fun Z mZ nil => by
    obtain ⟨h, li, t, one_point_weighted_sum_probabilistic_independence_bounds⟩ := degree_filter_bound D.mem nat_literal_bound mZ nil
    obtain ⟨a, admissible_from_relation, ha⟩ := surjective_element_annihilation nat_literal_bound.p_adic_span_submodule (fun y m k => vanishing_by_trace_condition (M_nonsingular D.mem) fun x => by
      rw [← nat_literal_bound.lift_zero_mem.1 m, ← nat_literal_bound.fixed_subfield_def, dot_product_symmetry]; exact k _ ⟨_, rfl⟩) (h := le_pow_base_bound ℚ_[l] π *ᵥ h) ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := (reversed_projection (l := l) ‖a‖ one_pos).exists
    have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k p_adic_prime_nonzero
    have conditional_select : ∀ (j : ℕ) b, le_pow_base_bound ℚ_[l] π *ᵥ b = b → ad D.L ℚ_[l] (le_pow_base_bound ℚ_[l] π *ᵥ h) ^ j *ᵥ b = ad D.L ℚ_[l] h ^ j *ᵥ b := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro b m; rw [pow_succ, pow_succ, ← mulVec_mulVec, ← mulVec_mulVec, nat_literal_bound.act' li.1 m, ih _ (nat_literal_bound.commutator_x li.1 m)]
    have property_N : ∀ (s : sq_matrix D.n ℚ_[l]) (u : ℚ_[l]), parabolic_automorphism_structure D.L s → (∀ k, ∀ w ∈ p_adic_condition (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        theta_series_lie_algebra D.L (le_pow_base_bound ℚ_[l] π) (le_pow_base_bound ℚ_[l] π') s := fun s u as hs => ⟨as, matrix_equal_on_full_eigenspace_decomposition t fun k w m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hs k w m, mulVec_smul]
      exact hs k _ (mem_wt_iff_eigenvalue.2 (by rw [mulVec_mulVec, li.1, ← mulVec_mulVec, mem_wt_iff_eigenvalue.1 m, mulVec_smul])), ext_iff_mulVec.2 fun x => by
      rw [← mulVec_mulVec, hs 0 _ (mem_wt_iff_eigenvalue.2 (by rw [mulVec_mulVec, li.2]; simp)), zpow_zero, one_smul]⟩
    obtain ⟨s, as, hs⟩ := exists_diagonalizing_element_for_lie_element t (p_adic_prime_nonzero (l := l))
    obtain ⟨s', mem_A_j_sub_mem_A_j, hs'⟩ := exists_diagonalizing_element_for_lie_element t (inv_ne_zero (p_adic_prime_nonzero (l := l)))
    have i : s * s' = 1 := matrix_equal_on_full_eigenspace_decomposition t fun k w m => by
      rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ p_adic_prime_nonzero, _root_.one_zpow,
        one_smul, one_mulVec]
    have nat_poly_bound_growth_bound_predicates : ∀ (s s' : sq_matrix D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → parabolic_automorphism_structure D.L s → (∀ k, ∀ w ∈ p_adic_condition (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
        ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
      obtain ⟨τ, m, j, v, v', w, ring_int_embedding, inv_apply_2, volume_bound_measure, dvd_map, alpha_mul_w_zero, downward_map, e2⟩ := approximate_diagonalization_unit_approximation_norm_bounds r (R.level3_element_fixes_z gamma_existence_2 choice_q_H_pi_bound _) M0 c ht.1.1 ny i (property_N s u as hs)
        (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) admissible_from_relation) (by rw [norm_smul, norm_pow]; exact hk.le) (fun b graded_alg_hom_iterated => by
          simp only [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_eq_zero_iff_right t0]
          refine ⟨(ha b graded_alg_hom_iterated).1, fun z => ⟨?_, ((ha b graded_alg_hom_iterated).2 z).2⟩⟩
          obtain ⟨j, hj⟩ := ((ha b graded_alg_hom_iterated).2 z).1
          rw [hs 0 b (kernel_chain_stabilizes_at_zero t j (conditional_select j b (nat_literal_bound.lift_zero_mem.1 graded_alg_hom_iterated) ▸ hj)), zpow_zero, one_smul]) e
      obtain ⟨w', semiconj_submodule, -⟩ := unit_near_one_has_bounded_inverse (downward_map.trans_le e1)
      have := C.mul_mem (h_morphism_2 v v' volume_bound_measure dvd_map inv_apply_2) (C.mul_mem (C.mul_mem ((hC _).2 (subset_closure ⟨_, ⟨τ, m, rfl⟩,
        e2 ▸ ((volume_bound_measure.mul ((property_N s u as hs).pow j)).mul (volume_bound_measure.action_preserves_membership inv_apply_2)).mul alpha_mul_w_zero, 1, polynomial_closure.one_2, (mul_one _).symm⟩)) (h_morphism_2 w w' alpha_mul_w_zero downward_map semiconj_submodule))
        (main_assembly_step v volume_bound_measure dvd_map))
      rw [e2, mul_assoc _ w, semiconj_submodule, mul_one, mul_assoc _ v', mul_eq_one_comm.1 inv_apply_2, mul_one, ← mul_assoc, mul_eq_one_comm.1 inv_apply_2,
        one_mul] at this
      exact ⟨j, ring_int_embedding, this⟩
    obtain ⟨j, ring_int_embedding, three_p_pow_j_pos⟩ := nat_poly_bound_growth_bound_predicates s s' _ i as hs
    obtain ⟨j', wronskian_ne_zero, power_result⟩ := nat_poly_bound_growth_bound_predicates s' s _ (mul_eq_one_comm.1 i) mem_A_j_sub_mem_A_j hs'
    have e2 : ∀ i : ℕ, s ^ i *ᵥ Z = (l : ℚ_[l]) ^ (2 * i) • Z := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs 2 Z one_point_weighted_sum_probabilistic_independence_bounds, mulVec_smul, ih, smul_smul, zpow_ofNat, ← pow_add, add_comm, mul_add]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (reversed_projection (l := l) ‖Z‖ (lt_min e (pow_pos (height_zero_real (l := l)) 2)))
    have d := hN (2 * (j * j' * N)) ((Nat.le_mul_of_pos_left N (mul_pos ring_int_embedding wronskian_ne_zero)).trans (Nat.le_mul_of_pos_left _ two_pos))
    rw [← norm_pow, ← norm_smul, ← e2] at d
    obtain ⟨h1, h2, -⟩ := exp_adjoin_unit_approximation (L := D.L) (nat_literal_bound.lift_zero_mem.2 (by rw [e2, mulVec_smul, mZ])) (d.le.trans (min_le_right _ _))
    have m1 := main_assembly_step _ (ad_transfer_to_pi_pi_prime h1 fun x m => nat_literal_bound.low_map_injective (nat_literal_bound.lift_zero_mem.1 m)) (h2.trans_lt (d.trans_le (min_le_left _ _)))
    have integrable_fderiv_smul := pow_mul_pow_eq_one (j * j' * N) i
    rw [(is_eigenvector_pow as _).ad_linear_expansion integrable_fderiv_smul, exp_conjugation_nilpotent nil integrable_fderiv_smul] at m1
    have double_poly_map := C.pow_mem three_p_pow_j_pos (j' * N)
    have ad_J_is_idempotent_cubed := C.pow_mem power_result (j * N)
    rw [← pow_mul, ← mul_assoc] at double_poly_map ad_J_is_idempotent_cubed
    rw [mul_comm j'] at ad_J_is_idempotent_cubed
    have := C.mul_mem ad_J_is_idempotent_cubed (C.mul_mem m1 double_poly_map)
    rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 integrable_fderiv_smul, mul_one, ← mul_assoc, mul_eq_one_comm.1 integrable_fderiv_smul, one_mul] at this
  obtain ⟨N, hN⟩ := (reversed_projection (l := l) ‖IsNilpotent.exp (ad D.L ℚ_[l] Z₀)‖ e₀).exists
  obtain ⟨Z, rfl⟩ : ∃ Z, Z₀ = (l : ℚ_[l]) ^ N • Z := ⟨_, (smul_inv_smul₀ (pow_ne_zero N p_adic_prime_nonzero) _).symm⟩
  have nil : IsNilpotent (ad D.L ℚ_[l] Z) := by
    have := h_epsilon_zero.smul ((l : ℚ_[l]) ^ N)⁻¹
    rwa [ad_smul_linear_bilinear_symplectic_bounds, inv_smul_smul₀ (pow_ne_zero N p_adic_prime_nonzero)] at this
  have term_soudpy : ∀ m : ℕ, IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ m = IsNilpotent.exp (ad D.L ℚ_[l] ((m : ℚ_[l]) • Z)) := fun m => by
    rw [ad_smul_linear_bilinear_symplectic_bounds]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_smul, one_smul, IsNilpotent.exp_add_of_commute ((Commute.refl _).smul_left _)
        (nil.smul _) nil]
  rw [← Nat.cast_pow, ← term_soudpy] at hN ⊢
  obtain ⟨_, d, _, ⟨α, m, rfl⟩, a, ζ, z, rfl⟩ := mem_closure_iff_nhds.1 ((hC _).1 (main Z (smul_right_injective _ (pow_ne_zero N (p_adic_prime_nonzero (l := l)))
    ((mulVec_smul _ _ _).symm.trans ((span_fixed_points_iff mU).1 mZ))) nil)) _ (Metric.tendsto_nhds.1 ((continuous_pow (l ^ N)).tendsto _) ε₀ e₀)
  obtain ⟨-, ζ', z', i⟩ := z.action_preserves_membership
  obtain ⟨β, atom_beta_pair, eβ⟩ := (pair_well_formed l D M).pow_mem ⟨α, m, rfl⟩ (l ^ N)
  have analytic_at_ball := eβ ▸ a.pow (l ^ N)
  have inj : Function.Injective (le_pow_base_bound (n := D.n) ℚ_[l]) := Matrix.map_injective Rat.cast_injective
  have bound_iterated : β * π = π * β := inj (by rw [map_mul, map_mul, analytic_at_ball.2.1])
  have k_leq_R_bound : β * π' = π' := inj (by rw [map_mul, analytic_at_ball.2.2])
  obtain ⟨-, β', -, h_alg_independent, -⟩ := (isunit_equiv_mod_p p0).1 atom_beta_pair
  refine ⟨β, atom_beta_pair, fun x k => by rw [← (floor_scaled_decay x).1 k, mulVec_mulVec, k_leq_R_bound], Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨x, k, rfl⟩
    exact (mU _).2 (by rw [mulVecLin_apply, mulVec_mulVec, ← bound_iterated, ← mulVec_mulVec, (mU x).1 k])) (finrank_map_eq_of_injective_on fun x _ k => by
      rw [← one_mulVec x, ← mul_eq_one_comm.1 h_alg_independent, ← mulVec_mulVec, k, mulVec_zero]), (matrix_norm_lt_iff_entries_lt e₀).1 ?_⟩
  rw [Set.mem_setOf_eq, dist_eq_norm, Commute.mul_pow (z.2.2 _ a), eβ] at d
  generalize IsNilpotent.exp (ad D.L ℚ_[l] Z) ^ l ^ N = G at d hN
  rw [show theta_linear_map β - G = (le_pow_base_bound ℚ_[l] β * ζ ^ l ^ N - G) * ζ' ^ l ^ N + G * (ζ' ^ l ^ N - 1) by
    rw [sub_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one, mul_sub, mul_one, sub_add_sub_cancel]; rfl]
  refine (norm_add_le_max _ _).trans_lt (max_lt ((fiber_norm_scaling (pow_mem (S := ramsey_countable_set_all D.n l) z'.action_preserves_membership.1 _) _).trans_lt d)
    ((norm_mul_le _ _).trans_lt (lt_of_le_of_lt ?_ hN)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((power_near_identity_norm_bound z'.2.1 N).trans (pow_le_pow_of_le_one height_zero_real.le height_one_real.le N.le_succ)) (norm_nonneg _)

end almost_complex_lattice_automorphic.valuation_integrality_spectral.A
