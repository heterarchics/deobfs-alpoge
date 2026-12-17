import Proofs.monotone_predicate_radius

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.divisibility_modular_approximation
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : data_bundle_almost_complex_lattice_automorphic} {a b r q m M R R' : ℕ} {y : V a → vec_2 D.n ℝ} {T : Fin a → gl_int D.n} {O : Set (vec_2 D.n ℝ)} {ψ : vec_2 D.n ℝ → V r}
  {G : vec_2 D.n ℝ → complex_matrix_analytic_diophantine_approximation D.n q} {G' : vec_2 D.n ℝ → complex_matrix_analytic_diophantine_approximation q D.n} {S₀ : algebraic_structure_data_centralizer_adjoin_approximation q} {S₁ : complex_matrix_analytic_diophantine_approximation q D.n} {φ : V a → V r} {f : V a → V m} {ι : Fin r → Fin m}

theorem analytic_at_composition_exponential_map_and_monotone_predicates (c : group_action_analytic_solution.chart_data_structure D) (p : equivariant_projection M y T) {z : V a} (u : z ∈ full_partition_conditions 1 a) {g : vec_2 D.n ℝ → ℂ} (h : galois_descent_framework.analytic_at_point_galois_descent_framework D g (y z)) :
    AnalyticAt ℂ (fun w => g (y w)) z := analytic_on_nhd_composition c ((set_is_open_analytic_quotient_lift.eventually_mem u).mono fun _ v => p.2.1 v) (p.2.2.1 z u) h

theorem bounded_composition_growth (c : group_action_analytic_solution.chart_data_structure D) (p : equivariant_projection M y T) (e : ∀ z ∈ full_partition_conditions 1 a, y z ∈ O) (fr : period_domain_seminorm_axiom_bundle D M b O ψ G G' S₀ S₁)
    (hT : ∀ j, (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (T j) - 1) ^ 3 = 0 ∧ pure_shimura_bounds_composite_structure R (T j)) (d : a ≤ R ∧ D.n ≤ R ∧ q ≤ R)
    (to_onnf_abbrev : ∀ z ∈ full_partition_conditions (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → nat_poly_bound_growth_bound_predicates b (‖y z‖ + ‖ψ (y z)‖) ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))) :
    cell_lifting_data R (fun z => G (y z)) (fun z => G' (y z)) fun j => matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (T j) where
  dim := d
  analytic i k := ⟨fun z u => analytic_at_composition_exponential_map_and_monotone_predicates c p (sum_deriv_f_eval u) (fr.jet_implies.2 _ (e z (sum_deriv_f_eval u)) i k).1, fun z u => analytic_at_composition_exponential_map_and_monotone_predicates c p (sum_deriv_f_eval u) (fr.jet_implies.2 _ (e z (sum_deriv_f_eval u)) i k).2⟩
  teichm_ller_lift j := ⟨(hT j).1, fun l => ((p.2.2.2 j).2.1 l).units_val.map (Int.castRingHom ℂ).mapMatrix, fun i k =>
    (Complex.norm_intCast ((T j).1 i k)).trans_le (by exact_mod_cast ((hT j).2 i k).1)⟩
  affine_transform z u := ⟨(fr.fl _ (e z (sum_deriv_f_eval u))).1, fun j => by
    simp only [(p.2.2.2 j).2.2 z (sum_deriv_f_eval u)]
    exact fr.inv _ (p.2.2.2 j).1 (hT j).1 _ (e z (sum_deriv_f_eval u))⟩
  to_onnf_abbrev z u v i k := (fr.to_onnf_abbrev _ (e z (sum_deriv_f_eval u)) i k).imp (·.trans (to_onnf_abbrev z u v)) (·.trans (to_onnf_abbrev z u v))

theorem property_of_appended_function (c : group_action_analytic_solution.chart_data_structure D) (p : equivariant_projection M y T) (e : ∀ z ∈ full_partition_conditions 1 a, y z ∈ O) (fr : period_domain_seminorm_axiom_bundle D M b O ψ G G' S₀ S₁) (twisted_coeval_term : analytic_with_poly_derivatives R (subspace_data_structure 1000 a) f)
    (hι : ∀ z ∈ full_partition_conditions (3 / 4) a, ∀ k, ψ (y z) k = f (exp_decay_factor z) (ι k)) (l : 1 + R + b ≤ R') :
    zeta_measure_structure R' (fun z => Fin.append (f (exp_decay_factor z)) (exp_decay_factor z)) fun z => G (y z) := fun j => by
  obtain ⟨Ω, d, h⟩ := fr.shift_deriv
  refine ⟨fun z => ∑ t, (2 * π * I * (exp_decay_factor z j * fderiv ℂ f (exp_decay_factor z) (Pi.single j 1) (ι t))) • (Ω t).map (eval (ψ (y z))),
    fun i k => ?_, fun z u i k => ?_⟩
  · refine (transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 (u := fun t z => 2 * π * I * (exp_decay_factor z j * fderiv ℂ f (exp_decay_factor z) (Pi.single j 1) (ι t)) * eval (ψ (y z)) (Ω t i k))
      Finset.univ fun t _ => ?_).congr fun z _ => Matrix.sum_apply ..
    exact ((((transcendental_witness.of_eq_projection (g := (exp_decay_factor · j)) ⟨Fin.natAdd m j, fun z _ => (Fin.append_right (f (exp_decay_factor z)) (exp_decay_factor z) j).symm⟩).mul
      (((twisted_coeval_term.2 (ι t) j).pull maps_into_1000).ext fun i => ⟨Fin.castAdd a i, fun z _ => (Fin.append_left (f (exp_decay_factor z)) (exp_decay_factor z) i).symm⟩)).sandwich_mul_distrib _).mul
      (transcendental_witness.mv_polynomial_eval (u := fun z => ψ (y z)) (d t i k) fun s => transcendental_witness.of_eq_projection ⟨Fin.castAdd a (ι s), fun z u =>
        (hι z u s).trans (Fin.append_left (f (exp_decay_factor z)) (exp_decay_factor z) _).symm⟩)).mono (by omega)
  · have n : AnalyticAt ℂ (fun w : ℂ => z + w • (Pi.single j 1 : V a)) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have z0 : z + (0 : ℂ) • (Pi.single j 1 : V a) = z := by simp
    have ev : ∀ᶠ w : ℂ in 𝓝 0, z + w • (Pi.single j 1 : V a) ∈ full_partition_conditions (3 / 4) a :=
      n.continuousAt.eventually (set_is_open_analytic_quotient_lift.eventually_mem (Set.mem_of_eq_of_mem z0 u))
    have matrix_right_inverse := h (fun w => y (z + w • Pi.single j 1)) (ev.mono fun w v => e _ (sum_deriv_f_eval v)) ((p.2.2.1 z (sum_deriv_f_eval u)).comp_of_eq n z0) i k
    have dl : ∀ t, deriv (fun w : ℂ => ψ (y (z + w • Pi.single j 1)) t) 0 =
        2 * π * I * (exp_decay_factor z j * fderiv ℂ f (exp_decay_factor z) (Pi.single j 1) (ι t)) := fun t => by
      have H : HasDerivAt (fun w : ℂ => f (exp_decay_factor (z + w • Pi.single j 1))) (fderiv ℂ f (exp_decay_factor z) (derivation_as_end z (Pi.single j 1))) 0 :=
        ((twisted_coeval_term.1 _ (maps_into_1000 u)).differentiableAt.hasFDerivAt.comp z (exponential_map_has_fderiv z)).hasLineDerivAt _
      refine (EventuallyEq.deriv_eq (ev.mono fun w v => hι _ v t)).trans ((hasDerivAt_pi.1 H (ι t)).deriv.trans ?_)
      rw [exponential_map_fderiv_single, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [dl, z0] at matrix_right_inverse
    exact (HasDerivAt.deriv ((analytic_at_composition_exponential_map_and_monotone_predicates c p (sum_deriv_f_eval u) (fr.jet_implies.2 _ (e z (sum_deriv_f_eval u)) i k).1).differentiableAt.hasFDerivAt.hasLineDerivAt _)).symm.trans matrix_right_inverse

section
variable (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (eqv_scaling : step_two_norm_bound) (p_lifts_to_ring : jet_patch_extension) (un : jet_uniqueness_up_to_twist) (no : main_approximation_bound_analytic_diophantine_approximation) (galois_span : spectral_data_statement) (complex_analytic_bound : main_hypothesis_parametrization) (cn : analytic_fiberwise_bound)
  {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : good_growth_bound ζ F) (g : main_structure_unitary_approximation_setup D b) (l : b ≤ R) (ac : local_chart_independence_structure D M θ ζ b O ψ) (fr : period_domain_seminorm_axiom_bundle D M b O ψ G G' S₀ S₁)
include o in
theorem iterated_ack5_le_ack6 {j k : ℕ} (h : j ≤ k) (x : ℕ) : F^[j] x ≤ F^[k] x :=
  Function.monotone_iterate_of_id_le (fun x => (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans (o.to_onnf_abbrev.le x)) h x
include matrix_entry_bound_conjTranspose eqv_scaling p_lifts_to_ring un no galois_span complex_analytic_bound cn M0 block_matrix_type bs o g l ac fr

theorem div_nat_map (c : big_bruhat_decomposition_data ζ R 1000 φ) (mp : Set.MapsTo φ (subspace_data_structure 1000 a) (ψ '' O)) :
    ∃ 𝔉, fast_growing_bounds_algebraic.F.dense_point_existence D θ 𝔉 (fun δ e => iterated_power_tower_bounded_height_finiteness (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ monotone_predicate_le a, ∃ w ∈ O, 𝔉 w ∧ point_satisfies_conditions (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := matrix_entry_bound_conjTranspose D
  have analytic := c.1.analytic
  have real_span_of_B : growth_param_conditions R := le_trans g.submatrix_2.1 l
  have gp : ∀ k, ∀ x ∈ subspace_data_structure 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    eqv_scaling s ζ F R o real_span_of_B a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (analytic x u) k) (c.1.component_x k)
  have multiplicative_factorization_x : R ≤ F^[2] R := iterated_ack5_le_ack6 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp multiplicative_factorization_x
  obtain ⟨⟨complexity_ratio, -, m, right_mul_end, f, twisted_coeval_term, component_x, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : growth_param_conditions S := le_trans real_span_of_B multiplicative_factorization_x
  have weight_function_for_triple := l.trans multiplicative_factorization_x
  have sc_J_pow_floor := g.submatrix_2.2.1.trans weight_function_for_triple
  have one_le_I_one : (1 : V a) ∈ monotone_predicate_le a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (subset_analytic_diophantine_approximation (by norm_num) one_le_I_one)
  obtain ⟨γ, hγ, cardinality_val⟩ := ac.Z_satisfies_relation y₀ u₀
  obtain ⟨y, T, p, y0_in_domain_X, e⟩ := p_lifts_to_ring D M κ θ 𝒯 M0 block_matrix_type bs s ζ b r O ψ a φ ac analytic mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (subset_analytic_diophantine_approximation (by norm_num) one_le_I_one)
    have := exponential_sum_bound_exponential_map_and_monotone_predicates (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple) (gl_scaling_invariance.filter_mul_step B (j := 0) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) le_rfl)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact y0_in_domain_X ▸ cardinality_val.trans this
  obtain ⟨N, coordinate_cell, hT, gy⟩ := un D M (A 3 S) a y T (predicate_D_monotone_in_radius g (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (complexity_ratio.trans multiplicative_factorization_x)) p n0
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at coordinate_cell hT gy
  have hψ : ∀ z ∈ full_partition_conditions (3 / 4) a, ∀ k, ψ (y z) k = f (exp_decay_factor z) (ι k) := fun z u k => (congrFun (e z (sum_deriv_f_eval u)).2 k).trans (hι k _ (maps_into_1000 u))
  have product_height : cell_lifting_data (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (T j) :=
    bounded_composition_growth K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ cube_zero_implies_e2_minus_one_cube_zero (coordinate_cell.2.2 j j j).2, integer_poly_predicate_monotone (hT j).2 (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))⟩)
      ⟨gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (complexity_ratio.trans multiplicative_factorization_x), gl_scaling_invariance.base_three_property_automorphism_valuation_transfer sc_J_pow_floor, gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (fr.jet_implies.1.trans weight_function_for_triple)⟩ fun z u v =>
      exponential_sum_bound_exponential_map_and_monotone_predicates (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => imaginary_part_shift_nonneg u j) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
        ((gy z u).trans (norm_power_exp_bound_exponential_map_and_monotone_predicates u v (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) le_rfl)) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (sum_deriv_f_eval u)).2 ▸
          norm_eq_add_of_nonzero u (gp k _ (maps_into_900 u)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer multiplicative_factorization_x)))
        (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) le_rfl)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) (gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple) (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)))
  have fl : ∀ z ∈ full_partition_conditions (3 / 4) a, filtration_structure_filtration_weight_decomposition D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (sum_deriv_f_eval u)).1).2
  obtain ⟨embed_to_r_vector, ho⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (predicate_D_monotone_in_radius g (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) p (n0.trans (Nat.cast_le.2 (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)))) coordinate_cell
    (fun j => (hT j).1) product_height fl
  obtain ⟨Γ, has_strict_deriv, hΓ⟩ := fr.gl_int_to_matrix_R
  have cl := complex_analytic_bound s ζ (A 9 S) a D.n q m f _ _ _ (transpose_relation D.L ℂ) (gl_scaling_invariance.tower_one_lower_bound B) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (right_mul_end.trans multiplicative_factorization_x)) (twisted_coeval_term.mono (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer multiplicative_factorization_x) subset_rfl)
    (fun i => (component_x i).mono (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer multiplicative_factorization_x) subset_rfl fun _ _ => rfl) product_height
    (property_of_appended_function K p (fun z u => (e z u).1) fr twisted_coeval_term hψ (gl_scaling_invariance.ad B (gl_scaling_invariance.ad B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer multiplicative_factorization_x)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple))) (almost_complex_lattice_automorphic.L.M_nonsingular D.mem)
    fun i k => ((transcendental_witness.mv_polynomial_eval (u := fun z => ψ (y z)) (has_strict_deriv i k) fun t => transcendental_witness.of_eq_projection ⟨ι t, fun z u => hψ z u t⟩).mono
      ((mul_one b).trans_le (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple))).congr fun z u => congrFun₂ (hΓ _ (e z (sum_deriv_f_eval u)).1) i k
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at cl ho
  obtain ⟨ι₀, h₀⟩ := ac.coefficient_true_branch
  refine ⟨_, cn D κ θ M _ a m q y T (fun z => f (exp_decay_factor z)) (fun i => ι (ι₀ i)) _ S₀ S₁ (gl_scaling_invariance.tower_one_lower_bound B) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer sc_J_pow_floor) p
    (fun z u => (twisted_coeval_term.1 _ (maps_into_1000 (pair_set_bounded_dependence_structure u))).comp (torus_param_analytic z)) (fun i k => (product_height.analytic i k).1.mono pair_set_bounded_dependence_structure) (fun z u => ⟨?_, fl z (pair_set_bounded_dependence_structure u), ?_⟩) cl,
    fun x u => ?_⟩
  · exact (h₀ _ (e z (sum_deriv_f_eval (pair_set_bounded_dependence_structure u))).1).imp fun c w => ⟨w.1, fun i => (w.2 i).trans (congrArg (c * ·) (hψ z (pair_set_bounded_dependence_structure u) _))⟩
  · refine ((unit_eigenvalue_nonzero (analytic _ (maps_into_1000 (pair_set_bounded_dependence_structure u))).differentiableAt (im _ (maps_into_1000 (pair_set_bounded_dependence_structure u))) (φ (exp_decay_factor z))).and
      (nhdsWithin_le_nhds (set_is_open_analytic_quotient_lift.mem_nhds (sum_deriv_f_eval (pair_set_bounded_dependence_structure u))))).mono fun w v h => v.1 ?_
    rw [← (e w v.2).2, h, (e z (sum_deriv_f_eval (pair_set_bounded_dependence_structure u))).2]
  · obtain ⟨z, hz, rfl⟩ := exists_preimage_in_upper_half_plane u
    have map_to_V : z ∈ bounded_strip_region a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, iterate_99, tr⟩ := ho z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := galois_span D _ a N (predicate_D_monotone_in_radius g (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer weight_function_for_triple)) (predicate_N_monotone_in_radius coordinate_cell (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))) embed_to_r_vector (fun j => (z j).im) (fun j => (hz j).2) x hx iterate_99 _ tr
    rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at this
    exact ⟨y z, (e z (sum_deriv_f_eval (pair_set_bounded_dependence_structure map_to_V))).1, ⟨z, map_to_V, rfl⟩, this, (e z (sum_deriv_f_eval (pair_set_bounded_dependence_structure map_to_V))).2⟩

theorem p_adic_lift_bound (matrix_map_subtype : auxiliary_structure_for_height_bound ζ R (Set.univ : Set (V r)) (integrality_expansion ζ b)) :
    ∃ 𝔉, fast_growing_bounds_algebraic.F.dense_point_existence D θ 𝔉 (fun δ e => R * iterated_power_tower_bounded_height_finiteness (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O, ∃ γ ∈ D.tag_of M, 𝔉 (multiplicative_action_instance γ x) ∧ point_satisfies_conditions (A 8 (F^[2] R)) (multiplicative_action_instance γ x) := by
  obtain ⟨N, hN, a, φ, c, matrix_map_subtype⟩ := matrix_map_subtype
  have : ∀ i, ∃ 𝔉, fast_growing_bounds_algebraic.F.dense_point_existence D θ 𝔉 (fun δ e => iterated_power_tower_bounded_height_finiteness (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ monotone_predicate_le (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ point_satisfies_conditions (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ monotone_predicate_le (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ subspace_data_structure 1000 (a i) := subset_analytic_diophantine_approximation (by norm_num) u
      exact (div_nat_map matrix_entry_bound_conjTranspose eqv_scaling p_lifts_to_ring un no galois_span complex_analytic_bound cn M0 block_matrix_type bs o g l ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k => ⟨k.1, fun x u _ => k.2 x u⟩
    · exact ⟨_, empty_set_covered, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨_, finite_union_covering_bound h ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := matrix_map_subtype (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.coefficient_true_branch
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', h_obtained_2, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero h_obtained_2 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem top (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (ce : uniform_iteration_covering) (eqv_scaling : step_two_norm_bound) (p_lifts_to_ring : jet_patch_extension) (un : jet_uniqueness_up_to_twist) (no : main_approximation_bound_analytic_diophantine_approximation) (galois_span : spectral_data_statement) (complex_analytic_bound : main_hypothesis_parametrization) (cn : analytic_fiberwise_bound) (gamma_existence_2 : fiberwise_approximation_with_scaling) : goal_g := by
  intro D M κ _ θ 𝒯 M0 block_matrix_type bs s ζ F b o g ⟨𝒪, n, matrix_map_subtype, h⟩ P sp
  have B := g.submatrix_2.1
  have l : b ≤ F^[115 * b] b := iterated_ack5_le_ack6 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ one_le_pow_2 (iterate_99 F) b := by
    have k_leq_R_bound : b + b ≤ iterate_99 F b := ((gl_scaling_invariance.ad B (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)).trans (o.to_onnf_abbrev.le b)).trans (iterated_ack5_le_ack6 o (j := 1) (k := 99) (by decide) b)
    have bound_iterated : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (k := 9 + 9) (by decide)).trans (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.ge.trans ((o.to_onnf_abbrev.le _).trans (o.to_onnf_abbrev.mono (o.to_onnf_abbrev.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, one_le_pow_2]
    generalize iterate_99 F b = t at k_leq_R_bound
    rw [iterate_99, ← Function.iterate_mul]
    exact iterated_ack5_le_ack6 o (by omega) b
  have cl : ∀ r ≤ b, auxiliary_structure_for_height_bound ζ (F^[115 * b] b) (Set.univ : Set (V r)) (integrality_expansion ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (iterated_ack5_le_ack6 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  have : ∀ O : 𝒪, ∃ 𝔉, fast_growing_bounds_algebraic.F.dense_point_existence D θ 𝔉 (fun δ e => R * iterated_power_tower_bounded_height_finiteness (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.tag_of M, 𝔉 (multiplicative_action_instance γ x) ∧ point_satisfies_conditions (A 8 (F^[2] R)) (multiplicative_action_instance γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    p_adic_lift_bound matrix_entry_bound_conjTranspose eqv_scaling p_lifts_to_ring un no galois_span complex_analytic_bound cn M0 block_matrix_type bs o g l ac fr (cl r ac.op.1)
  choose 𝔉 k k' using this
  have multiplicative_factorization_x : R ≤ F^[2] R := iterated_ack5_le_ack6 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k k' multiplicative_factorization_x
  have weight_function_for_triple : b ≤ A 8 S := gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (l.trans multiplicative_factorization_x)
  refine covering_antitone_in_bound (gamma_existence_2 D M κ θ 𝒯 M0 block_matrix_type bs (A 8 S) _ _ P (le_trans B weight_function_for_triple) (g.submatrix_2.2.1.trans weight_function_for_triple) (integer_poly_predicate_monotone sp weight_function_for_triple) (fun x u => ?_)
    (finite_union_covering_bound k ((Fintype.card_coe 𝒪).trans_le n))) (fun x u => predicate_P_antitone_in_constant u (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 weight_function_for_triple))) fun δ e => ?_
  · obtain ⟨O, v, w⟩ := matrix_map_subtype x u
    obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
    exact ⟨γ, hγ, ⟨_, p⟩, p'⟩
  · have t : ∀ x j, x ≤ A 12 S → x ≤ iterated_power_tower_bounded_height_finiteness j (δ + e + one_le_pow_2 (iterate_99 F) b) := fun x j p =>
      ((p.trans L).trans le_add_self).trans (monotone_in_index_exponential_map_and_monotone_predicates (j := 0) j.zero_le)
    exact (verschiebung_mul (t _ _ (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)))) (verschiebung_mul (t _ _ (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (l.trans multiplicative_factorization_x))) (verschiebung_mul (t _ _ (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer multiplicative_factorization_x))
      (monotone_in_second_arg_approximation_data_main _ (Nat.add_le_add_left L _))))).trans (monotone_in_index_exponential_map_and_monotone_predicates (by omega))

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.divisibility_modular_approximation
