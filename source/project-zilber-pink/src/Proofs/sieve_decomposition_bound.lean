import Proofs.derivation_vanishing
import Proofs.growth_bound_predicates_2
import Proofs.positive_definite_reduction
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure multiplicative_submultiplicative irreducibility_and_nonzero)
open N.A (quasi_parallelogram_law cartan_involution_structure filtration_structure_filtration_weight_decomposition Dual analytic_continuation_data spectral_gap_data to_onnf_abbrev filtered_submodule_membership_filtration_weight_decomposition filtered_submodule_minimal filtered_submodule_antitone basis_element_in_filtered_submodule quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl matrix_entrywise_differentiable_analytic_growth_bounds_2 twisted_bilinear_form_eval ad_kernel_isotropic_subspace)
open scoped N.special_point_condition
theorem sieve_bound_with_finite_type (w : diophantine_approximation_with_integer_constraints) (ι : Type) [Fintype ι] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card ι)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c₀ : ℕ) => ∀ C : ℕ, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card ι)).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (e : Fin c₀ → ℕ) => ∀ (u : ℝ) (χ : Option ι → ℝ), 1 < u →
    χ none = 1 → (∀ i, 0 < χ i) → ∃ (s : Fin c₀) (a : Option ι → ℤ) (ψ : ℤ → ℝ), 0 < e s ∧ a none = 0 ∧ ψ 0 = 0 ∧
      (∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ u ^ (4 * e s)) ∧
      (∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l) ∧
      (∀ i j k, a k = a i + a j → ψ (a k) = ψ (a i) + ψ (a j)) ∧
      ∀ i j, a j < a i → C * (e s * Real.log u) ≤ ψ (a i) - ψ (a j) := by
  classical
  refine (w (Option ι)).compose_bounded_search_witness fun c₀ w C => (w (C + 7)).compose_bounded_search_witness fun e w u χ u1 h0 p => ?_
  have τ := Real.log_pos u1
  obtain ⟨s, a, φ, e0, n, h⟩ := w _ (fun i => -Real.log (χ i) / 2) τ
  have s1 : ∀ i : Option ι, ∑ x, |(Pi.single i 1 : Option ι → ℤ) x| = 1 := fun i => by
    simp [Pi.single_apply, apply_ite abs]
  have h4 : ∀ i j k l, (a i + a j - a k - a l = 0 → φ i + φ j - φ k - φ l = 0) ∧ (0 < a i + a j - a k - a l →
      (C + 7 : ℕ) * e s * Real.log u ≤ φ i + φ j - φ k - φ l) := fun i j k l => by
    have tr : ∀ p q r s : ℤ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s =>
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have := h (fun x => (Pi.single i 1 : Option ι → ℤ) x + (Pi.single j 1 : Option ι → ℤ) x -
      (Pi.single k 1 : Option ι → ℤ) x - (Pi.single l 1 : Option ι → ℤ) x) (by
        refine (Finset.sum_le_sum fun x _ => tr _ _ _ _).trans ?_
        simp only [Finset.sum_add_distrib, s1]
        norm_num)
    simpa only [Pi.single_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Int.cast_sub,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using this
  have e1 : ∀ i, φ (Function.invFun a (a i - a none + a none)) = φ i := fun i => by
    rw [sub_add_cancel]
    have := (h4 (Function.invFun a (a i)) none i none).1 (by rw [Function.invFun_eq (f := a) ⟨i, rfl⟩]; ring)
    linarith
  have e2 : (1 : ℝ) * Real.log u ≤ e s * Real.log u := mul_le_mul_of_nonneg_right (by exact_mod_cast e0) τ.le
  have g_inverse_lipschitz : 0 ≤ C * (e s * Real.log u) := by positivity
  have u0 : 0 < u := by linarith
  simp only [Nat.cast_add, add_mul, mul_assoc, Nat.cast_ofNat] at h4
  replace n := fun i => abs_le.1 (n i)
  refine ⟨s, fun i => a i - a none, fun b => φ (Function.invFun a (b + a none)) - φ none, e0, sub_self _,
    sub_eq_zero.2 (by simpa only [sub_self] using e1 none), fun i => ?_, fun i j k l q => le_of_not_gt fun r => ?_,
    fun i j k q => ?_, fun i j q => ?_⟩
  · have := n none
    simp only [h0, Real.log_one] at this
    simp only [e1]
    rw [← Real.exp_nat_mul, ← Real.exp_log (p i), ← Real.exp_add, ← Real.exp_log (pow_pos u0 _), Real.exp_le_exp, Real.log_pow]
    push_cast
    linarith [n i]
  · have := Real.log_le_log (mul_pos (p k) (p l)) q
    rw [Real.log_mul (pow_pos u0 4).ne' (mul_pos (p i) (p j)).ne', Real.log_mul (p k).ne' (p l).ne',
      Real.log_mul (p i).ne' (p j).ne', Real.log_pow] at this
    push_cast at this
    linarith [n i, n j, n k, n l, (h4 i j k l).2 (by linarith)]
  · simp only [e1]
    linarith [(h4 i j k none).1 (by linarith)]
  · simp only [e1]
    linarith [(h4 i none j none).2 (by linarith)]
theorem bounded_finite_set_decomposition_from_hypotheses (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (w : diophantine_approximation_with_integer_constraints) : bounded_finite_set_decomposition_property := fun n => by
  choose c quarter_min c0 mk using fun m => (R.positive_definite_reduction_existence gamma_existence_2 choice_q_H_pi_bound m).ex
  obtain ⟨k, hk, make_tuple⟩ : ∃ k : ℕ → ℕ, (∀ m, (c m)⁻¹ < (2 : ℝ) ^ k m) ∧ ∀ m, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (k m)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 4) :=
    ⟨fun m => ⌈(c m)⁻¹⌉₊, fun m => (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_two_pow_self), fun m => inferInstance⟩
  choose c₀ h_eq_10 hw using fun m => (sieve_bound_with_finite_type w (Fin m)).ex
  have submatrix_2 : ∀ (f : ℕ → ℕ), ∀ m ≤ n, f m ≤ ∑ i ∈ Finset.range (n + 1), f i := fun f m l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  refine ⟨∑ m ∈ Finset.range (n + 1), c₀ m, fun C _ => ?_⟩
  choose e be he using fun m => (hw m (10 * C)).ex
  have bound_iterated : ∀ m, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card (Fin (c₀ m)))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 10) := fun m => inferInstance
  have k_leq_R_bound : ∀ m s, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (e m s)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 10) := fun m s =>
    have h1 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C)) ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card (Fin m))).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (10 * C))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 1) :=
      inferInstance
    fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.of_exists_and_bound (x := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.tower_step_of_pointwise (T := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (e m)) (fun _ h => h s)
      (x := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.le_of_le_R (x := be m) (y := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.le_of_le_R (x := h1) (y := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.self))))
  have bs : ∀ m, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (∑ s, e m s)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 11) := fun m =>
    have : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.compatible_family_truncated_gauge_approximation Finset.univ (e m)) _ :=
      fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.height_fintype_bind_le (x := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.le_of_le_R (x := bound_iterated m) (y := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.self)) (y := fun s => fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.le_of_le_R (x := k_leq_R_bound m s) (y := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.self))
    fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.of_exists_and_bound (x := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out.height_sum_le_bounded_arithmetic_instances_3 (s := Finset.univ) (f := e m))
  obtain ⟨product_over_sigma_def, hE, factorial_bound_le⟩ : ∃ product_over_sigma_def : ℕ → ℕ, (∀ m, product_over_sigma_def m = ∑ s, e m s) ∧
    ∀ m, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (product_over_sigma_def m)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 11) := ⟨_, fun _ => rfl, bs⟩
  have f_preserves_bound : ∀ m, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds ((k m + m + 1) * (10 * product_over_sigma_def m))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 12) :=
    fun m => inferInstance
  refine ⟨∑ m ∈ Finset.range (n + 1), (k m + m + 1) * (10 * product_over_sigma_def m), fun D X _ _ d l =>
    ⟨Finset.univ.image fun s => ((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s),
      Finset.card_image_le.trans ((Finset.card_fin _).trans_le (submatrix_2 c₀ _ l)), fun y m => ?_⟩⟩
  obtain ⟨P, χ, wt⟩ := mk _ _ (bounded_lattice_approximation.posDef_bounded_lattice_approximation m)
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (X + 2) ^ (k D.n + D.n + 1) := ⟨_, rfl⟩
  have pu : ∀ i ≤ k D.n + D.n + 1, (X + 2 : ℝ) ^ i ≤ u := fun i a => hu ▸ computable_pred_nat_le_computable_function_closure_5 Y a
  have double_submodule_via_product := (pow_one _).ge.trans (pu 1 (by omega))
  have u1 : 1 < u := by linarith
  obtain ⟨up, lo⟩ := quadratic_form_weight_bound (c0 _) ((hk _).le.trans ((pow_le_pow_left₀ zero_le_two Y _).trans (pu _ (by omega)))) m wt
  have p : ∀ i : Option _, 0 < i.elim 1 χ := fun o => o.rec one_pos wt.2.1
  obtain ⟨s, a, ψ, e0, a0, p0, h1, h2, h3, h4⟩ := he _ u _ u1 rfl p
  have C0 := matrix_entry_bound_conjTranspose m
  have d1 : |evaluate_group_homomorphism_at_point D| ≤ u := le_trans (by rw [evaluate_group_homomorphism_at_point]; exact_mod_cast d.trans (by omega)) double_submodule_via_product
  obtain ⟨F, E⟩ := N.A.main_structural_result_filtration_weight_decomposition C0 u1.le p up lo rfl a0 h2 (fun i j => basis_repr_is_integer (lattice_closed_under_bracket (basis_vector_in_lattice i) (basis_vector_in_lattice j)))
    (fun i j => bilinear_form_on_lattice_is_integer (basis_vector_in_lattice i) (basis_vector_in_lattice j)) (fun i => basis_repr_is_integer (int_cast_mem_lattice _)) dual_basis_pairing_formula det_D_nonzero (sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2)
  obtain ⟨h, g1, g2⟩ := N.A.shift_deriv C0 F E (N.A.nonzero_eigenvector_range_condition C0 F E) ψ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨k, q⟩
    exact q ▸ h3 i j k q) (by
    rintro _ ⟨i, rfl⟩ ⟨j, q⟩
    have := h3 i j none (by omega)
    rw [a0, p0, q] at this
    linarith)
  have complex_analytic_bound : ((((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s) : ℕ) : ℝ) = u ^ (10 * e D.n s) := by rw [hu]; norm_cast
  have S : spectral_gap_data (iterate_f_bound D) (witt_vector_twist D y) (fin2_to_int_embedding P) a ψ h (C * Real.log (u ^ (10 * e D.n s))) := ⟨C0, F, E, g1, fun i => by
    obtain ⟨v, r, q⟩ := N.A.graded_component_approximates_filtration C0 F E _ _ (basis_element_in_filtered_submodule i)
    convert sub_mem (N.A.weight_decomposition_membership_filtration_weight_decomposition C0 F E g2 _ _ q) (Submodule.smul_mem _ (ψ (a (some i))) q) using 1
    rw [lie_sub, g2 _ v r]
    module, ⟨a0, p0, mul_nonneg C.cast_nonneg (Real.log_nonneg (one_le_pow₀ u1.le))⟩, fun i j q =>
    le_trans (le_of_eq (by rw [Real.log_pow]; push_cast; ring)) (h4 i j q)⟩
  have t2 : X + 2 ≤ u ^ (10 * e D.n s) := double_submodule_via_product.trans (le_self_pow₀ u1.le (by omega))
  have B : bounded_quadratic_form_condition_main_reduction_assembly D (witt_index_inl D (-h) y) P (u ^ (10 * e D.n s)) := ⟨(D_satisfies_property_2 D).mem _ _ m, Y.trans t2, fun i => by
    rw [← (D_satisfies_property_2 D).invariant_under_exponential h, (D_satisfies_property_2 D).inv]
    refine (N.A.local_data_congruence_property_a C0 u1.le p up lo S (by positivity) h1 ?_ ((D_satisfies_property_2 D).span_covers_top h) i).trans
      ((pow_add u 6 _).ge.trans (pow_le_pow_right₀ u1.le (by omega)))
    rw [Fintype.card_fin]
    exact (nat_le_pow_T le_rfl Y).trans (pu _ (by omega))⟩
  rw [← complex_analytic_bound] at S t2 B
  have r : ∀ b ∈ insert 0 (Set.range (a ∘ some)), ∃ i, b = a i := by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨none, a0.symm⟩, ⟨some i, rfl⟩]
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ s), by exact_mod_cast t2, ?_, witt_index_inl D (-h) y, h,
    ⟨by exact_mod_cast B.2.1, B.perturbed_point le_rfl, (pp_membership_iff (X_mem_domain_of_L B.1)).2 (shift_invariance_main_reduction_assembly g1 (by rw [neg_lie, lie_self, neg_zero])),
      ((D_satisfies_property_2 D).inv h y).symm⟩, P, a ∘ some, ψ, (submodule_duality_characterization (determinant_identity_main_reduction_assembly a)).2 ⟨F, E⟩, fun i => ?_, p0, fun b q c q' => ?_⟩
  · rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (submatrix_2 (fun m => (k m + m + 1) * (10 * product_over_sigma_def m)) _ l))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Finset.single_le_sum (f := e D.n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (hE D.n).symm))
  · rw [determinant_identity_main_reduction_assembly, ← basis_vector_as_transpose_row, quadratic_form_equals_bilinear]
    exact ⟨B.2.2 i, S.three_way_shifted_sum i⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (r b q) (r c q')
    exact S.val_power_bound i j
theorem combined_hypotheses_for_decomposition_result (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) : combined_hypotheses_for_decomposition := fun _ => bounded_finite_set_decomposition_from_hypotheses gamma_existence_2 choice_q_H_pi_bound
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
