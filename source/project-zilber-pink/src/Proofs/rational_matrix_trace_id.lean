import Proofs.int_matrix_congruence_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity Submodule
open galois_descent_framework.adjoint_action_invariant_subspace (is_idempotent_adjoint_compatible y0_in_X_adjoint_action_invariant_subspace valuation_comap_le standard_derivative_on_ratfunc)
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure height_growth_structure compatible_subring_structure)
open N.A (quasi_parallelogram_law cartan_involution_structure quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist twisted_bilinear_form_eval)
open NormedSpace (exp)
open scoped N.special_point_condition
section
variable {D₀ H₀ D H : data_bundle_almost_complex_lattice_automorphic} {t₀ : sq_matrix D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {h_iso_2 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : vec_2 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : sq_matrix D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem symmetric_rational_matrix_vanishes {n : ℕ} : Function.Injective (int_to_rat_coe (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem rational_matrix_denominator_bound {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) : ∃ N, denominators_bounded_by N A := ⟨_, _, Finset.prod_pos fun p _ => (A p.1 p.2).pos, le_rfl,
  fun i j => Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩
theorem bounded_integer_bound {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} {k : ℕ} (p : 0 < k) (l : k ≤ N) (h : ∀ x, ∃ y, cast_vec_int_to_rat y = (k : ℚ) • A *ᵥ cast_vec_int_to_rat x) :
    denominators_bounded_by N A := integer_matrix_iff_scalar_multiple.2 ⟨k, p, l, fun i j => let ⟨y, e⟩ := h (Pi.single j 1)
  Subring.mem_bot.2 ⟨y i, (congrFun e i).trans (by rw [single_map_id]; simp)⟩⟩
theorem scaled_k_pow8 (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (e : ψ * φ = 1) (q : ℚ) (u v) :
    ((1 - q • (φ * ψ)) * ad D.L ℚ (φ *ᵥ u) * ad D.L ℚ (φ *ᵥ v)).trace = u ⬝ᵥ (φᵀ * transpose_relation D.L ℚ * φ - q • transpose_relation H.L ℚ) *ᵥ v := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ad_trace_bilinear_form, ad_trace_bilinear_form, sub_mul, sub_mul, trace_sub, one_mul, smul_mul_assoc, smul_mul_assoc, trace_smul, Matrix.mul_assoc φ,
    Matrix.mul_assoc φ, trace_mul_comm φ, Matrix.mul_assoc _ _ φ, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc ψ, ← h, ← Matrix.mul_assoc, e, one_mul]
theorem khatri_rao_transpose (A B : sq_matrix D.n ℚ) (u v) : (1 * ad D.L ℚ (A *ᵥ u) * ad D.L ℚ (B *ᵥ v)).trace = u ⬝ᵥ (Aᵀ * transpose_relation D.L ℚ * B) *ᵥ v := by
  rw [one_mul, ← ad_trace_bilinear_form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
variable (Y : equiv_data_structure_approximation_exponent_transfer D₀ H₀ t₀ φ₀ h_iso_2 c₀ q)
section
include Y
theorem equiv_data_structure_approximation_exponent_transfer.approx_const : ∀ ω ∈ commutant_of_lie_element D₀, ω * (φ₀ * h_iso_2) = φ₀ * h_iso_2 * ω := fun ω w => by
  obtain ⟨ω', w', e⟩ := Y.S.exists_commute.1 ω w
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc, val_adjugate Y.q0.ne' Y.p (transfer_data_structure_weight_decomposition_proximity.e_is w).transpose_relation (transfer_data_structure_weight_decomposition_proximity.e_is w').transpose_relation e]
theorem equiv_data_structure_approximation_exponent_transfer.span_inclusion : ∃ R : ℕ, c₀ ∈ span ℝ (definable_by_bounded_degree_polynomials D₀ t₀ R) := by
  have : c₀ ∈ real_span_lie (almost_complex_lattice_automorphic.N.special_point_condition.block_extract_lower_right (polynomial_closure D₀ t₀)) := toR_mem_span_toR.2 fun f => ⟨(coe_matrix_vecMul_commute _ _).trans (congrArg int_to_rat_coe ((qlinear_map_matrix_vecMul_commute f _ _).symm.trans (congrArg _ Y.l_fixes_vector_c))),
    fun a e => sc_from_ack (ad_real_span_closure (W := ⊥) (fun a e => (ad_real_mulVec_coe _ a).trans ((congrArg int_to_rat_coe ((ad_map_linear_eq f c₀ a).symm.trans (congrArg _ (Y.bracket_c_a_zero
      ((coe_matrix_vecMul_commute _ a).trans (congrArg int_to_rat_coe e)))))).trans (funext fun i => by simp [int_to_rat_coe]))) a (fixed_point_in_eq_locus e))⟩
  clear Y
  induction this using span_induction with
  | zero => exact ⟨0, zero_mem _⟩
  | smul _ _ _ a => exact a.imp fun _ => smul_mem _ _
  | add _ _ _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨_, add_mem (span_monotone_in_bound (le_max_left i j) a) (span_monotone_in_bound (le_max_right i j) b)⟩
  | mem _ a =>
    obtain ⟨z, a, rfl⟩ := a
    obtain ⟨k, kappa_injective, -, e⟩ := exists_rational_scalar_multiple_centralizer_extension (rational_matrix_denominator_bound (diagonal z)).choose_spec
    exact ⟨_, (smul_mem_iff _ (Nat.cast_ne_zero.2 kappa_injective.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(e 1).imp fun y e => (congrArg int_to_rat_coe e).trans
      (funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat, mulVec_diagonal]), smul_mem _ _ a, Nat.le_ceil _⟩)⟩
end
variable (tt : t₀ * t₀ = 1) (s₀ : irreducibility_and_nonzero D₀) (s : irreducibility_and_nonzero D) (b : theta_functoriality D₀ D ι N X) (xl : transfer_data_e7_padic_matrix_and_dense_action ι l t₀) (single_element_monomial : transfer_data_e7_padic_matrix_and_dense_action ι π (φ₀ * h_iso_2))
include tt
theorem equiv_fixed_point_identity (v) : map_to_real_x t₀ *ᵥ map_to_real_x (1 + t₀) *ᵥ v = map_to_real_x (1 + t₀) *ᵥ v := by rw [mulVec_mulVec, ← rat_det_mul, mul_add, mul_one, tt, add_comm]
include b xl
theorem iota_preserves_membership {a} (h : int_to_rat_coe a ∈ polynomial_closure D₀ t₀) : map_to_real_x ι *ᵥ int_to_rat_coe a ∈ polynomial_closure D l := ⟨(matrix_vector_intertwining xl.1 _).trans (congrArg _ h.1), fun v e => by
  have := congrArg (map_to_real_x · *ᵥ v) (transfer_data_e7_padic_matrix_and_dense_action.eq b ((transfer_data_e7_padic_matrix_and_dense_action.ad b a).mul (transfer_data_e7_padic_matrix_and_dense_action.one_2.add xl)) (transfer_data_e7_padic_matrix_and_dense_action.one_2.smul 0) (division_uniqueness_mod_q (map_int_poly_to_rat fun u => by
    rw [rat_det_mul, ← mulVec_mulVec, ← ad_real_commutes_with_coe, map_smul_is_smul, Rat.cast_zero, zero_smul, zero_mulVec]; exact sc_from_ack (h.2 _ (equiv_fixed_point_identity tt u)))))
  simp only [rat_det_mul, ← mulVec_mulVec, ← ad_real_commutes_with_coe, ← coe_matrix_vecMul_commute, map_smul_is_smul] at this
  rw [map_add_is_add, add_mulVec, coe_matrix_one, one_mulVec, e, Rat.cast_zero, zero_smul, zero_mulVec, ← two_smul ℝ v, mulVec_smul] at this
  exact sc_from_ack ((smul_eq_zero_iff_right two_ne_zero).1 this)⟩
include Y
theorem l_is_involution_and_valid : l * l = 1 ∧ D.matroid_isomorphism D l := by
  have height_of_nat_inv_le_two := transfer_data_e7_padic_matrix_and_dense_action.eq b (xl.mul xl) .one_2 tt
  have log_house : parabolic_automorphism_structure D.L l := fun x => by simpa using transfer_data_e7_padic_matrix_and_dense_action.jacobi_identity_triple b xl .one_2 .one_2 .one_2 xl xl (fun x => by simpa using Y.i.2.2.1 x) x
  have m := b.2.2.2.1 _ (Y.lift_zero_mem y0_in_X_adjoint_action_invariant_subspace).1
  exact ⟨height_of_nat_inv_le_two, lift_mul_invariance.2 (.of_mul_eq_one _ height_of_nat_inv_le_two), rfl, log_house, fun y => valuation_comap_le (g := map_to_real_x l) (ad_equiv_real_scalar log_house) (g' := map_to_real_x l) (by rw [← rat_det_mul, height_of_nat_inv_le_two, coe_matrix_one]) m
    (Set.mem_of_eq_of_mem ((matrix_vector_intertwining xl.1 _).trans (congrArg _ (Y.lift_zero_mem y0_in_X_adjoint_action_invariant_subspace).2)) m)⟩
include single_element_monomial in
theorem mk_eq_zero_iff_dvd (le_H_plus_one_times_pi : F.gram_matrix_determinant) (sp : transfer_structure_congruence.step_2_commutator_property) : ∃ (H : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (ψ : Matrix (Fin H.n) (Fin D.n) ℚ),
    φ * ψ = π ∧ ψ * φ = 1 ∧ denominators_bounded_by 1 φ ∧ (∀ k N (B : Matrix (Fin H.n) (Fin k) ℚ), denominators_bounded_by N (φ * B) → denominators_bounded_by N B) ∧
    (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (map_to_real_x ι *ᵥ c₀) *ᵥ int_to_rat_coe (φ *ᵥ x) = 0) ∧
    map_to_real_x φ *ᵥ H.y₀ = map_to_real_x ι *ᵥ map_to_real_x φ₀ *ᵥ H₀.y₀ ∧ (fun x => integrality_conditions_main φ x + map_to_real_x ι *ᵥ c₀) '' H.X = symplectic_structure D (over_morphism_component_properties l) := by
  have pf : φ₀ * h_iso_2 * φ₀ = φ₀ := by rw [Matrix.mul_assoc, Y.factorial_le_f, Matrix.mul_one]
  have pp := transfer_data_e7_padic_matrix_and_dense_action.eq b (single_element_monomial.mul single_element_monomial) single_element_monomial (by rw [← Matrix.mul_assoc, pf])
  have lp := transfer_data_e7_padic_matrix_and_dense_action.eq b (xl.mul single_element_monomial) single_element_monomial (by rw [← Matrix.mul_assoc, Y.factorial_R_le_F_R])
  have commutator_prop_imp := transfer_data_e7_padic_matrix_and_dense_action.jacobi_identity_triple b single_element_monomial single_element_monomial (transfer_data_e7_padic_matrix_and_dense_action.one_2.add xl) .one_2 single_element_monomial (transfer_data_e7_padic_matrix_and_dense_action.one_2.add xl) fun x => division_uniqueness_mod_q (map_int_poly_to_rat fun v => by
    simp only [one_mul, rat_det_mul, ← mulVec_mulVec, ← ad_real_commutes_with_coe, ← coe_matrix_vecMul_commute]
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, show ad D₀.L ℝ _ *ᵥ _ = _ from Y.bracket_mul_vec_commute_phi (equiv_fixed_point_identity tt v) _, ← mulVec_neg, Y.height_one_real])
  have eval_nonvanishing : ∀ v ∈ LinearMap.range π.mulVecLin, ∀ a, l *ᵥ a = a → ad D.L ℚ v *ᵥ a ∈ LinearMap.range π.mulVecLin := by
    rintro _ ⟨u, rfl⟩ a e
    have := congrArg (· *ᵥ a) (commutator_prop_imp u)
    simp only [← mulVec_mulVec, add_mulVec, one_mulVec, e, ← two_smul ℚ a, mulVec_smul] at this
    exact ⟨_, smul_right_injective _ two_ne_zero this⟩
  have real_part_of_2i_mu : ∀ v ∈ real_span_lie (LinearMap.range π.mulVecLin), ∀ a, map_to_real_x l *ᵥ a = a → ⁅a, v⁆ ∈ real_span_lie (LinearMap.range π.mulVecLin) := fun v m a e =>
    lie_skew a v ▸ neg_mem (ad_real_span_pair_closure (fun v m a e => coe_mem_real_span (eval_nonvanishing v m a e)) v m a (fixed_point_in_eq_locus e))
  have fr : ∀ v ∈ real_span_lie (LinearMap.range π.mulVecLin), map_to_real_x l *ᵥ v = v := fun v m => by
    obtain ⟨u, rfl⟩ := mem_range_iff_exists_mul_vec.1 m
    rw [mulVec_mulVec, ← rat_det_mul, lp]
  obtain ⟨x₀, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ : ∃ x ∈ D.X, map_to_real_x l *ᵥ x = x ∧ x = map_to_real_x ι *ᵥ map_to_real_x φ₀ *ᵥ H₀.y₀ + map_to_real_x ι *ᵥ c₀ :=
    ⟨_, b.2.2.2.1 _ (Y.lift_zero_mem y0_in_X_adjoint_action_invariant_subspace).1, (matrix_vector_intertwining xl.1 _).trans (congrArg _ (Y.lift_zero_mem y0_in_X_adjoint_action_invariant_subspace).2), mulVec_add _ _ _⟩
  have cast_vec_int_to_rat : map_to_real_x ι *ᵥ c₀ ∈ polynomial_closure D l := (span_le (p := (polynomial_closure D l).comap (map_to_real_x ι).mulVecLin)).2 (by
    rintro _ ⟨⟨_, rfl⟩, a, -⟩; exact iota_preserves_membership tt b xl a) Y.span_inclusion.choose_spec
  generalize map_to_real_x ι *ᵥ c₀ = c at n0_times_c0_cubed_bound cast_vec_int_to_rat
  have top_divides_y0 : D.compatible_tau_lie (LinearMap.range π.mulVecLin) x₀ := ⟨x1, fun v m a k => eval_nonvanishing v m a (symmetric_rational_matrix_vanishes ((coe_matrix_vecMul_commute _ _).symm.trans (fr _ (coe_mem_real_span k)))),
    fun v m => real_part_of_2i_mu _ (coe_mem_real_span m) _ c0_prime_bound⟩
  have mU : ∀ ω ∈ commutant_of_lie_element D, ∀ a, ω *ᵥ ι *ᵥ φ₀ *ᵥ a ∈ LinearMap.range π.mulVecLin := fun ω w a =>
    ⟨_, (single_element_monomial.map_submodule_by_linear w _).trans (by rw [mulVec_mulVec a, pf])⟩
  have shift_deriv : D.shift_deriv (LinearMap.range π.mulVecLin) = _ := le_antisymm (span_le.2 fun _ ⟨u, p, v, r, e⟩ => e ▸ top_divides_y0.2.1 u p v r) (by
    rintro _ ⟨v, rfl⟩
    refine gen b (P := (D.shift_deriv _).comap π.mulVecLin) (fun ω w x => show π *ᵥ _ ∈ D.shift_deriv _ from ?_) v
    rw [single_element_monomial.map_submodule_by_linear w, ← mulVec_mulVec]
    refine (span_le (p := (D.shift_deriv _).comap (ω.mulVecLin ∘ₗ ι.mulVecLin ∘ₗ φ₀.mulVecLin))).2 ?_ ((derivation_top_maps_to_top Y.S.hom.1).ge (mem_top (x := h_iso_2 *ᵥ x)))
    rintro _ ⟨u, -, v, -, rfl⟩
    refine subset_span ⟨_, mU ω w u, _, mU 1 span_membership_set v, show ω *ᵥ ι *ᵥ φ₀ *ᵥ _ = _ from ?_⟩
    rw [mulVec_mulVec v, (Y.S.hom.2.2 u).1, ← mulVec_mulVec, mulVec_mulVec _ ι, b.2.2.1, ← mulVec_mulVec, (transfer_data_structure_weight_decomposition_proximity.e_is w).ad, one_mulVec,
      ← mulVec_mulVec])
  obtain ⟨H, Φ, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose⟩ := Top.special_element_embedding.existence_of_integer_embedding le_H_plus_one_times_pi sp top_divides_y0 shift_deriv
  have S_maps_basis_into_U := (Top.special_element_embedding.submodule_eq_image_of_mul_vec iterate_three_eq_compose).trans (LinearMap.range_eq_map _).symm
  have inj : Function.Injective (matrix_int_cast Φ).mulVec := LinearMap.ker_eq_bot.1 (Top.special_element_embedding.mulvec_injective_trivial_kernel i_two_ge_one)
  choose f e using fun j => S_maps_basis_into_U.le ⟨Pi.single j 1, rfl⟩
  have e1 : matrix_int_cast Φ * (of f)ᵀ = π := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp)
  have h := Top.special_element_embedding.ad_int_to_ring_transfer_special_element_embedding inv_gamma_mul_eq_one ℚ
  have m : ∀ u, map_to_real_x (matrix_int_cast Φ) *ᵥ u ∈ real_span_lie (LinearMap.range π.mulVecLin) := fun u => S_maps_basis_into_U ▸ mem_range_iff_exists_mul_vec.2 ⟨u, rfl⟩
  have mem_span_singleton_iff_dvd : map_to_real_x ι *ᵥ map_to_real_x φ₀ *ᵥ H₀.y₀ ∈ real_span_lie (LinearMap.range π.mulVecLin) := mem_range_iff_exists_mul_vec.2 ⟨_, (matrix_vector_intertwining single_element_monomial.1 (map_to_real_x φ₀ *ᵥ H₀.y₀)).trans
    (by rw [mulVec_mulVec H₀.y₀ (map_to_real_x (φ₀ * h_iso_2)), ← rat_det_mul, pf])⟩
  have y0_in_domain_X : map_to_real_x (matrix_int_cast Φ) *ᵥ H.y₀ = map_to_real_x ι *ᵥ map_to_real_x φ₀ *ᵥ H₀.y₀ := (sub_eq_zero.1 (Top.special_element_embedding.trivial_intersection_implies_zero sp top_divides_y0 shift_deriv (sub_mem mem_span_singleton_iff_dvd (m H.y₀))
    (mem_span_iff_ad_zero.2 fun v k => by
      obtain ⟨u, rfl⟩ := mem_range_iff_exists_mul_vec.1 (S_maps_basis_into_U ▸ k :)
      refine (add_zero _).symm.trans ((congrArg _ (cast_vec_int_to_rat.2 _ (fr _ k)).symm).trans ((mulVec_add _ _ _).symm.trans
        (sc_from_ack ((mulVec_mulVec _ _ _).trans ?_))))
      rw [sub_add_eq_add_sub, ← n0_times_c0_cubed_bound, Top.special_element_embedding.algebra_map_int_to_real, iterate_four_eq_compose, zero_mulVec]))).symm
  have ex : ∀ v, exp (ad D.L ℝ (map_to_real_x (matrix_int_cast Φ) *ᵥ v)) *ᵥ x₀ = map_to_real_x (matrix_int_cast Φ) *ᵥ exp (ad H.L ℝ v) *ᵥ H.y₀ + c := fun v => by
    rw [n0_times_c0_cubed_bound, mulVec_add, ← y0_in_domain_X, intertwining_exp_commute_approximation_exponent_transfer (ad_equiv_real_scalar h v), sub_eq_zero.1 (transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.ex_maps_to_ball (V := ⊥) (fun _ z => by
      rw [(mem_bot ℝ).1 z, mulVec_zero]; rfl) (cast_vec_int_to_rat.2 _ (fr _ (m v))))]
  refine ⟨H, matrix_int_cast Φ, _, e1, lift_factorization_existence inj (map_int_poly_to_rat fun u => ?_), scaled_aeval_is_integer _, fun k N B d => ?_, fun x => ⟨h x, coe_matrix_vecMul_commute _ x ▸ sc_from_ack (cast_vec_int_to_rat.2 _ (fr _ (m _)))⟩,
    y0_in_domain_X, Set.Subset.antisymm ?_ fun x a => ?_⟩
  · obtain ⟨w, k⟩ := S_maps_basis_into_U.ge ⟨u, rfl⟩
    rw [← Matrix.mul_assoc, e1, Matrix.mul_one, ← mulVec_mulVec, ← show π *ᵥ w = matrix_int_cast Φ *ᵥ u from k, mulVec_mulVec, pp]
  · obtain ⟨k, kappa_injective, matrix_right_inverse, d⟩ := exists_rational_scalar_multiple_centralizer_extension d
    refine bounded_integer_bound kappa_injective matrix_right_inverse fun x => ?_
    obtain ⟨y, d⟩ := d x
    rw [← mulVec_mulVec, ← mulVec_smul] at d
    obtain ⟨z, rfl⟩ := (iterate_three_eq_compose y).1 (S_maps_basis_into_U.ge ⟨_, d.symm⟩)
    exact ⟨z, inj (Eq.trans (funext fun i => by simp [almost_complex_lattice_automorphic.cast_vec_int_to_rat, mulVec, dotProduct]) d)⟩
  · rintro _ ⟨y, k, rfl⟩
    obtain ⟨v, -, rfl, -⟩ := exists_g_properties y0_in_X_adjoint_action_invariant_subspace k
    exact ⟨(ex v ▸ exp_ad_preserves_set _ x1 :), (mulVec_add _ _ _).trans (congrArg₂ _ (fr _ (m _)) cast_vec_int_to_rat.1)⟩
  obtain ⟨v, p, rfl, k⟩ := exists_g_properties x1 a.1
  have matrix_right_inverse : ⁅x₀, v⁆ ∈ real_span_lie (LinearMap.range π.mulVecLin) := by
    have := k _ (rational_point_implies_lattice_condition (l_is_involution_and_valid Y tt b xl).2) a.2 c0_prime_bound
    rw [← lie_skew, n0_times_c0_cubed_bound, lie_add, cast_vec_int_to_rat.2 v this, add_zero, ← y0_in_domain_X]
    exact neg_mem (real_part_of_2i_mu _ (m _) _ this)
  obtain ⟨u, rfl⟩ := mem_range_iff_exists_mul_vec.1 (S_maps_basis_into_U ▸ (show -⁅x₀, ⁅x₀, v⁆⁆ = v by
    linear_combination (norm := module) (-2⁻¹ : ℝ) • ((D_satisfies_property_2 D).coefficient_true_branch x₀ v).symm.trans p) ▸ neg_mem (real_part_of_2i_mu _ matrix_right_inverse _ c0_prime_bound) :)
  exact ⟨_, exp_ad_preserves_set u y0_in_X_adjoint_action_invariant_subspace, (ex u).symm⟩
end
variable {D₀ H₀ D H : data_bundle_almost_complex_lattice_automorphic} {t₀ : sq_matrix D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {h_iso_2 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : vec_2 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : sq_matrix D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem injective_mul_vec_of_ker_eq_bot {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : A.rank = b) : Function.Injective (map_to_real_x A).mulVec :=
  Top.special_element_embedding.injective_mul_vec_of_ker_eq_bot (LinearMap.ker_eq_bot.2 (rank_in_subset.1 h))
theorem refl_conjugation_membership (Y : equiv_data_structure_approximation_exponent_transfer D₀ H₀ t₀ φ₀ h_iso_2 c₀ q) (tt : t₀ * t₀ = 1) (s₀ : irreducibility_and_nonzero D₀) (s : irreducibility_and_nonzero D) (b : theta_functoriality D₀ D ι N X) (xl : transfer_data_e7_padic_matrix_and_dense_action ι l t₀)
    (single_element_monomial : transfer_data_e7_padic_matrix_and_dense_action ι (φ * ψ) (φ₀ * h_iso_2)) (e2 : ψ * φ = 1)
    (hm : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (map_to_real_x ι *ᵥ c₀) *ᵥ int_to_rat_coe (φ *ᵥ x) = 0)
    (y0_in_domain_X : map_to_real_x φ *ᵥ H.y₀ = map_to_real_x ι *ᵥ map_to_real_x φ₀ *ᵥ H₀.y₀) (g_S_bound : (fun x => integrality_conditions_main φ x + map_to_real_x ι *ᵥ c₀) '' H.X = symplectic_structure D (over_morphism_component_properties l)) :
    equiv_data_structure_approximation_exponent_transfer D H l φ ψ (map_to_real_x ι *ᵥ c₀) q ∧ φ * (ψ * ι * φ₀) = ι * φ₀ ∧
      ∀ N' X' : ℕ, denominators_bounded_by N' (ψ * ι * φ₀) → |(transpose_relation H.L ℤ).det| ≤ X' → theta_functoriality H₀ H (ψ * ι * φ₀) N' X' := by
  have f1 : ∀ u, ψ *ᵥ φ *ᵥ u = u := fun u => by rw [mulVec_mulVec, e2, one_mulVec]
  have inj : Function.Injective φ.mulVec := Function.LeftInverse.injective f1
  have pf : φ * ψ * φ = φ := by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
  have g_inverse_lipschitz : φ * (ψ * ι * φ₀) = ι * φ₀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, single_element_monomial.1, Matrix.mul_assoc, Matrix.mul_assoc, Y.factorial_le_f, Matrix.mul_one]
  have k : φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ := sub_eq_zero.1 (matrix_bilinear_form_injective fun u v => by
    have := approx_double_trace_zero b s₀ s (transfer_data_e7_padic_matrix_and_dense_action.one_2.sub_2 (single_element_monomial.smul q)) single_element_monomial single_element_monomial (fun x y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, scaled_k_pow8 (fun x => (Y.S.hom.2.2 x).1) Y.factorial_le_f, Y.k]; simp) (φ *ᵥ u) (φ *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, pf, scaled_k_pow8 (fun x => (hm x).1) e2] at this
    simpa using this)
  have p : q • transpose_relation H.L ℚ * ψ = φᵀ * transpose_relation D.L ℚ := by
    have := congrArg (φᵀ * ·) (matrix_bilinear_form_injective (B := 0) fun u v => (khatri_rao_transpose _ _ u v).symm.trans ((approx_double_trace_zero b s₀ s .one_2 single_element_monomial (transfer_data_e7_padic_matrix_and_dense_action.one_2.sub_2 single_element_monomial) (fun x y => by
      rw [khatri_rao_transpose, transpose_mul, Matrix.mul_assoc h_iso_2ᵀ, ← Y.p, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc h_iso_2, Y.factorial_le_f]
      simp) u v).trans (by simp)))
    simp only [← Matrix.mul_assoc, ← transpose_mul, pf, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero, k] at this
    exact (sub_eq_zero.1 this).symm
  have c1 : ∀ ω ∈ commutant_of_lie_element D, ω * φ = φ * (ψ * ω * φ) := fun ω w => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← single_element_monomial.2 ω w, Matrix.mul_assoc, pf]
  have c2 : ∀ ω ∈ commutant_of_lie_element D, ψ * ω * φ ∈ commutant_of_lie_element H := fun ω w z => lift_factorization_existence inj (by
    rw [← Matrix.mul_assoc, ← c1 ω w, Matrix.mul_assoc, (hm z).1, ← Matrix.mul_assoc, w, ← Matrix.mul_assoc φ, (hm z).1,
      Matrix.mul_assoc _ φ, ← c1 ω w, Matrix.mul_assoc])
  generalize ψ * ι * φ₀ = ι' at g_inverse_lipschitz
  have eventually_property_c_at_top : ∀ u, φ *ᵥ ι' *ᵥ u = ι *ᵥ φ₀ *ᵥ u := fun u => by rw [mulVec_mulVec, g_inverse_lipschitz, mulVec_mulVec]
  have hg : ∀ P : nat_le_mul_class H.n, (∀ ω ∈ commutant_of_lie_element D, ∀ x, (ψ * ω * φ) *ᵥ ι' *ᵥ x ∈ P) → ∀ v, v ∈ P := fun P h v =>
    f1 v ▸ gen b (P := P.comap ψ.mulVecLin) (fun ω w x => show ψ *ᵥ _ ∈ P by
      rw [← f1 (ψ *ᵥ _), mulVec_mulVec _ φ, single_element_monomial.map_submodule_by_linear w, ← mulVec_mulVec, ← eventually_property_c_at_top]
      simpa only [← mulVec_mulVec] using h ω w _) (φ *ᵥ v)
  have quarter_min : ∀ N' X' : ℕ, denominators_bounded_by N' ι' → |(transpose_relation H.L ℤ).det| ≤ X' → theta_functoriality H₀ H ι' N' X' := fun N' X' d o => ⟨d,
    rank_in_subset.2 fun u v e => rank_in_subset.1 Y.S.hom.2.1 (rank_in_subset.1 b.2.1 (by rw [← eventually_property_c_at_top, ← eventually_property_c_at_top]; exact congrArg _ e)), fun x => lift_factorization_existence inj (by
      rw [← Matrix.mul_assoc, g_inverse_lipschitz, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, b.2.2.1, ← Matrix.mul_assoc φ, (hm _).1,
        Matrix.mul_assoc _ φ, g_inverse_lipschitz, eventually_property_c_at_top, Matrix.mul_assoc]), fun y m => by
      obtain ⟨y', m', e⟩ := g_S_bound.ge ⟨b.2.2.2.1 _ (Y.lift_zero_mem m).1, (matrix_vector_intertwining xl.1 _).trans (congrArg _ (Y.lift_zero_mem m).2)⟩
      exact (injective_mul_vec_of_ker_eq_bot (rank_in_subset.2 inj) ((add_right_cancel (e.trans (mulVec_add _ _ _))).trans (by
        change map_to_real_x ι *ᵥ _ = map_to_real_x φ *ᵥ map_to_real_x ι' *ᵥ y
        rw [mulVec_mulVec, mulVec_mulVec, ← rat_det_mul, ← rat_det_mul, g_inverse_lipschitz])) ▸ m' :), o,
    fun v _ => hg _ (fun ω w x => subset_span (by exact ⟨_, x, c2 ω w, rfl⟩)) v⟩
  have abs_le_one_cases : ∀ ω' ∈ commutant_of_lie_element H, ∃ ω ∈ commutant_of_lie_element D, ω * φ = φ * ω' := fun ω' w' => by
    have b' := quarter_min _ _ (rational_matrix_denominator_bound ι').choose_spec (Int.natCast_natAbs _).ge
    obtain ⟨x, σ, x0, s1, s2, cancellation_mod_three⟩ := row_update_single Y.S.hom.1
    obtain ⟨t, t1, t2, -⟩ := (transfer_data_structure_weight_decomposition_proximity.ext Y.S.hom.1 s1).choose_spec H ι' _ _ b'
    obtain ⟨ω, w, e⟩ := hg (((all_germs_degenerate D).toSubmodule.map (ψ.mulVecLin ∘ₗ toLin'.toLinearMap.flip (φ *ᵥ ι' *ᵥ x))).comap t.mulVecLin)
      (fun ω w z => by
      obtain ⟨α, a, a1⟩ := cancellation_mod_three z
      obtain ⟨α', a', a2⟩ := Y.S.exists_commute.2 α a
      obtain ⟨β, a, a3⟩ := exists_omega_conjugation s₀ b a'
      refine ⟨_, cons_bit.2 (sandwich_mul_distrib w a), show ψ *ᵥ (ω * β) *ᵥ _ = t *ᵥ _ from ?_⟩
      rw [transfer_data_e7_padic_matrix_and_dense_action.map_submodule_by_linear ⟨t1, t2⟩ (c2 ω w), ← a1, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, eventually_property_c_at_top, eventually_property_c_at_top, mulVec_mulVec _ β, ← a3,
        mulVec_mulVec x φ₀, ← a2, ← mulVec_mulVec, ← mulVec_mulVec]) (ω' *ᵥ ι' *ᵥ x)
    have k := v_subset_x w' (c2 ω (cons_bit.1 w))
    refine ⟨ω, cons_bit.1 w, (c1 ω (cons_bit.1 w)).trans (congrArg _ (sub_eq_zero.1 (is_lift_unique b' (fun _ u => (transfer_data_structure_weight_decomposition_proximity.e_is u).special_perm_commutes_with_product (transfer_data_structure_weight_decomposition_proximity.e_is k)) (by simp)
      ((centralizer_zero Y.S.hom.1 (fun z => ⟨_, by rw [Matrix.mul_assoc, b'.2.2.1, ← Matrix.mul_assoc, k, Matrix.mul_assoc]⟩) x0 ?_).trans
        (Matrix.zero_mul _).symm))).symm)⟩
    rw [← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero]
    exact (e.trans ((transfer_data_e7_padic_matrix_and_dense_action.map_submodule_by_linear ⟨t1, t2⟩ w' x).trans (by rw [s2]))).symm
  refine ⟨⟨⟨⟨⟨fun e => Y.S.hom.1.1 (injective_mul_vec_of_ker_eq_bot Y.S.hom.2.1 (injective_mul_vec_of_ker_eq_bot b.2.1 (by simp only [← y0_in_domain_X, e, mulVec_zero]))), fun U h => ?_⟩, rank_in_subset.2 inj, hm⟩,
    g_S_bound, ⟨fun ω w => ⟨_, c2 ω w, c1 ω w⟩, abs_le_one_cases⟩, q, Y.q0, k⟩, (l_is_involution_and_valid Y tt b xl).2, Y.q0, k, p⟩, g_inverse_lipschitz, quarter_min⟩
  obtain ⟨ρ, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := existence_of_commuting_projection (V := U) fun w m k => symmetric_rational_matrix_vanishes ((nondegenerate_on_span ⟨y0_in_X_adjoint_action_invariant_subspace, fun x _ => h x, fun x m => ad_real_span_pair_closure (U := ⊤)
    (fun a _ x m => coe_mem_real_span (h a x m)) _ mem_real_span_top _ (coe_mem_real_span m)⟩ _ (coe_mem_real_span m) (rational_orthogonality_lifts_to_real k)).trans (funext fun _ => Rat.cast_zero.symm))
  obtain ⟨ω, w, e⟩ := abs_le_one_cases ρ fun z => (minimum_exponential_sum_implies_zero_derivative _ (-ad H.L ℚ z) (by rw [ad_transpose_anti_commute, mul_neg]) fun u m =>
    ⟨h z u m, by rw [neg_mulVec]; exact neg_mem (h z u m)⟩).symm
  replace e : ∀ u, ω *ᵥ φ *ᵥ u = φ *ᵥ ρ *ᵥ u := fun u => by rw [mulVec_mulVec, e, mulVec_mulVec]
  refine (eq_or_ne ω 0).imp (fun z => eq_bot_iff.2 fun u m => inj ?_) fun z => eq_top_iff.2 fun u _ =>
    inj (central_element_vanishes s w z (by rw [e, e, r2 _ (r1 u)]) : φ *ᵥ ρ *ᵥ u = φ *ᵥ u) ▸ r1 u
  rw [← r2 u m, ← e, z, zero_mulVec, mulVec_zero]

end almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data
