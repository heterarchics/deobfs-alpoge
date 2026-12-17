import Proofs.matrix_entry_uniform_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix
theorem integer_vector_bound (D : data_bundle_almost_complex_lattice_automorphic) {c : ℕ} (hc : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.apply_nonvanishing_integer_point_at_D D c) : ∀ (x : vec_2 D.n ℝ) (δ : sq_matrix D.n ℚ) (B : ℕ), D.Hom D δ → x ∈ D.X →
    (∀ y ∈ D.X, W.integrality_conditions_main δ y = y ↔ y = x) → transfer_structure_congruence.bounded_rational_submodule (fixed_subspace_of_delta δ) B →
      ∃ t : vec_2 D.n ℤ, E.root_data_structure D ⊤ t x ∧ ∀ i, |t i| ≤ (B + total_degree_sum D + 2) ^ c := by
  classical
  intro x δ B hδ hx hfix h_maximal
  have hxV : x ∈ real_span_lie (fixed_subspace_of_delta δ) := real_fixed_point_iff_action_fixes.2 ((hfix x hx).2 rfl)
  have ex : ∃ j, ∃ a ∈ fixed_subspace_of_delta δ, MvPolynomial.eval a (charpoly_coeff_of_ad D.L j) ≠ 0 :=
    ⟨D.n, 0, Submodule.zero_mem _, top_degree_poly_nonvanishing D 0⟩
  have sieve_bound_2 := Nat.find_spec ex
  have hle : Nat.find ex ≤ D.n := Nat.find_min' ex ⟨0, Submodule.zero_mem _, top_degree_poly_nonvanishing D 0⟩
  have diag_conjugator_low_eigenvalue : ∀ j < Nat.find ex, ∀ a ∈ fixed_subspace_of_delta δ, MvPolynomial.eval a (charpoly_coeff_of_ad D.L j) = 0 := by
    intro j hj a ha
    by_contra kernel_nonzero
    exact Nat.find_min ex hj ⟨a, ha, kernel_nonzero⟩
  have hsub : D.Sub (fixed_subspace_of_delta δ) := fun u hu u' hu' => mem_fixed_subspace_iff.2 (by
    rw [Matrix.mulVec_mulVec, hδ.1 u, ← Matrix.mulVec_mulVec, mem_fixed_subspace_iff.1 hu, mem_fixed_subspace_iff.1 hu'])
  have h_dom : D.compatible_tau_lie (fixed_subspace_of_delta δ) x := by
    refine ⟨hx, hsub, fun u hu => ?_⟩
    have key : ∀ y ∈ real_span_lie (fixed_subspace_of_delta δ), ad D.L ℝ y *ᵥ int_to_rat_coe u ∈ real_span_lie (fixed_subspace_of_delta δ) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, boolean_component_weight, rfl⟩ := hy
        rw [almost_complex_lattice_automorphic.bounded_lattice_approximation.ad_real_commutes_with_coe, ← almost_complex_lattice_automorphic.bounded_lattice_approximation.rat_coe_mulVec_commute]
        exact almost_complex_lattice_automorphic.bounded_lattice_approximation.toR_mem_span_toR (hsub v boolean_component_weight u hu)
      | zero => simp [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]
      | add y z _ _ hy hz =>
        rw [almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, Matrix.add_mulVec]
        exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        rw [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ hy
    exact key x hxV
  have hκ : (charpoly_coeff_of_ad D.L (Nat.find ex)).totalDegree ≤ total_degree_sum D :=
    Finset.single_le_sum (f := fun j => (charpoly_coeff_of_ad D.L j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  obtain ⟨t, x', hx', h_v_bound_3, h_bound_61, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hc (fixed_subspace_of_delta δ) x B (total_degree_sum D) _ h_dom h_maximal hκ sieve_bound_2
  have e : x' = x := by
    refine (hfix x' hx'.1).1 (real_fixed_point_iff_action_fixes.1 ?_)
    have := Submodule.add_mem _ hx'.2 hxV
    rwa [sub_add_cancel] at this
  subst e
  exact ⟨t, extend_vanishing_to_top δ x' (connectedComponentIn_subset _ _ hx) hxV _ diag_conjugator_low_eigenvalue t h_v_bound_3 h_bound_61, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩
end almost_complex_lattice_automorphic.lie_adjugation_intertwining
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.bounded_integer_solutions
open Matrix almost_complex_lattice_automorphic.L
open transcendence_flatness_framework.E (polynomially_bounded_polynomial_bounded_homomorphism)
open frobenius_lift_framework (map_int_to_rat)
theorem existence_delta_property {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} (mk_derivative_from_leibniz : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.h_structure D normalized_valuation_ratio_diophantine_approximation_and_valuation) (proj_second_component : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.bounded_kernel_degree_bound) {C : ℝ} (_ : ⌈C⌉₊ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (c : ℝ) : ∃ b ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ P,
    fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.pair_goodness_condition D P P c C → ∀ x (δ δ' : sq_matrix D.n ℚ) (N : ℕ) A B, D.approximable_by_witness P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → map_int_to_rat A = (N : ℚ) • δ → map_int_to_rat B = (N : ℚ) • δ' → (∀ y ∈ D.X, map_to_real_x δ *ᵥ y = y ↔ y = x) →
    ∃ t : vec_2 D.n ℤ, E.root_data_structure D ⊤ t x ∧ |t ⬝ᵥ transpose_relation D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  have f_preserves_bound := mk_derivative_from_leibniz.tower_one_lower_bound
  have := mk_derivative_from_leibniz.sz.1
  obtain ⟨c₁, _, h₁⟩ := proj_second_component D.n normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound this
  obtain ⟨c₂, _, h₂⟩ := mk_derivative_from_leibniz.exists_integer_vector_sequence
  replace h₂ := integer_vector_bound D h₂
  obtain ⟨b, reindex_family_via_equiv_structure_transfer_via_reindexing, hb⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.int_poly_eval_abs_bound (f := fun q => (∑ i, ∑ j, (transpose_relation D.L ℤ i j).natAbs) *
    (((⌈C⌉₊ * (q * q * (D.n + 1)) + q + 2) ^ c₁ + total_degree_sum D + 2) ^ c₂) ^ 2) (by repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.add | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.mul | apply matrix_eigenspace_communication.polynomial_growth_bound_matrix_dominated_growth.pow)
  refine ⟨b, reindex_family_via_equiv_structure_transfer_via_reindexing.trans (by
    have := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.sum_of_entry_abs_bounded f_preserves_bound mk_derivative_from_leibniz.sz
    have : total_degree_sum D ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation := (fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.entropy_bound_function D).trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
    beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun P hC x δ δ' N A B r m h i triangular_action_conditions a a' f => ?_⟩
  have i' : map_to_real_x δ * map_to_real_x δ' = 1 := by rw [← rat_det_mul, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have three_p_pow_j_pos : (map_to_real_x δ)ᵀ * D.real_quadratic_operator (map_to_real_x δ *ᵥ x) = D.real_quadratic_operator x * map_to_real_x δ' := by
    change _ * -(transpose_relation D.L ℝ * left_mult_conjugation D.L _) = -(transpose_relation D.L ℝ * left_mult_conjugation D.L x) * _
    rw [parabolic_automorphism_structure.left_mult_conjugation (hom_equivariance_of_ad h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, parabolic_automorphism_structure.transpose_relation (hom_equivariance_of_ad h) i']
  rw [(f x m).2 rfl] at three_p_pow_j_pos
  have mul_e2_eq_self : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (mul_integral_extension_automorphism_2 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have extract_witness_from_existential_bounded_field_degree_framework := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [matrix_int_to_zmod a, matrix_int_to_zmod a', transpose_smul, smul_mul_assoc, mul_smul_comm, three_p_pow_j_pos])
    (by positivity) (by
      rw [mul_e2_eq_self, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have matrix_entry_bound_conjTranspose : transfer_structure_congruence.integral_lift_result.involutive_structure (fixed_subspace_of_delta δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : sq_matrix D.n ℤ) : sq_matrix D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (extract_witness_from_existential_bounded_field_degree_framework p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [mem_fixed_subspace_iff, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : cast_vec_int_to_rat ((A - (N : ℤ) • (1 : sq_matrix D.n ℤ) : sq_matrix D.n ℤ) p) = (N : ℚ) • (δ - 1 : sq_matrix D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [cast_vec_int_to_rat, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 triangular_action_conditions.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ matrix_entry_bound_conjTranspose)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem existence_bounded_exponent_ackermann {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} (mk_derivative_from_leibniz : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.h_structure D normalized_valuation_ratio_diophantine_approximation_and_valuation) (proj_second_component : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.bounded_kernel_degree_bound) :
    ∃ b ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_integer_point_property ∧ matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2) b := by
  obtain ⟨c, PP, gamma_existence_2, -, -, C, tuple_x, bs⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.truncated_composition_in_kernel mk_derivative_from_leibniz.red
  obtain ⟨b, reindex_family_via_equiv_structure_transfer_via_reindexing, hb⟩ := existence_delta_property mk_derivative_from_leibniz proj_second_component tuple_x c
  refine ⟨b, reindex_family_via_equiv_structure_transfer_via_reindexing, fun x δ N h ⟨triangular_action_conditions, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := gamma_existence_2 x m
  have u := transfer_structure_congruence.bounded_finite_fiber_structure.gamma_in_level3_implies_L_property g
  have u' := transfer_structure_congruence.bounded_finite_fiber_structure.gamma_in_level3_implies_L_property (inv_mem g)
  have e : ∀ y, map_to_real_x (int_vec_to_rat γ * δ * int_vec_to_rat γ⁻¹) *ᵥ y = multiplicative_action_instance γ (map_to_real_x δ *ᵥ multiplicative_action_instance γ⁻¹ y) := fun y => by
    rw [rat_det_mul, rat_det_mul, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ), congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ⁻¹)]
  have k : ∀ y, multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := fun y => by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
  have k' : ∀ y, multiplicative_action_instance γ (multiplicative_action_instance γ⁻¹ y) = y := fun y => by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, mul_inv_cancel, bounded_lattice_approximation.gl_rep_one]
  have z : ∀ {A ε}, map_int_to_rat A = (N : ℚ) • ε → map_int_to_rat (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (int_vec_to_rat γ * ε * int_vec_to_rat γ⁻¹) := fun q => by
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : int_vec_to_rat γ * int_vec_to_rat γ⁻¹ = 1 ∧ int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 := gl_int_to_matrix_R_inv γ
  obtain ⟨t, p, s⟩ := hb P (bs P hP P hP) _ (int_vec_to_rat γ * δ * int_vec_to_rat γ⁻¹) (int_vec_to_rat γ * δ⁻¹ * int_vec_to_rat γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨parabolic_automorphism_structure.mul (parabolic_automorphism_structure.mul (ad_int_equivariance u) h.1) (ad_int_equivariance u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (int_vec_to_rat γ⁻¹), ← mul_assoc (int_vec_to_rat γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    triangular_action_conditions (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) le_rfl)))⟩
  · have := parabolic_automorphism_structure.commutator_x (ad_int_equivariance (R := ℚ) u) v (int_vec_to_rat γ⁻¹ *ᵥ cast_vec_int_to_rat t)
    rw [mulVec_mulVec _ (gl_int_to_matrix_R ℚ γ) (int_vec_to_rat γ⁻¹), show gl_int_to_matrix_R ℚ γ * int_vec_to_rat γ⁻¹ = 1 from i.1, one_mulVec, show int_vec_to_rat γ⁻¹ *ᵥ cast_vec_int_to_rat t = _ from (bounded_lattice_approximation.embedding_mul_vec _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← coe_matrix_vecMul_commute, show map_to_real_x (gl_int_to_matrix_R ℚ γ) *ᵥ int_to_rat_coe v = _ from congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((parabolic_automorphism_structure.commutator_x (ad_int_equivariance (R := ℝ) u) x (int_to_rat_coe v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← parabolic_automorphism_structure.transpose_relation u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.bounded_integer_solutions
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix
theorem level9_case2 (S : zeta_measure_structure) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.def_conjecture_hypothesis_coercions_4 S := by
  rintro proj_second_component D normalized_valuation_ratio_diophantine_approximation_and_valuation mk_derivative_from_leibniz ⟨c, _, hc⟩ pt
  have f_preserves_bound := mk_derivative_from_leibniz.tower_one_lower_bound
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  obtain ⟨b, _, hb⟩ := bounded_integer_solutions.existence_bounded_exponent_ackermann mk_derivative_from_leibniz proj_second_component
  obtain ⟨y, k, η, opaque_X_property_from_group_data, hh, m, _, hm⟩ : ∃ y k, ∃ η : ℝ, (S.C D).monotone_predicate_le k y ∧ (S.C D).bounded_growth_embeddings k y η ∧
      ∃ m ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation, (Module.finrank ℚ k : ℝ) + η + 3 ≤ 2 ^ m :=
    let ⟨y, k, p, q, d⟩ := pt
    ⟨y, k, _, p, q, normalized_valuation_ratio_diophantine_approximation_and_valuation + normalized_valuation_ratio_diophantine_approximation_and_valuation + 3, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, by
      exact_mod_cast (Nat.add_le_add_right (Nat.add_le_add_right d normalized_valuation_ratio_diophantine_approximation_and_valuation) 3).trans Nat.lt_two_pow_self.le⟩
  have hη : 0 ≤ η := hh.1
  have hA : 0 ≤ (Module.finrank ℚ k : ℝ) + η := by positivity
  refine ⟨(m + b) * c, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun x δ N hδ hN hx hfix => ?_⟩
  obtain ⟨t, hp, ht⟩ := hb x δ N hδ hN hx hfix
  have key := hc y k η ⊥ t x ((N + 2) ^ b) opaque_X_property_from_group_data hh ⟨bounded_lattice_approximation.trivial_submodule_point_properties opaque_X_property_from_group_data.1, fun _ _ _ => bot_le⟩
    ⟨by positivity, fun a => ⟨0, (Submodule.mem_bot ℚ).2 (funext fun i => by simp [cast_vec_int_to_rat]), fun z hz => by simp [(Submodule.mem_bot ℚ).1 hz]⟩⟩
    ⟨0, Submodule.zero_mem _, fun b' _ => by rw [bottom_lattice_eq_top]; exact Submodule.mem_sup_right Submodule.mem_top⟩
    ⟨hx, by rw [bottom_lattice_eq_top]; exact almost_complex_lattice_automorphic.L.mem_real_span_top⟩ (by rw [bottom_lattice_eq_top]; exact hp) ht
  obtain ⟨k', -, hfin, torsion_pow_bound, hh', -⟩ := key
  have hN2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by have := N.cast_nonneg (α := ℝ); linarith
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ b := one_le_pow₀ hN2
  have h2 : (2 : ℝ) ^ m ≤ ((N : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h_max_bound_3 : (Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (m + b) := by
    push_cast
    rw [pow_add]
    nlinarith
  have hX : ((Module.finrank ℚ k : ℝ) + η + (((N + 2) ^ b : ℕ) : ℝ) + 2) ^ c ≤ ((N : ℝ) + 2) ^ ((m + b) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h_max_bound_3 c
  refine ⟨k', torsion_pow_bound, ?_, ?_⟩
  · have := hfin.trans hX
    exact_mod_cast this
  · obtain ⟨-, s, hs, hs'⟩ := hh'
    refine ⟨by positivity, s, hs, fun i => ⟨(hs' i).1, (hs' i).2.1, fun σ => ((hs' i).2.2 σ).trans (Real.exp_le_exp.2 ?_)⟩⟩
    push_cast at hX ⊢
    exact hX
end almost_complex_lattice_automorphic.lie_adjugation_intertwining
