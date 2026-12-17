import Proofs.approximation_data_main
import Proofs.bordered_matrix_killing_form
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main.quaternionic_adjoin_extension
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form analytic_diophantine_approximation
open scoped ComplexOrder MatrixOrder
variable {D : data_bundle_almost_complex_lattice_automorphic} {y y₁ : vec_2 D.n ℝ} {u v : vec_2 D.n ℂ} {s t : ℂ}

theorem determinant_nat_abs (u v : vec_2 D.n ℂ) : fixed_subfield_def D u v = u ⬝ᵥ transpose_relation D.L ℂ *ᵥ v := toBilin'_apply' _ _ _
theorem global_lift_condition (u v : vec_2 D.n ℂ) : fixed_subfield_def D u v = fixed_subfield_def D v u := by rw [determinant_nat_abs, determinant_nat_abs, L.dot_product_symmetry]
theorem kappa_injective (h : ∀ u, fixed_subfield_def D u v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (L.M_nonsingular D.mem) (funext fun i => by
  simpa [determinant_nat_abs] using h (Pi.single i 1))
theorem property_B_monotone_in_R (a x : vec_2 D.n ℂ) : star (ad D.L ℂ a *ᵥ x) = ad D.L ℂ (star a) *ᵥ star x := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem scaled_matrix (y : vec_2 D.n ℝ) : star (unit_conjugate y) = unit_conjugate y := funext fun _ => conj_ofReal _
theorem sc_from_ack (u v : vec_2 D.n ℂ) : (fixed_subfield_def D (star u) (star v)).re = (fixed_subfield_def D u v).re := by
  rw [← conj_re (fixed_subfield_def D u v)]; simp [determinant_nat_abs, transpose_relation, mulVec, dotProduct]
theorem property_embedding_monotone_in_R (h : D.embed_right_real y *ᵥ u = s • u) : D.embed_right_real y *ᵥ star u = star s • star u := by
  rw [← star_smul, ← h, data_bundle_almost_complex_lattice_automorphic.embed_right_real, property_B_monotone_in_R, scaled_matrix]
theorem multidim_character_sum (h : D.embed_right_real y *ᵥ u = s • u) (k : D.embed_right_real y *ᵥ v = t • v) (n : s + t ≠ 0) : fixed_subfield_def D u v = 0 := by
  have := bilinear_form_ad_antisymmetry (D := D) (unit_conjugate y) u v
  rw [show ad D.L ℂ _ *ᵥ u = _ from h, show ad D.L ℂ _ *ᵥ v = _ from k, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left n
theorem map_ofReal_formula (y : vec_2 D.n ℝ) : (D.real_quadratic_operator y).map ofReal = -(transpose_relation D.L ℂ * (1 + (D.embed_right_real y * D.embed_right_real y + D.embed_right_real y * D.embed_right_real y))) := by
  rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, two_smul, L.complex_set_is_real_embedding, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_map_eq, sq]
  show ofRealHom.mapMatrix _ = _
  simp only [map_neg, map_mul, map_add, map_one]
  rfl
theorem three_p_pow_j_pos (y : vec_2 D.n ℝ) (u v : vec_2 D.n ℂ) : u ⬝ᵥ (D.real_quadratic_operator y).map ofReal *ᵥ v =
    -fixed_subfield_def D u (v + (D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ v + D.embed_right_real y *ᵥ D.embed_right_real y *ᵥ v)) := by
  simp only [map_ofReal_formula, determinant_nat_abs, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec]
theorem to_nat_primrec (h : y ∈ D.X) (e : D.embed_right_real y *ᵥ v = s • v) (i : s * s = -1) : prime_power_vanishing D y v = (fixed_subfield_def D (star v) v).re ∧ 0 ≤ (fixed_subfield_def D (star v) v).re := by
  have a : prime_power_vanishing D y v = (fixed_subfield_def D (star v) v).re := by
    rw [prime_power_vanishing, three_p_pow_j_pos, e, mulVec_smul, e, smul_smul, i]; simp
  exact ⟨a, a ▸ (le_def.1 ((L.one_over_E_positive (X_subset_of_L h).2).posSemidef.dotProduct_mulVec_nonneg v)).1⟩
variable (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula)
include hc ce
theorem param_matrix (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) (e : D.embed_right_real y₁ *ᵥ v = I • v) :
    D.embed_right_real y *ᵥ D.e2 (D.co y₁ y) *ᵥ v = I • D.e2 (D.co y₁ y) *ᵥ v := by
  obtain ⟨r1, r⟩ := rel hc ce h₁ h
  have s := shift r1
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ v = 0 :=
    W_cubed_zero (E := (D.embed_right_real y₁).mulVecLin) (W := (ad D.L ℂ (D.co y₁ y)).mulVecLin) neg_I_squared (uniform_ball (X_subset_of_L h₁)) s v
  have e : ad D.L ℂ (unit_conjugate y₁) *ᵥ v = I • v := e
  refine matrix_right_inverse (E := (D.embed_right_real y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (uniform_ball (X_subset_of_L h)) (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, L.ad_subtractive_simultaneous_diagonalization_lie, L.ad_additive_adjoint_structure_constants, L.ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.embed_right_real y *ᵥ _)) ?_
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module
theorem monotonicity_bilinear_form_eigenvalue_orthogonality (h : y ∈ D.X) (h₁ : y₁ ∈ D.X) (e : vec_2 D.n ℂ) : prime_power_vanishing D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ prime_power_vanishing D y (D.pm y *ᵥ e) := by
  obtain ⟨β, hβ, -, x⟩ := theta_proportionality hc ce h₁ h
  have r := (rel hc ce h₁ h).1
  have w_of_EE_identity := J_pm_eigenvalue (X_subset_of_L h₁) (D.e2 (-D.co y₁ y) *ᵥ e)
  have bound_iterated := property_embedding_monotone_in_R w_of_EE_identity
  have u1 := J_pm_eigenvalue (X_subset_of_L h) e
  have h_proj_onto_lie : star (-I) = I := by simp
  have h_star_i : star I = -I := by simp
  rw [h_proj_onto_lie] at bound_iterated
  have germ_valuation_axioms := param_matrix hc ce h₁ h bound_iterated
  have n : fixed_subfield_def D (D.e2 (D.co y₁ y) *ᵥ star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y *ᵥ e) =
      fixed_subfield_def D (star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) := by
    rw [bilinear_form_pm_conjugate y, fixes_I_eigenvector germ_valuation_axioms, bilinear_form_pm_conjugate y₁, fixes_I_eigenvector bound_iterated]
    generalize star (D.pm y₁ *ᵥ _) = b
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, L.ad_negation_simultaneous_diagonalization_lie, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mul_neg, neg_mulVec, ← mulVec_mulVec, map_add, map_smul,
      map_neg, bilinear_form_ad_antisymmetry, neg_neg, LinearMap.add_apply, LinearMap.smul_apply]
  have a : ad D.L ℂ (unit_conjugate β) = (2 : ℂ)⁻¹ • (ad D.L ℂ (D.co y₁ y) + ad D.L ℂ (star (D.co y₁ y))) := by
    rw [← L.ad_additive_adjoint_structure_constants, ← L.ad_smul_linear_bilinear_symplectic_bounds, x, Lie.evaluated_family_in_kernel, star_add, star_smul, scaled_matrix, scaled_matrix, h_star_i]
    exact congrArg _ (by module)
  rw [(to_nat_primrec h₁ w_of_EE_identity neg_I_squared).1, (to_nat_primrec h u1 neg_I_squared).1]
  generalize D.pm y₁ *ᵥ _ = w, D.pm y *ᵥ e = u at *
  generalize D.co y₁ y = ξ at *
  obtain ⟨k, hk⟩ : ∃ k, ad D.L ℂ ξ *ᵥ star w = k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ k = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (2 : ℂ)⁻¹ • ad D.L ℂ (star ξ) *ᵥ k = d := ⟨_, rfl⟩
  have matrix_right_inverse : D.embed_right_real y₁ *ᵥ k = (0 : ℂ) • k := by
    rw [← hk, data_bundle_almost_complex_lattice_automorphic.embed_right_real, shift r, show ad D.L ℂ _ *ᵥ star w = _ from bound_iterated, mulVec_smul]; module
  have c1 : D.embed_right_real y₁ *ᵥ c = -I • c := by
    rw [← hc, mulVec_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, shift r, show ad D.L ℂ _ *ᵥ k = _ from matrix_right_inverse, mulVec_smul]; module
  have d1 : D.embed_right_real y₁ *ᵥ d = I • d := by
    rw [← hd, mulVec_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, shift (property_embedding_monotone_in_R r), show ad D.L ℂ _ *ᵥ k = _ from matrix_right_inverse, mulVec_smul, h_proj_onto_lie]; module
  have B : D.e2 ξ *ᵥ star w = star w + k + c := by
    rw [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, hk, hc]
  have ack_monotone_add : ad D.L ℂ (unit_conjugate β) *ᵥ k = c + d := by rw [a, smul_mulVec, add_mulVec, smul_add, hc, hd]
  have p1 := (le_def.1 ((L.one_over_E_positive hβ.2).posSemidef.dotProduct_mulVec_nonneg k)).1
  have matrix_left_inverse : ∀ z, fixed_subfield_def D (star k) (D.embed_right_real y₁ *ᵥ z) = 0 := fun z => by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, bilinear_form_ad_antisymmetry, show ad D.L ℂ _ *ᵥ star k = _ from property_embedding_monotone_in_R matrix_right_inverse]; simp
  rw [show (Lie.neg_j_times_tau D.L y₁ * (1 - ad D.L ℝ β ^ 2) : sq_matrix D.n ℝ).map ofReal = (D.real_quadratic_operator y₁).map ofReal * (1 - ad D.L ℂ (unit_conjugate β) * ad D.L ℂ (unit_conjugate β)) by
    rw [ad_map_eq, sq]
    show ofRealHom.mapMatrix _ = _
    simp only [map_sub, map_mul, map_one]
    rfl, ← mulVec_mulVec, three_p_pow_j_pos, map_add, map_add, matrix_left_inverse, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, bilinear_form_ad_antisymmetry, ack_monotone_add, ← scaled_matrix β, ← property_B_monotone_in_R, ack_monotone_add] at p1
  have etale_lifting := property_embedding_monotone_in_R germ_valuation_axioms
  rw [h_star_i] at etale_lifting
  have p2 := (to_nat_primrec h (v := u - star (D.e2 ξ *ᵥ star w)) (by rw [mulVec_sub, u1, etale_lifting, smul_sub]) neg_I_squared).2
  have two_pow_le_ack_three := (to_nat_primrec h₁ d1 I_mul_I).2
  have q := sc_from_ack u (D.e2 ξ *ᵥ star w)
  rw [global_lift_condition u, n] at q
  rw [star_sub, star_star, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, n, sub_re, sub_re, sub_re, q,
    global_lift_condition (D.e2 ξ *ᵥ star w), B] at p2
  have i_two_ge_one : I + I ≠ 0 := by simp [← two_mul]
  have inv_gamma_mul_eq_one : -I + -I ≠ 0 := by simp [← two_mul]
  simp only [star_add, star_star, map_add, LinearMap.add_apply, global_lift_condition w (star w), multidim_character_sum w_of_EE_identity matrix_right_inverse (by simp), multidim_character_sum w_of_EE_identity c1 inv_gamma_mul_eq_one, multidim_character_sum (property_embedding_monotone_in_R matrix_right_inverse) bound_iterated (by simp),
    multidim_character_sum (property_embedding_monotone_in_R matrix_right_inverse) c1 (by simp), multidim_character_sum (property_embedding_monotone_in_R c1) bound_iterated (h_proj_onto_lie.symm ▸ i_two_ge_one), multidim_character_sum (property_embedding_monotone_in_R c1) matrix_right_inverse (by simp), multidim_character_sum (property_embedding_monotone_in_R c1) d1 (h_proj_onto_lie.symm ▸ i_two_ge_one),
    multidim_character_sum (property_embedding_monotone_in_R d1) c1 (h_star_i.symm ▸ inv_gamma_mul_eq_one), add_re, sub_re, neg_re, zero_re] at p1 p2
  linarith
theorem hensel_lemma_holds : transfer_principle_theta_series_lie_algebra := fun D y h y₁ h₁ e => by
  have := to_nat_primrec h (J_pm_eigenvalue (X_subset_of_L h) e) neg_I_squared
  linarith [monotonicity_bilinear_form_eigenvalue_orthogonality hc ce h h₁ e, this.1, this.2]

omit hc ce in
theorem poly_size_bound {n : ℕ} {Q W Z : sq_matrix n ℂ} (q : Q.PosDef) (e : Zᴴ * Q * Z = Q * W) (t : W.trace = 0) : Z = 0 := by
  obtain ⟨B, b, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 q.isStrictlyPositive
  obtain ⟨B', bound_iterated⟩ := b.exists_right_inv
  have k_leq_R_bound := mul_eq_one_comm.1 bound_iterated
  have card_le_two_pow_T : B'ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, bound_iterated, conjTranspose_one]
  rw [star_eq_conjTranspose] at e
  have : B * Z * B' = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [conjTranspose_mul, conjTranspose_mul, show B'ᴴ * (Zᴴ * Bᴴ) * (B * Z * B') = B * W * B' by
      linear_combination (norm := noncomm_ring) B'ᴴ * e * B' + card_le_two_pow_T * B * W * B', trace_mul_comm, ← mul_assoc, k_leq_R_bound, one_mul, t])
  linear_combination (norm := noncomm_ring) B' * this * B - k_leq_R_bound * Z * B' * B - Z * k_leq_R_bound
theorem mid (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : galois_descent_framework.central_idempotent_axioms) : idempotent_exists := fun D => by
  obtain ⟨E, i, -⟩ := term_soudpy D
  obtain ⟨e1, e2, -⟩ := central_idempotent_axioms_conclusion D E i
  have g_inverse_lipschitz : ∀ A : sq_matrix D.n ℂ, (∀ y ∈ D.X, A *ᵥ unit_conjugate y = 0) → A * E.map ofReal = 0 := fun A h => Matrix.ext_of_mulVec_single fun j => by
    rw [← mulVec_mulVec, zero_mulVec, show (Pi.single j 1 : vec_2 D.n ℂ) = unit_conjugate (Pi.single j 1) from funext fun k => by
      simp [unit_conjugate, Pi.single_apply, apply_ite ofReal], ← L.mat_vec_mul_commutes_real_embedding]
    exact (Submodule.span_le (p := LinearMap.ker ((A.mulVecLin.restrictScalars ℝ).comp (real_to_complex_linear_map_simultaneous_diagonalization_lie _)))).2 h (i.2 _).1
  have eventually_property_c_at_top : (E.map ofReal)ᴴ = (E.map ofReal)ᵀ := Matrix.ext fun _ _ => conj_ofReal _
  have exp_decay_factor : E.map ofReal * E.map ofReal = E.map ofReal := (map_mul ofRealHom.mapMatrix E E).symm.trans (congrArg _ e1)
  have h_wronskian_commute : E.map ofReal * D.embed_right_real D.y₀ = D.embed_right_real D.y₀ := (e2 _).1.trans (by rw [← L.mat_vec_mul_commutes_real_embedding, i.1 _ y0_in_X_adjoint_action_invariant_subspace]; rfl)
  generalize E.map ofReal = E at *
  have cm : ∀ x, E * ad D.L ℂ x = ad D.L ℂ x * E := fun x => (e2 x).1.trans (e2 x).2.symm
  have vec_to_int : E * D.embed_right_real D.y₀ = D.embed_right_real D.y₀ * E := cm _
  refine ⟨1 - E, _, by linear_combination (norm := noncomm_ring) exp_decay_factor, fun x => by rw [sub_mul, mul_sub, cm, one_mul, mul_one],
    by rw [sub_mul, h_wronskian_commute, one_mul, sub_self], nonsing_inv_mul _ (Ne.isUnit fun d => ?_)⟩
  obtain ⟨x, x0, z⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ v, D.pm D.y₀ *ᵥ v + D.filter_add_step D.y₀ *ᵥ v = -(D.embed_right_real D.y₀ *ᵥ D.embed_right_real D.y₀ *ᵥ v) := fun v => by rw [pm_commutes_with_group_action, decomposition_anticommutation_and_eigenvalue_decomposition]; module
  have t : ∀ u, (D.pm D.y₀ * ad D.L ℂ u * D.pm D.y₀ * ad D.L ℂ x).trace + fixed_subfield_def D u ((1 - E) *ᵥ x) +
      2⁻¹ * fixed_subfield_def D u (D.embed_right_real D.y₀ *ᵥ D.embed_right_real D.y₀ *ᵥ x) = 0 := fun u => by
    have := congrArg (fixed_subfield_def D u) z
    rw [sub_mulVec, add_mulVec, smul_mulVec, add_mulVec, pp, map_sub, map_add, map_smul, map_neg, map_zero, determinant_nat_abs, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (L.M_nonsingular D.mem).isUnit] at this
    rw [← this, smul_neg, sub_neg_eq_add]
    congr 2
    simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, mulVec, of_apply,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have cp : ∀ A, D.embed_right_real D.y₀ * A = A * D.embed_right_real D.y₀ → D.pm D.y₀ * A = A * D.pm D.y₀ := fun A (h : Commute _ _) =>
    (((h.smul_left I).sub_left (h.pow_left 2)).smul_left _ : Commute _ _)
  have jp : D.embed_right_real D.y₀ * D.pm D.y₀ = -I • D.pm D.y₀ := L.matrix_bilinear_form_injective fun u v => by rw [← mulVec_mulVec, J_pm_eigenvalue D.mem, smul_mulVec]
  have pj := (cp _ rfl).trans jp
  have ring_int_embedding : D.embed_right_real D.y₀ *ᵥ x = 0 := kappa_injective fun u => by
    have := t (ad D.L ℂ (unit_conjugate D.y₀) *ᵥ u)
    rw [L.ad_antisymmetry_lie_algebra_adjoint_properties, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real, mul_sub, sub_mul, ← mul_assoc, pj, mul_assoc _ (_ * _), mul_assoc _ (D.embed_right_real _), jp, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_assoc (D.pm _), sub_self, zero_mul, trace_zero, data_bundle_almost_complex_lattice_automorphic.embed_right_real, global_lift_condition (_ *ᵥ u), global_lift_condition (_ *ᵥ u), bilinear_form_ad_antisymmetry, bilinear_form_ad_antisymmetry,
      uniform_ball D.mem, mulVec_mulVec, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real, mul_sub, ← vec_to_int, h_wronskian_commute, global_lift_condition (-_)] at this
    simpa using this
  have action_preserves_C : ∀ x, D.embed_right_real D.y₀ *ᵥ x = 0 → D.embed_right_real D.y₀ * ad D.L ℂ x = ad D.L ℂ x * D.embed_right_real D.y₀ := fun x h =>
    sub_eq_zero.1 ((L.ad_antisymmetry_lie_algebra_adjoint_properties _ x).symm.trans ((congrArg _ h).trans L.ad_zero_simultaneous_diagonalization_lie))
  have a1 := action_preserves_C x ring_int_embedding
  have a2 := action_preserves_C (star x) (by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← scaled_matrix, ← property_B_monotone_in_R, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real, ring_int_embedding, star_zero])
  have h0 : ∀ a, (ad D.L ℂ a)ᴴ * transpose_relation D.L ℂ = -(transpose_relation D.L ℂ * ad D.L ℂ (star a)) := fun a =>
    (congrArg (· * _) (by ext p q; simp [ad, Matrix.sum_apply])).trans (L.ad_transpose_anti_commute _)
  have h1 : (D.embed_right_real D.y₀)ᴴ * transpose_relation D.L ℂ = -(transpose_relation D.L ℂ * D.embed_right_real D.y₀) := by rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, h0, scaled_matrix]
  have h2 : (D.pm D.y₀ + (1 - E))ᴴ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * (D.pm D.y₀ + (1 - E)) := by
    have : Eᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * E := L.matrix_bilinear_form_injective fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, L.ad_trace_bilinear_form, L.ad_trace_bilinear_form, ← (e2 u).2, ← (e2 v).1, mul_assoc]
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, sq, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_one, eventually_property_c_at_top, add_mul, sub_mul,
      mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, h1, this, mul_neg, ← mul_assoc _ (transpose_relation D.L ℂ), neg_mul, neg_neg]
    simp
  have term_soudpy : E * D.pm D.y₀ = D.pm D.y₀ := by simp only [data_bundle_almost_complex_lattice_automorphic.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, h_wronskian_commute]
  have perm_cond_apply := (cp E vec_to_int.symm).trans term_soudpy
  have id := L.pm_idempotent (D := D) D.mem
  have tr := t (star x)
  rw [ring_int_embedding, mulVec_zero, map_zero, mul_zero, add_zero, determinant_nat_abs, L.ad_trace_bilinear_form, sub_mulVec, one_mulVec, L.ad_subtractive_simultaneous_diagonalization_lie, ← (e2 x).2, ← trace_add] at tr
  have p1 := cp _ a1
  have p2 := cp _ a2
  have h3 := h0 x
  have q_bracket_bound := cm x
  have pm_identity := cm (star x)
  have z0 : ad D.L ℂ x * (D.pm D.y₀ + (1 - E)) = 0 := by
    refine poly_size_bound (L.one_over_E_positive (M := D.real_quadratic_operator D.y₀) D.mem.2) ?_ ((trace_neg _).trans (neg_eq_zero.2 tr))
    have h_j_is_prime := cp _ rfl
    rw [map_ofReal_formula, conjTranspose_mul]
    generalize ad D.L ℂ x = A, ad D.L ℂ (star x) = A', D.embed_right_real D.y₀ = J, D.pm D.y₀ = P, transpose_relation D.L ℂ = K at *
    have c1 : Commute (P + (1 - E)) (A' * (1 + (J * J + J * J)) * A) := by
      have : ∀ X, P * X = X * P → E * X = X * E → Commute (P + (1 - E)) X := fun X (a : Commute _ _) (b : Commute _ _) =>
        a.add_left ((Commute.one_left X).sub_left b)
      have j := (this J h_j_is_prime vec_to_int).mul_right (this J h_j_is_prime vec_to_int)
      exact ((this _ p2 pm_identity).mul_right ((Commute.one_right _).add_right (j.add_right j))).mul_right (this _ p1 q_bracket_bound)
    have c2 : Commute A' (1 + (J * J + J * J)) :=
      have j := (Commute.symm a2).mul_right (Commute.symm a2)
      (Commute.one_right _).add_right (j.add_right j)
    have abs_le_one_cases : (P + (1 - E)) * (P + (1 - E)) = P + (1 - E) := by linear_combination (norm := noncomm_ring) id + exp_decay_factor - term_soudpy - perm_cond_apply
    have main_result_step_three : P * A' * P * A + A' * (A - A * E) = A' * A * (P + (1 - E)) := by
      linear_combination (norm := noncomm_ring) p2 * P * A + A' * id * A + A' * p1
    rw [main_result_step_three]
    generalize P + (1 - E) = N, 1 + (J * J + J * J) = T at *
    linear_combination (norm := noncomm_ring) -(Nᴴ * h3 * T * A * N) + h2 * A' * T * A * N + K * c1.eq * N + K * A' * T * A * abs_le_one_cases +
      K * c2.eq * A * N
  have integer_matrix_one : ad D.L ℂ x * D.pm D.y₀ = 0 := by
    linear_combination (norm := noncomm_ring) z0 * D.pm D.y₀ - ad D.L ℂ x * id + ad D.L ℂ x * term_soudpy
  have total_scale : ∀ v, ad D.L ℂ x *ᵥ D.filter_add_step D.y₀ *ᵥ v = 0 := fun v => kappa_injective fun u => by
    rw [bilinear_form_ad_antisymmetry, global_lift_condition, ← bilinear_form_pm_conjugate, mulVec_mulVec, p1, integer_matrix_one, zero_mulVec, map_zero, neg_zero]
  refine x0 (L.ad_trivial_kernel D.mem ?_)
  have power_p_minus_one_in_closure := g_inverse_lipschitz (ad D.L ℂ x) fun y h => by
    obtain ⟨β, b, rfl, -⟩ := theta_proportionality hc ce y0_in_X_adjoint_action_invariant_subspace h
    have k : ad D.L ℂ x *ᵥ unit_conjugate β = 0 := by
      have := congrArg (ad D.L ℂ x *ᵥ ·) (pp (unit_conjugate β))
      simp only [mulVec_add, total_scale, mulVec_mulVec _ _ (D.pm _), integer_matrix_one, zero_mulVec, add_zero, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_action_on_embedded, pp_characterization.1 b.1] at this
      rwa [embed_real_eq_complex_map, map_neg, neg_neg, eq_comm] at this
    have c : ad D.L ℂ x * ad D.L ℂ (unit_conjugate β) = ad D.L ℂ (unit_conjugate β) * ad D.L ℂ x :=
      sub_eq_zero.1 ((L.ad_antisymmetry_lie_algebra_adjoint_properties x _).symm.trans ((congrArg _ k).trans L.ad_zero_simultaneous_diagonalization_lie))
    have n := congrArg ofRealHom.mapMatrix (nonsing_inv_mul _ (lift_mul_invariance b).isUnit)
    rw [Lie.epsilon_lift, L.mat_vec_mul_commutes_real_embedding, mulVec_mulVec]
    show (_ * ofRealHom.mapMatrix _) *ᵥ _ = _
    simp only [map_mul, map_sub, map_add, map_one, ← ad_map_eq] at n ⊢
    have n' := mul_eq_one_comm.1 n
    generalize ofRealHom.mapMatrix (1 - ad D.L ℝ β)⁻¹ = N at *
    rw [show ad D.L ℂ x * (N * (1 + ad D.L ℂ (unit_conjugate β))) = N * (1 + ad D.L ℂ (unit_conjugate β)) * ad D.L ℂ x by
      linear_combination (norm := noncomm_ring) -(n * ad D.L ℂ x * N * (1 + ad D.L ℂ (unit_conjugate β))) + N * c * N * (1 + ad D.L ℂ (unit_conjugate β)) +
        N * ad D.L ℂ x * n' * (1 + ad D.L ℂ (unit_conjugate β)) + N * c, ← mulVec_mulVec, L.ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℂ _ *ᵥ x = _ from ring_int_embedding, neg_zero, mulVec_zero]
  linear_combination (norm := noncomm_ring) z0 - integer_matrix_one + power_p_minus_one_in_closure

end fast_growing_bounds_algebraic.approximation_data_main.quaternionic_adjoin_extension
