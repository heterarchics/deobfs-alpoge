import Proofs.adjoint_nilpotent_bilinear
import Proofs.height_growth_bounded

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N.special_point_condition
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L
open NormedSpace (exp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} (N : Fin m → vec_2 D.n ℤ)

theorem integer_matrix_norm_bound (z : Fin m → ℂ) : (∑ j, z j • fun i => (N j i : ℂ)) =
    unit_conjugate (∑ j, (z j).re • int_to_rat_coe (cast_vec_int_to_rat (N j))) + I • unit_conjugate (∑ j, (z j).im • int_to_rat_coe (cast_vec_int_to_rat (N j))) :=
  funext fun i => Complex.ext (by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]) (by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat])
theorem gamma_in_level3_implies (t : Fin m → ℝ) : (∑ j, (I * t j) • fun i => (N j i : ℂ)) = I • unit_conjugate (∑ j, t j • int_to_rat_coe (cast_vec_int_to_rat (N j))) :=
  funext fun i => Complex.ext (by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]) (by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat])
theorem ad_compat_cast (x : vec_2 D.n ℤ) : ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat x)) = (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ x) :=
  Matrix.ext fun p q => by
    simp only [ad, int_to_rat_coe, cast_vec_int_to_rat, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id, Rat.cast_intCast]

variable {N} {x₀ E w : vec_2 D.n ℝ} (M : matrix_entrywise_differentiable_analytic_growth_bounds_2 D) (m0 : x₀ ∈ D.X) (T : A.principal_element_conditions (witt_vector_twist D x₀) x₀ E w)
include M m0 T
theorem sum_bounded_by_next_growth {a b c : vec_2 D.n ℝ} (ha : a ∈ A.ev w 2) (hb : b ∈ A.ev w 2) (hc : c ∈ A.ev w 2) :
    ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 ∧ ad D.L ℂ (unit_conjugate a) * ad D.L ℂ (unit_conjugate b) * ad D.L ℂ (unit_conjugate c) = 0 := by
  have : ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 := mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact T.uniform_ball (M.theorem_combining_ld_tb x₀ m0) ha hb hc v)
  have k := congrArg ofRealHom.mapMatrix this
  rw [map_mul, map_mul, map_zero] at k
  rw [ad_complex_lifts_real, ad_complex_lifts_real, ad_complex_lifts_real]
  exact ⟨this, k⟩

variable (hN : ∀ j, int_to_rat_coe (cast_vec_int_to_rat (N j)) ∈ A.eigenvalue_bound_set (iterate_f_bound D) (witt_vector_twist D x₀) x₀ w 0)
include hN
theorem mapped_G_satisfies_condition (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.ad_orthogonality (hN i).1 (hN j).1
  have b := (sum_bounded_by_next_growth M m0 T (hN i).1 (hN j).1 (hN k).1).1
  rw [ad_compat_cast, ad_compat_cast, ad_compat_cast, ← map_mul, ← map_mul] at b
  rw [ad_compat_cast, show int_to_rat_coe (cast_vec_int_to_rat (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (h_mu_property : ∀ x ∈ D.X, ∀ Y ∈ A.eigenvalue_bound_set (iterate_f_bound D) (witt_vector_twist D x₀) x₀ w 0, ∃ y, D.structure_morphism_data (I • unit_conjugate Y) x y ∧
  A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D x) (y + (2 : ℝ)⁻¹ • Y) (y + (2 : ℝ)⁻¹ • Y) ≤ B)
include h_mu_property
theorem to_nat_primrec (ev : matrix_exp_properties) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.structure_morphism_data (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • int_to_rat_coe (cast_vec_int_to_rat (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j).1
  have b := A.cone_nonneg_combination_closed hN h
  rw [integer_matrix_norm_bound]
  generalize ∑ j, (z j).re • int_to_rat_coe (cast_vec_int_to_rat (N j)) = S at a
  generalize ∑ j, (z j).im • int_to_rat_coe (cast_vec_int_to_rat (N j)) = Y at b
  obtain ⟨y, k, -⟩ := h_mu_property x hx Y b
  have c : ad D.L ℂ (unit_conjugate S) *ᵥ unit_conjugate Y = 0 := (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie S Y).trans ((congrArg unit_conjugate (T.ad_orthogonality a b.1)).trans (map_zero (real_to_complex_linear_map_simultaneous_diagonalization_lie _)))
  have e : D.e2 (unit_conjugate S + I • unit_conjugate Y) = D.e2 (unit_conjugate S) * D.e2 (I • unit_conjugate Y) := (congrArg truncated_expansion (ad_additive_adjoint_structure_constants _ _)).trans (truncated_expansion_additive
    (sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, mulVec_smul, c, smul_zero, ad_zero_simultaneous_diagonalization_lie]))
    (by simp only [ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, (sum_bounded_by_next_growth M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, (sum_bounded_by_next_growth M m0 T a a b.1).2, smul_zero]))
  have := lift_frame_iff (g := D.e2 (I • unit_conjugate Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (sum_bounded_by_next_growth M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem extract_witness_from_existential_bounded_field_degree_framework (property_N : structural_axioms) (three_p_pow_j_pos : uniform_positivity_on_compact) {K : Set (vec_2 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.structure_morphism_data (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := three_p_pow_j_pos D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b := A.cone_nonneg_combination_closed hN h
  obtain ⟨y', k', q⟩ := h_mu_property x (cp.2 hx) _ b
  rw [gamma_in_level3_implies] at k
  obtain rfl := (((property_N D).2.2 x (cp.2 hx)).2.2.2 _ y ((property_N D).1 _ (by
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_pow, pow_three' (ad D.L ℂ _), (sum_bounded_by_next_growth M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rw [twisted_bilinear_form_eval] at q
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • int_to_rat_coe (cast_vec_int_to_rat (N j)) from
    funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

omit M m0 T hN h_mu_property
theorem cast_om_to_real (s2 : matrix_quadratic_form_bounds.extended_structure_polynomial_ring_hom_triangulation) (property_N : structural_axioms) (sp : sl2_decomposition_existence) (sl : rational_basis_decomposition) (tr : step_two_vanishing_transfer) (ev : matrix_exp_properties) (lt : LT) (three_p_pow_j_pos : uniform_positivity_on_compact) (cn : image_density_property) :
    matrix_entrywise_analytic_complex_structure_analytic_matrices.ultrafilter_limit_existence := fun D P c U y₁ 𝒰 c0 fiber_norm_scaling h => by
  have M : matrix_entrywise_differentiable_analytic_growth_bounds_2 D := good_dim sp sl tr ev lt
  obtain ⟨φ, R⟩ := scaling_factor_existence (D := D)
  obtain ⟨bs, χ, C, fin24_to_fin4_integer_table, h0, gamma_existence_2⟩ := truncated_composition_in_kernel s2 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, z0, T, bracket_c_a_zero, monomial_to_poly, v0, vr, fin_n_vector, hs, h_mu_property, fin⟩ := M.subpolynomial_counting_bound bs 𝒰 c0 h0 (S := real_span_lie U) (sub_implies_lie_sub fiber_norm_scaling.2.1)
    (ad_real_span_closure fiber_norm_scaling.2.2) (h.mono fun y k => ⟨k.1.1, k.1.2, gamma_existence_2 y k.2⟩) R fin24_to_fin4_integer_table
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := T.theta_proportionality (M.theorem_combining_ld_tb x₀ m0) rfl bracket_c_a_zero
  have cp : IsCompact (D.shifted_set U y₁ ∩ Metric.closedBall x₀ 1) ∧ D.shifted_set U y₁ ∩ Metric.closedBall x₀ 1 ⊆ D.X :=
    ⟨(isCompact_closedBall x₀ 1).inter_left (M.cl.inter ((real_span_lie U).closed_of_finiteDimensional.preimage
      (continuous_sub_right y₁))), fun _ k => k.1.1⟩
  have k : ∀ U', U ≤ U' → ∃ a : D.cone_data_approximation_admissibility, a.K = D.shifted_set U y₁ ∩ Metric.closedBall x₀ 1 ∧ ∃ (k : Fin a.m → ℕ)
      (c : Fin a.m → vec_2 D.n ℝ →ₗ[ℝ] ℝ), (∀ j, cast_vec_int_to_rat (a.N j) ∈ U' ∧ int_to_rat_coe (cast_vec_int_to_rat (a.N j)) ∈ A.ev w 2) ∧
      (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ V (k j) ⊓ real_span_lie U', c j v = 0) ∧
      ∀ v ∈ V r ⊓ real_span_lie U', v = ∑ j, c j v • int_to_rat_coe (cast_vec_int_to_rat (a.N j)) := fun U' le => by
    have e : ∀ k, real_span_lie (block_extract_lower_right (V k) ⊓ U') = V k ⊓ real_span_lie U' := fun k => by rw [real_span_inf, comap_restrict_scalars_eq_self (fin_n_vector k)]
    obtain ⟨m, N, k, c, a1, a2, a3⟩ := cn _ r (fun k => block_extract_lower_right (V k) ⊓ U') s O (fun _ _ u _ v => ⟨monomial_to_poly u v.1, v.2⟩)
      (le_bot_iff.1 (real_span_mono.1 ((e 0).le.trans (inf_le_left.trans (v0.le.trans bot_le))))) fun i u =>
        ⟨(e _).ge ⟨(hs i u).1.1, real_span_mono.2 le (hs i u).1.2⟩, fun n => (hs i u).2.1 ((e _).le n).1, (hs i u).2.2.1⟩
    have hN : ∀ j, int_to_rat_coe (cast_vec_int_to_rat (N j)) ∈ A.eigenvalue_bound_set (iterate_f_bound D) (witt_vector_twist D x₀) x₀ w 0 := fun j =>
      let ⟨t, t0, u⟩ := (a2 j).2.2.1
      (hs _ (a2 j).1).2.2.2 _ (a2 j).2.1.1 t t0 u
    exact ⟨⟨m, N, _, cp, a1, mapped_G_satisfies_condition M m0 T hN, to_nat_primrec M m0 T hN h_mu_property ev, extract_witness_from_existential_bounded_field_degree_framework M m0 T hN h_mu_property property_N three_p_pow_j_pos cp⟩, rfl, k, c,
      fun j => ⟨(a2 j).2.1.2, (hN j).1⟩, fun j => ⟨(a2 j).1, (a2 j).2.2.2.1, fun v u => (a2 j).2.2.2.2 v ((e _).ge u)⟩,
      fun v u => a3 v ((e _).ge u)⟩
  obtain ⟨a, k_le_pred_submodule, preserves_mem, action_preserves_C, a1, a2, a3⟩ := k U le_rfl
  obtain ⟨b, -, -, tuple_x, bound_iterated, -, card_le_two_pow_T⟩ := k ⊤ le_top
  have nb := Metric.closedBall_mem_nhds x₀ one_pos
  refine ⟨a, b, x₀, (2 : ℝ)⁻¹ • w, ⟨⟨m0, (pp_membership_iff (X_mem_domain_of_L m0)).2 p1⟩, ?_, mulVec_injective (funext fun v => ?_), fun v =>
    (two_pow_le_ack_three v).trans ⟨fun u => ?_, fun u => Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (bound_iterated j).2) u⟩⟩,
    fun j => (a1 j).imp_right (two_pow_le_ack_three _).2, k_le_pred_submodule.le.trans Set.inter_subset_left, k_le_pred_submodule.ge ⟨⟨m0, z0⟩, mem_of_mem_nhds nb⟩,
    k_le_pred_submodule ▸ inter_mem_nhdsWithin _ nb, fun R O' o => (fin _ preserves_mem action_preserves_C a2 R _ (inter_mem o nb)).mono
      fun y ⟨x, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, Y, u4, h_snd_bound, h_inv_pow6_lower⟩ => ⟨x, ⟨u1.1, k_le_pred_submodule.ge ⟨⟨double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩, u1.2⟩⟩, _, h_snd_bound, ?_⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact pow_four_le_two_pow v
  · rw [card_le_two_pow_T v ⟨vr.ge u, mem_real_span_top⟩]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, gamma_in_level3_implies, ← a3 Y u4]
    exact h_inv_pow6_lower

end almost_complex_lattice_automorphic.N.special_point_condition
