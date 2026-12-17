import Proofs.graded_pair_algebra

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.theta_transformation_determinant_condition
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S automorphic_transfer_framework.ideal_saturation_main_theorems
open matrix_quadratic_form_bounds (triplet_structure matrix_over Lie multiplicative_submultiplicative cast_to_complex symm_implies approx_mod_integer valid_params_probabilistic_independence_bounds omega_is_good rational_theta_series)
open theta_series_lie_algebra (extended_siegel_domain co star_preserves_lie_bracket fixes_low_vectors combine_integrals main_structural_conditions_theta_series_lie_algebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m M : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {Γ : Subgroup (gl_int n)}

theorem elementary_theta_trivial (f : matrix_quadratic_form_bounds.height_machine_full_bundle) {γ : multiplicative_submultiplicative g} {σ : triplet_structure g} (h : approx_mod_integer 4 γ.1 1) (m : σ ∈ symm_implies g) (k : matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 σ = σ) : γ = 1 := by
  have z : ∀ A ∈ (⊥ : Lie g), A = 0 := fun A => (LieSubalgebra.mem_bot _).1
  have b : matrix_quadratic_form_bounds.real_span_lie (⊥ : Lie g) ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨A, p, rfl⟩; simp [z A p])
  have w : matrix_quadratic_form_bounds.shifted_set ⊥ σ = {σ} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨m, by simp⟩, fun x p => (f.complexification_tensor_lift g).2.1 p.1 m (sub_eq_zero.1 (b p.2))⟩
  have c := fun A => (f.ring_of_integers g ⊥ σ γ ⟨⟨m, fun A p => by simp [z A p, matrix_quadratic_form_bounds.anti_commutes_with_J], fun A p => by simp [z A p, matrix_quadratic_form_bounds.toR]⟩, fun _ _ => bot_le⟩
    (by rw [w, Set.image_singleton, k])).2 (.inl h) A fun A p => by simp [z A p]
  obtain ⟨t, ht⟩ := mem_range_scalar_iff_commute_single'.2 fun i j => (c (single i j 1)).symm
  have s : omega_is_good γ.1 * J _ ℚ * (omega_is_good γ.1)ᵀ = J _ ℚ := ((f.gram_det_bounds g).2.1 γ).1
  rw [c (J _ ℚ), show (omega_is_good γ.1)ᵀ = omega_is_good γ.1 by rw [← ht]; exact diagonal_transpose _] at s
  have s2 : omega_is_good (γ * γ).1 = omega_is_good (1 : multiplicative_submultiplicative g).1 := by
    have := congrArg (J _ ℚ * ·) s
    simp only [← mul_assoc, J_squared] at this
    rw [diagonal_mul_2, diagonal_one_root_group_frobenius]; simpa using this
  have cancellation_mod_three : γ.1 ^ 2 = 1 := (sq _).trans (Matrix.map_injective Int.cast_injective s2)
  exact Subtype.ext (mulVec_injective (funext fun v =>
    (f.connected_component_subgroup_3 _ γ.1 v 2 h two_pos (by rw [cancellation_mod_three, one_mulVec])).trans (one_mulVec v).symm))
theorem determinant_of_identity_is_zero (a : main_hypotheses_bundle_automorphic_transfer_framework_3) : theta_series_lie_algebra.siegel_parabolic_covering.derivation_basis_structure := ⟨a.G.f.gram_det_bounds, a.G.f.diff_order_2, a.l.seminorm_axioms_2, a.l.symplectic_embedding_axioms_2, a.l.orbit_decomposition_axioms_2, a.l.complex_conjugation_axioms_2⟩
theorem uniform_valuation_injectivity (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {β : multiplicative_submultiplicative (g + r)} {T} (p : fixes_low_vectors β) (h : approx_mod_integer 4 (theta_series_lie_algebra.submatrix_top_left_sum_type β.1) 1) (m : T ∈ extended_siegel_domain g r) (k : matrix_quadratic_form_bounds.multiplicative_action_instance β.1 T = T) :
    β = 1 := by
  have H := determinant_of_identity_is_zero a
  obtain ⟨γ, b, c, d⟩ := H.c_vertex_element p
  obtain rfl : γ = 1 := elementary_theta_trivial (σ := theta_series_lie_algebra.delta_i T) a.G.f (H.top_left_block_equals_original d ▸ h) m.2 ((H.tau_projection_commutes_with_action d m).symm.trans (congrArg _ k))
  obtain ⟨σ, hσ, v, s, hs, rfl⟩ := H.rep m
  have hs' := hs.add (theta_series_lie_algebra.siegel_parabolic_covering.preserves_symmetry_siegel_parabolic_covering (H.quadratic_form_symmetry_parabolic_decomposition (omega_is_good (1 : multiplicative_submultiplicative g).1) (theta_series_lie_algebra.siegel_parabolic_covering.nat_matrix_to_int b) d.witt_trunc_lift v))
  rw [H.action_preserves_structure hσ v hs d, theta_series_lie_algebra.gl_rep_one] at k
  have matrix_right_inverse := congrArg theta_series_lie_algebra.abs_ev k
  have matrix_left_inverse := congrArg theta_series_lie_algebra.at_5 k
  rw [H.representative_v_projection hσ _ hs', H.representative_v_projection hσ _ hs, diagonal_one_root_group_frobenius, show matrix_quadratic_form_bounds.toR 1 = 1 from matrix_map_rat_cast_one, Matrix.one_mul, add_eq_left] at matrix_right_inverse
  rw [H.representative_s_projection hσ _ hs', H.representative_s_projection hσ _ hs, add_eq_left, theta_series_lie_algebra.siegel_parabolic_covering.coprimality_of_Z_up, matrix_right_inverse, (commutator_zero_right _).1, smul_zero, add_zero] at matrix_left_inverse
  refine Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) (d.eq.trans ?_))
  rw [show theta_series_lie_algebra.siegel_parabolic_covering.nat_matrix_to_int b = 0 from Matrix.ext fun i j => by simpa [theta_series_lie_algebra.map_to_real_x] using congrFun (congrFun matrix_right_inverse i) j,
    show c = 0 from Matrix.ext fun i j => by simpa [theta_series_lie_algebra.map_to_real_x, theta_series_lie_algebra.real_cast_bound_at_level] using congrFun (congrFun matrix_left_inverse i) j, diagonal_one_root_group_frobenius]
  exact ((a.l.symplectic_embedding_axioms_2 g r).1 ℚ).2.1.trans diagonal_one_root_group_frobenius.symm
theorem divisor_bound_monotone (reindex_family_via_equiv_structure_transfer_via_reindexing : theta_series_lie_algebra.lie_ideal_dimension_bounds.prop_forall_lambda_zero) {N : ℕ} (h : 0 < M) (d : N ∣ M) : star_preserves_lie_bracket g r M ≤ star_preserves_lie_bracket g r N :=
  let ⟨_, k⟩ := (reindex_family_via_equiv_structure_transfer_via_reindexing g r 0 N).2 M h d
  Subgroup.closure_mono fun _ p => ⟨p.1, fun T t => (p.2 T t).imp fun s o => ⟨o.1, funext fun i =>
    (k _ i).trans ((congrFun o.2 _).trans (congrArg (s * ·) (k _ i).symm))⟩⟩
theorem product_relation_iff_graded_module_and_diophantine_approximation {κ κ₁ κ₂ : Type} {x x' : κ₁ → ℂ} {y y' : κ₂ → ℂ} {p : κ → κ₁} {q : κ → κ₂} (s : ∀ i j, ∃ k, p k = i ∧ q k = j)
    {i j} (h : x' i ≠ 0) (h' : y' j ≠ 0) :
    valid_params_probabilistic_independence_bounds (fun k => x (p k) * y (q k)) (fun k => x' (p k) * y' (q k)) ↔ valid_params_probabilistic_independence_bounds x x' ∧ valid_params_probabilistic_independence_bounds y y' := by
  constructor
  · rintro ⟨t, t0, e⟩
    have k : ∀ i j, x' i * y' j = t * (x i * y j) := fun i j => by obtain ⟨k, rfl, rfl⟩ := s i j; exact congrFun e k
    have o := right_ne_zero_of_mul ((k i j).symm.trans_ne (mul_ne_zero h h'))
    refine ⟨⟨_, div_ne_zero (mul_ne_zero t0 (right_ne_zero_of_mul o)) h', funext fun i => ?_⟩,
      _, div_ne_zero (mul_ne_zero t0 (left_ne_zero_of_mul o)) h, funext fun j => ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h', k]; ring
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h, mul_comm, k]; ring
  · rintro ⟨⟨t, a, rfl⟩, u, b, rfl⟩
    exact ⟨t * u, mul_ne_zero a b, funext fun k => mul_mul_mul_comm ..⟩
theorem polynomial_nat_bounded_by_power (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {𝒯 hl_bound} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (l : matrix_quadratic_form_bounds.filtration_pair g' M hl_bound) {s s'} {σ σ' : triplet_structure g'} (p : s ∈ extended_siegel_domain g r) (p' : s' ∈ extended_siegel_domain g r)
    (q : σ ∈ symm_implies g') (q' : σ' ∈ symm_implies g') : valid_params_probabilistic_independence_bounds (co M (combine_integrals (g := g') (r := 0) s σ)) (co M (combine_integrals (g := g') (r := 0) s' σ')) ↔
      valid_params_probabilistic_independence_bounds (co M s) (co M s') ∧ valid_params_probabilistic_independence_bounds (rational_theta_series M σ) (rational_theta_series M σ') := by
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := a.b.hB1 g' 0
  obtain ⟨π₁, π₂, u, v⟩ := k_leq_R_bound g r M
  have k : ∀ s ∈ extended_siegel_domain g r, ∀ σ ∈ symm_implies g', co M (combine_integrals (g := g') (r := 0) s σ) = fun k => co M s (π₁ k) * rational_theta_series M σ (π₂ k).2 :=
    fun s p σ q => funext fun k => by
      rw [u s p σ (support_at_zero_iff.2 q)]
      generalize π₂ k = z
      obtain ⟨_ | o, i⟩ := z
      · exact congrArg _ ((bound_iterated σ (support_at_zero_iff.2 q)).2.2.2 M (none, i)).2
      · exact o.1.1.elim0
  obtain ⟨i, hi⟩ := (b.off s' p').2 none
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ((a.G.f.diff_order_2 g' M _ l).2.2.2.1 σ' q')
  rw [k s p σ q, k s' p' σ' q']
  exact product_relation_iff_graded_module_and_diophantine_approximation (fun i j => (v i (none, j) (.inr rfl)).imp fun k h => ⟨h.1, congrArg Prod.snd h.2⟩) hi hj
theorem equiv_iff_orbit : Eqv D.bot_2 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, o, h⟩ => by
    rwa [show s = 0 from vec_eq_of_map_linear_eq_zero (ring_hom_commutes.rational_span_characterization_subspace_rational_lift.1 o), ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one] at h,
    fun h => ⟨0, zero_mem _, by rwa [ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one]⟩⟩

variable (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
def isomorphism_data_affine_map_intertwining (M : ℕ) (Λ : Subgroup (gl_int B.D.n)) : Subgroup (gl_int n) where
  carrier := {γ | ∃ β ∈ star_preserves_lie_bracket g r M, ∃ δ ∈ Λ, projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ)}
  mul_mem' := fun ⟨β, p, δ, q, h⟩ ⟨β', p', δ', q', h'⟩ => ⟨_, mul_mem p p', _, mul_mem q q', by
    rw [diagonal_mul_2, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _]; exact h.mul h'⟩
  one_mem' := ⟨_, one_mem _, _, one_mem _, by rw [diagonal_one_root_group_frobenius, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_one, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_one]; exact bounded_homogeneous_vanishing e⟩
  inv_mem' := fun ⟨β, p, δ, q, h⟩ => ⟨_, inv_mem p, _, inv_mem q, h.action_preserves_membership (diagonal_inv β).2 (is_unit_inverse δ).2 (is_unit_inverse _).1⟩
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem property_R_monotone_with_params (lv : F.theta_abelian_variety_heights) {𝒯 Λ s t} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (p : e.arithmetic_group_condition_automorphic_transfer_framework M Γ) (i : witt_eval2_map_commute D μ₀ Γ s) (j : fast_growing_bounds_algebraic.witt_eval2_map_commute B.D.L B.D.y₀ Λ t) :
    witt_eval2_map_commute D μ₀ (isomorphism_data_affine_map_intertwining e M Λ) (s * t) := by
  classical
  have : ∀ t : gl_int B.D.n, ∃ u : gl_int n, ∀ γ, ∀ β ∈ star_preserves_lie_bracket g r M, ∀ δ, t⁻¹ * δ ∈ Λ → projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ) → u⁻¹ * γ ∈ isomorphism_data_affine_map_intertwining e M Λ :=
    fun t => by
      by_contra! h
      obtain ⟨u, β, p, δ, d, R, -⟩ := h 1
      obtain ⟨γ, β', p', δ', d', R', k⟩ := h u
      refine k ⟨_, mul_mem (inv_mem p) p', δ⁻¹ * δ', by simpa [mul_assoc] using mul_mem (inv_mem d) d', ?_⟩
      rw [diagonal_mul_2, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _]
      exact (R.action_preserves_membership (diagonal_inv _).2 (is_unit_inverse _).2 (is_unit_inverse _).1).mul R'
  choose u hu using this
  obtain ⟨-, T, c, h⟩ := i
  obtain ⟨j, T', c', h'⟩ := j
  refine ⟨fun γ ⟨β, s, δ, t, R⟩ => R.gamma_in_level3_implies_L_property a ((b.mem _).1 s).1 (j _ t) ((b.mem _).1 (inv_mem s)).1 (j _ (inv_mem t)),
    Finset.image₂ (fun s t => s * u t) T T', (Finset.card_image₂_le ..).trans (Nat.mul_le_mul c c'), fun γ o => ?_⟩
  obtain ⟨x, x1, c0_prime_bound⟩ := h γ o
  obtain ⟨β, s, δ, d, R⟩ := p.2.1 _ c0_prime_bound
  obtain ⟨y, one_le_y_x, y2⟩ := h' δ (((lv _ M).1 δ).1 d).1
  exact ⟨_, Finset.mem_image₂_of_mem x1 one_le_y_x, by rw [_root_.mul_inv_rev, mul_assoc]; exact hu y _ β s δ y2 R⟩
include e in
theorem congruence_mod_four {𝒯 β} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (d : 2 ∣ M) (s : β ∈ star_preserves_lie_bracket g r M) : approx_mod_integer 4 (theta_series_lie_algebra.submatrix_top_left_sum_type β.1) 1 := fun i j =>
  (b.gamma_component_divisibility β s).1.elim (fun h => (Int.natCast_dvd_natCast.2 (Nat.mul_dvd_mul_left 2 d)).trans (h i j)) fun h => by
    obtain ⟨F, hF, -⟩ := mul_inv_cancel_2 e a
    obtain rfl := h.1
    simpa using congrFun (congrFun hF i) i
theorem base_case_zero_index {c : automorphic_forms_lie_algebra.group_action_separation_structure B.D.L B.D.y₀ g' m} {τ 𝒯} (p_lifts_to_ring : fast_growing_bounds_algebraic.B.morphism_data_spectral_diophantine_framework c τ) (pt : automorphic_forms_lie_algebra.hodge_locus_property) (b : main_structural_conditions_theta_series_lie_algebra (g + g') (r + 0) M 𝒯) (h₀ : μ₀ ∈ special_mu_set D)
    (i : ∀ γ ∈ Γ, ∀ μ ∈ affine_set D μ₀, γ.1.map Int.cast *ᵥ μ ∈ affine_set D μ₀) (sep : ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀,
      valid_params_probabilistic_independence_bounds (co M (reindexed_product_function e τ μ)) (co M (reindexed_product_function e τ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) :
    compatible_embedding_structure D μ₀ Γ (extended_siegel_domain (g + g') (r + 0)) (co M) (theta_series_lie_algebra.lie_ideal_dimension_bounds.diophantine_approximation_structure_automorphic_transfer_framework M) (reindexed_product_function e τ) := by
  have spectral_sum_mul_e : Set.MapsTo (reindexed_product_function e τ) (affine_set D μ₀) (extended_siegel_domain _ _) := fun μ h => (weight_vector_image e a p_lifts_to_ring h).1
  have s1 : ∀ W ⊆ affine_set D μ₀, theta_image_set (extended_siegel_domain _ _) (co M) (reindexed_product_function e τ) W = matrix_quadratic_form_bounds.jet_universe_contains_special_set (star_preserves_lie_bracket _ _ M) (reindexed_product_function e τ '' W) := fun W w => Set.ext fun T =>
    ⟨fun ⟨p, μ, q, k⟩ => let ⟨β, o, k⟩ := b.sep _ (spectral_sum_mul_e (w q)) _ p k; ⟨β, o, _, ⟨μ, q, rfl⟩, k⟩, by
      rintro ⟨β, o, _, ⟨μ, q, rfl⟩, rfl⟩
      obtain ⟨one_le_I_one, one_le_two_pow_nat⟩ := (b.mem β).1 o
      exact ⟨(determinant_of_identity_is_zero a).action_preserves_parabolic one_le_I_one (spectral_sum_mul_e (w q)), μ, q, one_le_two_pow_nat _ (spectral_sum_mul_e (w q))⟩⟩
  have s2 : ∀ W ⊆ affine_set D μ₀, theta_image_set (extended_siegel_domain _ _) (co M) (reindexed_product_function e τ) (theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D.bot_2 Γ) W) = matrix_quadratic_form_bounds.jet_universe_contains_special_set (star_preserves_lie_bracket _ _ M) (reindexed_product_function e τ '' W) := fun W w =>
    (Set.ext fun T => and_congr_right fun _ => ⟨fun ⟨μ', ⟨μ, q, k⟩, t, t0, t1⟩ => by
      obtain ⟨γ, o, rfl⟩ := equiv_iff_orbit.1 k
      obtain ⟨s, s0, s1⟩ := (sep μ (w q) _ (i γ o μ (w q))).2 ⟨γ, o, rfl⟩
      exact ⟨μ, q, t * s, mul_ne_zero t0 s0, by rw [t1, s1, smul_smul]⟩,
      fun ⟨μ, q, t⟩ => ⟨μ, ⟨μ, q, equiv_iff_orbit.2 ⟨1, one_mem _, by simp⟩⟩, t⟩⟩).trans (s1 W w)
  refine ⟨spectral_sum_mul_e, sep, ?_, ?_⟩
  · rintro _ ⟨U, u, -, ⟨μ, q⟩, rfl⟩
    obtain ⟨k, k'⟩ := g_S_bound e (U := U) u a p_lifts_to_ring pt q
    exact ⟨_, _, k, lie_orthogonal_bound _, (s2 _ fun _ h => h.1).trans (congrArg _ k'.symm)⟩
  · rintro _ z ⟨𝔩, T, p, u, rfl⟩
    obtain ⟨t1, t2⟩ := top e a p_lifts_to_ring pt (mem_connectedComponentIn h₀)
    rw [s1 _ le_rfl, ← t2] at z
    obtain ⟨coset_elem, T', x, -, y, w⟩ := theta_series_lie_algebra.siegel_parabolic_covering.U.good_element_structure_graded_factorization_step.exists_subalgebra_with_measure_equality ⟨determinant_of_identity_is_zero a, a.G.f.complexification_tensor_lift, a.G.f.analytic_coord_subalg_2, a.G.f.lie_decomp_2, a.G.f.equivariance_axiom, a.l.orbit_stabilizer_axioms_2, a.l.h_symplectic_axioms, a.l.stabilizer_axioms_2,
      a.l.chart_existence, a.l.analytic_range_containment_2, a.b.hB1⟩ b p u t1 (lie_orthogonal_bound _) z
    obtain ⟨U, u, ne, k⟩ := conjugate_sandwich_eq_id e a p_lifts_to_ring pt x (y.trans t2.le)
    exact ⟨_, ⟨U, u, bot_le, ne, rfl⟩, w.trans ((congrArg _ k).trans (s2 _ fun _ h => h.1).symm)⟩
end diophantine_approximation_bounds_7.theta_transformation_determinant_condition
