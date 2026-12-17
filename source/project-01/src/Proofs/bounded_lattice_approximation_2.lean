import Proofs.local_injective_parametrization
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (sieve_parameter_conditions chain_threshold_structure is_algebraically_dependent zero_adjoined_range ex)
namespace proper_valuation_subring
open almost_complex_lattice_automorphic.L
variable {n : ℕ} {D : flatness_data} {U U' : rational_submodule D.n} {x y : vec_2 D.n ℝ} {γ : gl_int D.n}

theorem action_mul (γ δ : gl_int n) (v : vec_2 n ℝ) : H_det_one (γ * δ) v = H_det_one γ (H_det_one δ v) := by
  change block_map ℝ (γ * δ) *ᵥ v = block_map ℝ γ *ᵥ block_map ℝ δ *ᵥ v
  rw [gl_int_to_matrix_R_mul, mulVec_mulVec]
theorem mulVec_one_x (v : vec_2 n ℝ) : H_det_one 1 v = v := by
  change block_map ℝ 1 *ᵥ v = v
  rw [gl_int_to_matrix_R_one, one_mulVec]
theorem mulVec_equals_group_action (γ : gl_int n) : (rational_to_real_matrix (int_vec_to_rat γ)).mulVec = H_det_one γ := by
  have : rational_to_real_matrix (int_vec_to_rat γ) = block_map ℝ γ := by ext i j; simp [rational_to_real_matrix, int_vec_to_rat]
  rw [this]; rfl
theorem subset_of_saturation (Γ : Subgroup (gl_int n)) (S : Set (vec_2 n ℝ)) : S ⊆ orbit_action Γ S := fun v h => ⟨1, Γ.one_mem, v, h, (mulVec_one_x v).symm⟩
theorem action_preserves_domain_bounded_lattice_approximation (h : preserves_structure D.L D.y₀ γ) (hx : x ∈ D.X) : H_det_one γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem mem_limit_set_implies_in_domain (hx : x ∈ D.X) : x ∈ matrix_factorization_consequence D.L := connectedComponentIn_subset _ _ hx
theorem rat_coe_mulVec_commute {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : vec_2 n ℚ) : int_to_rat_coe (A *ᵥ a) = rational_to_real_matrix A *ᵥ int_to_rat_coe a := by
  funext i; simp [int_to_rat_coe, rational_to_real_matrix, mulVec, dotProduct]
theorem int_coe_mulVec_commute {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : vec_2 n ℤ) : mv_poly_zero_coeff (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ mv_poly_zero_coeff a := by
  funext i; simp [mv_poly_zero_coeff, mulVec, dotProduct]
theorem ad_real_commutes_with_coe (a : vec_2 D.n ℚ) : ad D.L ℝ (int_to_rat_coe a) = rational_to_real_matrix (ad D.L ℚ a) := by
  ext p q; simp [ad, int_to_rat_coe, rational_to_real_matrix, Matrix.sum_apply]
theorem dot_prod_coe_commute (a b : vec_2 D.n ℚ) : int_to_rat_coe a ⬝ᵥ kernel_span_preserved D.L ℝ *ᵥ int_to_rat_coe b = ((a ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [int_to_rat_coe, kernel_span_preserved, mulVec, dotProduct]
theorem toR_mem_span_toR {V : rational_submodule n} {a : vec_2 n ℚ} (h : a ∈ V) : int_to_rat_coe a ∈ real_span_lie V := Submodule.subset_span ⟨a, h, rfl⟩
theorem carrier_monotone {V V' : rational_submodule n} (h : V ≤ V') : real_span_lie V ≤ real_span_lie V' := Submodule.span_mono (Set.image_mono h)
theorem span_map_eq_map_span {V : rational_submodule n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : vec_2 n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (int_to_rat_coe a) ∈ W) {v : vec_2 n ℝ} (ratio_le_sum_cross : v ∈ real_span_lie V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) ratio_le_sum_cross
theorem ad_mulVec_mem_extension (h : D.compatible_tau_lie U y) {v : vec_2 D.n ℝ} (ratio_le_sum_cross : v ∈ real_span_lie U) : ad D.L ℝ y *ᵥ v ∈ real_span_lie U :=
  span_map_eq_map_span (ad D.L ℝ y).mulVecLin _ h.2.2 ratio_le_sum_cross
theorem mulVec_mem_extension (h : D.compatible_tau_lie U y) {v : vec_2 D.n ℝ} (ratio_le_sum_cross : v ∈ real_span_lie U) : left_mult_conjugation D.L y *ᵥ v ∈ real_span_lie U := by
  rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem ratio_le_sum_cross (Submodule.smul_mem _ _ (ad_mulVec_mem_extension h (ad_mulVec_mem_extension h ratio_le_sum_cross)))
theorem strong_implies_weak_condition (h : D.good_sequence_properties U y) : D.compatible_tau_lie U y := ⟨h.1, h.2.1, fun a ha => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie]
  exact neg_mem (span_map_eq_map_span (ad D.L ℝ (int_to_rat_coe a)).mulVecLin _ (fun b hb => by
    rw [mulVecLin_apply, ad_real_commutes_with_coe, ← rat_coe_mulVec_commute]; exact toR_mem_span_toR (h.2.1 a ha b hb)) h.2.2)⟩
theorem trivial_condition_on_X (h : y ∈ D.X) : D.compatible_tau_lie ⊥ y :=
  ⟨h, fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _, fun a ha => by
    rw [(Submodule.mem_bot ℚ).1 ha, show int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 by funext i; simp [int_to_rat_coe], mulVec_zero]; exact zero_mem _⟩
theorem y_in (h : y ∈ D.X) : y ∈ D.shifted_set U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem eq_when_diff_in_extension (h : x - y ∈ real_span_lie U) : D.shifted_set U x = D.shifted_set U y := Set.ext fun v => and_congr_right fun _ =>
  ⟨fun a => by simpa using add_mem a h, fun a => by simpa using sub_mem a h⟩
theorem isClosed_2 (h : IsClosed D.X) : IsClosed (D.shifted_set U y) :=
  h.inter ((real_span_lie U).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
theorem bilinear_form_antisymmetry_bounded_lattice_approximation (u v : vec_2 D.n ℝ) : u ⬝ᵥ D.real_quadratic_operator y *ᵥ v = -(u ⬝ᵥ kernel_span_preserved D.L ℝ *ᵥ left_mult_conjugation D.L y *ᵥ v) := by
  rw [flatness_data.real_quadratic_operator, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem posDef_bounded_lattice_approximation (h : y ∈ D.X) : (D.real_quadratic_operator y).PosDef := (mem_limit_set_implies_in_domain h).2
theorem lie_module_property (h : D.compatible_tau_lie U y) {w : vec_2 D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (posDef_bounded_lattice_approximation h.1).dotProduct_mulVec_pos (x := int_to_rat_coe w) fun e => ne (funext fun i => by simpa [int_to_rat_coe] using congrFun e i)
  have z := span_map_eq_map_span (Matrix.toLinearMap₂' ℝ (kernel_span_preserved D.L ℝ) (int_to_rat_coe w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', dot_prod_coe_commute, o a ha]; simp) (mulVec_mem_extension h (toR_mem_span_toR hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, bilinear_form_antisymmetry_bounded_lattice_approximation, z, neg_zero] at p
  exact p.false
theorem map_preserves_dependence (h : preserves_structure D.L D.y₀ γ) {N : ℕ} (d : D.is_dense_orbit_condition U N) : D.is_dense_orbit_condition (U.map (int_vec_to_rat γ).mulVecLin) N := by
  refine ⟨d.1, fun a => ?_⟩
  obtain ⟨b, hb, o⟩ := d.2 (γ⁻¹.1 *ᵥ a)
  refine ⟨γ.1 *ᵥ b, ⟨_, hb, (int_coe_mulVec_commute _ _).symm⟩, ?_⟩
  rintro _ ⟨v, ratio_le_sum_cross, rfl⟩
  have e : (N : ℚ) • mv_poly_zero_coeff a - mv_poly_zero_coeff (γ.1 *ᵥ b) = block_map ℚ γ *ᵥ ((N : ℚ) • mv_poly_zero_coeff (γ⁻¹.1 *ᵥ a) - mv_poly_zero_coeff b) := by
    rw [mulVec_sub, mulVec_smul, int_coe_mulVec_commute, int_coe_mulVec_commute, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]
  rw [e, ← o v ratio_le_sum_cross, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ block_map ℚ γ *ᵥ v = _
  rw [mulVec_mulVec, mulVec_mulVec, M_invariant_under_int_symplectic h]
theorem sqrt_eight_lambda_eta (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) (h : preserves_structure D.L D.y₀ γ) (o : D.compatible_tau_lie U y) :
    D.compatible_tau_lie (U.map (int_vec_to_rat γ).mulVecLin) (H_det_one γ y) ∧ H_det_one γ '' D.shifted_set U y = D.shifted_set (U.map (int_vec_to_rat γ).mulVecLin) (H_det_one γ y) ∧
      D.ex_mem_degree_sum (U.map (int_vec_to_rat γ).mulVecLin) (H_det_one γ y) = D.ex_mem_degree_sum U y := by
  obtain ⟨a, b, c, -⟩ := action_preserves_subspace_and_rank D D _ U y ((lv D 1).2 γ h) o
  rw [mulVec_equals_group_action] at a b c
  exact ⟨a, b, c⟩
theorem span_membership_under_map {v : vec_2 D.n ℝ} (ratio_le_sum_cross : v ∈ real_span_lie U) : H_det_one γ v ∈ real_span_lie (U.map (int_vec_to_rat γ).mulVecLin) := by
  rw [← mulVec_equals_group_action]
  exact span_map_eq_map_span (rational_to_real_matrix (int_vec_to_rat γ)).mulVecLin _ (fun a ha => by rw [mulVecLin_apply, ← rat_coe_mulVec_commute]; exact toR_mem_span_toR ⟨a, ha, rfl⟩) ratio_le_sum_cross

theorem field_extension_property_bounded_lattice_approximation (lv : F.theta_abelian_variety_heights) (counting_function_upper_bound_choice_cardinality_bounds : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (alg : master_axioms) : F.spec_condition_b := by
  rintro D _ κ _ θ 𝒯 m0 implication_chain_14 b rfl
  have downward_map : ∀ U y, D.good_sequence_properties U y → h_omega_set D.L D.y₀ U = D.shifted_set U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, D.is_toric_image_set S ↔ ∃ U y, D.good_sequence_properties U y ∧ S = orbit_action (D.tag_of 3) (D.shifted_set U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← downward_map U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [downward_map U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (counting_function_upper_bound_choice_cardinality_bounds D ⊥ p (trivial_condition_on_X hp)).2.2.2.2.1
  have le : ∀ U, D.good_sequence_properties U p → D.shifted_set (D.minimal_sub_object p) p ⊆ D.shifted_set U p := fun U a v h => ⟨h.1, carrier_monotone (V := D.minimal_sub_object p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.good_sequence_properties U y → p ∈ orbit_action (D.tag_of 3) (D.shifted_set U y) → ∃ γ ∈ D.tag_of 3, D.good_sequence_properties (U.map (int_vec_to_rat γ).mulVecLin) p ∧
      H_det_one γ '' D.shifted_set U y = D.shifted_set (U.map (int_vec_to_rat γ).mulVecLin) p ∧ D.ex_mem_degree_sum (U.map (int_vec_to_rat γ).mulVecLin) p = D.ex_mem_degree_sum U y := by
    rintro U y a ⟨γ, hγ, v, ratio_le_sum_cross, rfl⟩
    obtain ⟨o, e⟩ := (galois_gl_finite_fiber_3 D U y (strong_implies_weak_condition a)).1 v ratio_le_sum_cross
    obtain ⟨c, d, f⟩ := sqrt_eight_lambda_eta lv action_preserves_subspace_and_rank (((lv D 3).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, span_membership_under_map (by simpa using add_mem ratio_le_sum_cross.2 a.2.2)⟩, by rw [← d, eq_when_diff_in_extension ratio_le_sum_cross.2], f.trans e⟩
  have half_rank := fun U y (a : D.good_sequence_properties U y) => (alg D 3 κ θ 𝒯 m0 implication_chain_14 b U y (strong_implies_weak_condition a)).2
  have membership_predicate_from_set_family : p ∈ D.neighborhood_set_construction p := subset_of_saturation _ _ (y_in hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, membership_predicate_from_set_family⟩, fun S h => ?_⟩, half_rank _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, ratio_le_sum_cross, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c ratio_le_sum_cross)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (action_mul _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ membership_predicate_from_set_family)
    exact ⟨_, c, f.trans ((half_rank U y a).symm.trans ((congrArg _ e.symm).trans (half_rank _ _ am))),
      map_preserves_dependence (((lv D 3).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (orbit_action (D.tag_of 3)) (((galois_gl_finite_fiber_3 D _ p (strong_implies_weak_condition am)).2.1 U (strong_implies_weak_condition a) (le U a)).2 e.le)⟩
end proper_valuation_subring

end almost_complex_lattice_automorphic
