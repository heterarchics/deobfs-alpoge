import Proofs.local_injective_parametrization
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
namespace bounded_lattice_approximation
open almost_complex_lattice_automorphic.L
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {U U' : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ} {γ : gl_int D.n}

theorem action_composition_group_action_height_bounds_2 (γ δ : gl_int n) (v : vec_2 n ℝ) : multiplicative_action_instance (γ * δ) v = multiplicative_action_instance γ (multiplicative_action_instance δ v) := by
  change gl_int_to_matrix_R ℝ (γ * δ) *ᵥ v = gl_int_to_matrix_R ℝ γ *ᵥ gl_int_to_matrix_R ℝ δ *ᵥ v
  rw [gl_int_to_matrix_R_mul, mulVec_mulVec]
theorem gl_rep_one (v : vec_2 n ℝ) : multiplicative_action_instance 1 v = v := by
  change gl_int_to_matrix_R ℝ 1 *ᵥ v = v
  rw [gl_int_to_matrix_R_one, one_mulVec]
theorem linear_action_on_integer_vector_matches_real_embedding (γ : gl_int n) : (map_to_real_x (int_vec_to_rat γ)).mulVec = multiplicative_action_instance γ := by
  have : map_to_real_x (int_vec_to_rat γ) = gl_int_to_matrix_R ℝ γ := by ext i j; simp [map_to_real_x, int_vec_to_rat]
  rw [this]; rfl
theorem subset_of_saturation (Γ : Subgroup (gl_int n)) (S : Set (vec_2 n ℝ)) : S ⊆ jet_universe_contains_special_set Γ S := fun v h => ⟨1, Γ.one_mem, v, h, (gl_rep_one v).symm⟩
theorem action_preserves_parabolic (h : preserves_structure D.L D.y₀ γ) (hx : x ∈ D.X) : multiplicative_action_instance γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem mem_limit_set_implies_in_domain (hx : x ∈ D.X) : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hx
theorem rat_coe_mulVec_commute {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : vec_2 n ℚ) : int_to_rat_coe (A *ᵥ a) = map_to_real_x A *ᵥ int_to_rat_coe a := by
  funext i; simp [int_to_rat_coe, map_to_real_x, mulVec, dotProduct]
theorem embedding_mul_vec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : vec_2 n ℤ) : cast_vec_int_to_rat (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ cast_vec_int_to_rat a := by
  funext i; simp [cast_vec_int_to_rat, mulVec, dotProduct]
theorem ad_real_commutes_with_coe (a : vec_2 D.n ℚ) : ad D.L ℝ (int_to_rat_coe a) = map_to_real_x (ad D.L ℚ a) := by
  ext p q; simp [ad, int_to_rat_coe, map_to_real_x, Matrix.sum_apply]
theorem dot_prod_coe_commute (a b : vec_2 D.n ℚ) : int_to_rat_coe a ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe b = ((a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [int_to_rat_coe, transpose_relation, mulVec, dotProduct]
theorem toR_mem_span_toR {V : nat_le_mul_class n} {a : vec_2 n ℚ} (h : a ∈ V) : int_to_rat_coe a ∈ real_span_lie V := Submodule.subset_span ⟨a, h, rfl⟩
theorem integral_form_monotone {V V' : nat_le_mul_class n} (h : V ≤ V') : real_span_lie V ≤ real_span_lie V' := Submodule.span_mono (Set.image_mono h)
theorem span_map_eq_map_span {V : nat_le_mul_class n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : vec_2 n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (int_to_rat_coe a) ∈ W) {v : vec_2 n ℝ} (boolean_component_weight : v ∈ real_span_lie V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) boolean_component_weight
theorem ad_mulVec_mem_extension (h : D.compatible_tau_lie U y) {v : vec_2 D.n ℝ} (boolean_component_weight : v ∈ real_span_lie U) : ad D.L ℝ y *ᵥ v ∈ real_span_lie U :=
  span_map_eq_map_span (ad D.L ℝ y).mulVecLin _ h.2.2 boolean_component_weight
theorem mulVec_mem_extension (h : D.compatible_tau_lie U y) {v : vec_2 D.n ℝ} (boolean_component_weight : v ∈ real_span_lie U) : left_mult_conjugation D.L y *ᵥ v ∈ real_span_lie U := by
  rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem boolean_component_weight (Submodule.smul_mem _ _ (ad_mulVec_mem_extension h (ad_mulVec_mem_extension h boolean_component_weight)))
theorem strong_implies_weak_condition (h : D.good_sequence_properties U y) : D.compatible_tau_lie U y := ⟨h.1, h.2.1, fun a ha => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie]
  exact neg_mem (span_map_eq_map_span (ad D.L ℝ (int_to_rat_coe a)).mulVecLin _ (fun b hb => by
    rw [mulVecLin_apply, ad_real_commutes_with_coe, ← rat_coe_mulVec_commute]; exact toR_mem_span_toR (h.2.1 a ha b hb)) h.2.2)⟩
theorem trivial_submodule_point_properties (h : y ∈ D.X) : D.compatible_tau_lie ⊥ y :=
  ⟨h, fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _, fun a ha => by
    rw [(Submodule.mem_bot ℚ).1 ha, show int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 by funext i; simp [int_to_rat_coe], mulVec_zero]; exact zero_mem _⟩
theorem y_in (h : y ∈ D.X) : y ∈ D.shifted_set U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem equivalence_of_members (h : x - y ∈ real_span_lie U) : D.shifted_set U x = D.shifted_set U y := Set.ext fun v => and_congr_right fun _ =>
  ⟨fun a => by simpa using add_mem a h, fun a => by simpa using sub_mem a h⟩
theorem isClosed_2 (h : IsClosed D.X) : IsClosed (D.shifted_set U y) :=
  h.inter ((real_span_lie U).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
theorem bilinear_form_antisymmetry_bounded_lattice_approximation (u v : vec_2 D.n ℝ) : u ⬝ᵥ D.real_quadratic_operator y *ᵥ v = -(u ⬝ᵥ transpose_relation D.L ℝ *ᵥ left_mult_conjugation D.L y *ᵥ v) := by
  rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem posDef_bounded_lattice_approximation (h : y ∈ D.X) : (D.real_quadratic_operator y).PosDef := (mem_limit_set_implies_in_domain h).2
theorem lie_module_property (h : D.compatible_tau_lie U y) {w : vec_2 D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ transpose_relation D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (posDef_bounded_lattice_approximation h.1).dotProduct_mulVec_pos (x := int_to_rat_coe w) fun e => ne (funext fun i => by simpa [int_to_rat_coe] using congrFun e i)
  have z := span_map_eq_map_span (Matrix.toLinearMap₂' ℝ (transpose_relation D.L ℝ) (int_to_rat_coe w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', dot_prod_coe_commute, o a ha]; simp) (mulVec_mem_extension h (toR_mem_span_toR hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, bilinear_form_antisymmetry_bounded_lattice_approximation, z, neg_zero] at p
  exact p.false
theorem map_preserves_dependence (h : preserves_structure D.L D.y₀ γ) {N : ℕ} (d : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) : D.valuation_divisibility_property_bounded_integer_matrix_constructions (U.map (int_vec_to_rat γ).mulVecLin) N := by
  refine ⟨d.1, fun a => ?_⟩
  obtain ⟨b, hb, o⟩ := d.2 (γ⁻¹.1 *ᵥ a)
  refine ⟨γ.1 *ᵥ b, ⟨_, hb, (embedding_mul_vec _ _).symm⟩, ?_⟩
  rintro _ ⟨v, boolean_component_weight, rfl⟩
  have e : (N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat (γ.1 *ᵥ b) = gl_int_to_matrix_R ℚ γ *ᵥ ((N : ℚ) • cast_vec_int_to_rat (γ⁻¹.1 *ᵥ a) - cast_vec_int_to_rat b) := by
    rw [mulVec_sub, mulVec_smul, embedding_mul_vec, embedding_mul_vec, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]
  rw [e, ← o v boolean_component_weight, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ gl_int_to_matrix_R ℚ γ *ᵥ v = _
  rw [mulVec_mulVec, mulVec_mulVec, M_invariant_under_int_symplectic h]
theorem transpose_2 (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) (h : preserves_structure D.L D.y₀ γ) (o : D.compatible_tau_lie U y) :
    D.compatible_tau_lie (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) ∧ multiplicative_action_instance γ '' D.shifted_set U y = D.shifted_set (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) ∧
      D.product_height (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) = D.product_height U y := by
  obtain ⟨a, b, c, -⟩ := action_preserves_subspace_and_rank D D _ U y ((lv D 1).2 γ h) o
  rw [linear_action_on_integer_vector_matches_real_embedding] at a b c
  exact ⟨a, b, c⟩
theorem span_membership_under_map {v : vec_2 D.n ℝ} (boolean_component_weight : v ∈ real_span_lie U) : multiplicative_action_instance γ v ∈ real_span_lie (U.map (int_vec_to_rat γ).mulVecLin) := by
  rw [← linear_action_on_integer_vector_matches_real_embedding]
  exact span_map_eq_map_span (map_to_real_x (int_vec_to_rat γ)).mulVecLin _ (fun a ha => by rw [mulVecLin_apply, ← rat_coe_mulVec_commute]; exact toR_mem_span_toR ⟨a, ha, rfl⟩) boolean_component_weight

theorem field_extension_property_bounded_lattice_approximation (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (alg : master_axioms) : F.spec_condition_b := by
  rintro D _ κ _ θ 𝒯 m0 ad_J_is_idempotent_cubed b rfl
  have downward_map : ∀ U y, D.good_sequence_properties U y → h_omega_set D.L D.y₀ U = D.shifted_set U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, D.is_toric_image_set S ↔ ∃ U y, D.good_sequence_properties U y ∧ S = jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← downward_map U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [downward_map U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (le_H_plus_one_times_pi D ⊥ p (trivial_submodule_point_properties hp)).2.2.2.2.1
  have le : ∀ U, D.good_sequence_properties U p → D.shifted_set (D.minimal_sub_object p) p ⊆ D.shifted_set U p := fun U a v h => ⟨h.1, integral_form_monotone (V := D.minimal_sub_object p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.good_sequence_properties U y → p ∈ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y) → ∃ γ ∈ D.tag_of 3, D.good_sequence_properties (U.map (int_vec_to_rat γ).mulVecLin) p ∧
      multiplicative_action_instance γ '' D.shifted_set U y = D.shifted_set (U.map (int_vec_to_rat γ).mulVecLin) p ∧ D.product_height (U.map (int_vec_to_rat γ).mulVecLin) p = D.product_height U y := by
    rintro U y a ⟨γ, hγ, v, boolean_component_weight, rfl⟩
    obtain ⟨o, e⟩ := (galois_gl_finite_fiber_3 D U y (strong_implies_weak_condition a)).1 v boolean_component_weight
    obtain ⟨c, d, f⟩ := transpose_2 lv action_preserves_subspace_and_rank (((lv D 3).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, span_membership_under_map (by simpa using add_mem boolean_component_weight.2 a.2.2)⟩, by rw [← d, equivalence_of_members boolean_component_weight.2], f.trans e⟩
  have good_dim := fun U y (a : D.good_sequence_properties U y) => (alg D 3 κ θ 𝒯 m0 ad_J_is_idempotent_cubed b U y (strong_implies_weak_condition a)).2
  have spectral_sum_mul_e : p ∈ D.neighborhood_set_construction p := subset_of_saturation _ _ (y_in hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, spectral_sum_mul_e⟩, fun S h => ?_⟩, good_dim _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, boolean_component_weight, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c boolean_component_weight)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (action_composition_group_action_height_bounds_2 _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ spectral_sum_mul_e)
    exact ⟨_, c, f.trans ((good_dim U y a).symm.trans ((congrArg _ e.symm).trans (good_dim _ _ am))),
      map_preserves_dependence (((lv D 3).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (jet_universe_contains_special_set (D.tag_of 3)) (((galois_gl_finite_fiber_3 D _ p (strong_implies_weak_condition am)).2.1 U (strong_implies_weak_condition a) (le U a)).2 e.le)⟩
end bounded_lattice_approximation

end almost_complex_lattice_automorphic
