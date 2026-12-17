import Proofs.complex_lift_transform_identities

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.S
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set
open theta_series_lie_algebra (real_cast_bound_at_level)
open NormedSpace (exp)
variable {n k : ℕ} {D : theta_structure_torus_fourier_theta_series n} {y y₀ v v' v₀ t Y : vec_2 n ℝ} {s s' s₀ μ μ₀ : vec_2 n ℂ} {a a' b : sq_matrix n ℝ}

section
variable {R : Type} [Field R] [CharZero R] {x z : vec_2 n R}
theorem linear_map_agreement_on_weight_spaces {M N : sq_matrix n R} (h : ∀ j, ∀ u ∈ G D R j, M *ᵥ u = N *ᵥ u) : M = N := eigenvector_separation fun u => by
  rw [← c_vertex_element (D := D) u, mulVec_add, mulVec_add, mulVec_add, mulVec_add, h _ _ (zero_ring_subsingleton u), h _ _ (identity_map_ofReal u), h _ _ (double_poly_map u)]
theorem mem_submodule_eigenvector (h : x ∈ G D R (k + 1)) : ad D.L R x ^ 3 = 0 := linear_map_agreement_on_weight_spaces (D := D) fun j u m => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact hi_expand (D := D) (k := 3 * k + j) (by rw [show 3 * k + j + 3 = k + 1 + (k + 1 + (k + 1 + j)) by ring]; exact ad_preserves_grading h (ad_preserves_grading h (ad_preserves_grading h m)))
theorem ad_product_zero_on_level_two (h : x ∈ G D R 2) (h' : z ∈ G D R 2) : ad D.L R x * ad D.L R z = 0 := linear_map_agreement_on_weight_spaces (D := D) fun j u m => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact hi_expand (D := D) (k := j + 1) (by rw [show j + 1 + 3 = 2 + (2 + j) by ring]; exact ad_preserves_grading h (ad_preserves_grading h' m))
theorem ad_level_zero_maps_to_level_k (h : x ∈ G D R 0) (h' : z ∈ G D R k) : ad D.L R x *ᵥ z ∈ G D R k := by simpa using ad_preserves_grading h h'
theorem ad_level_one_maps_to_level_two (h : x ∈ G D R 1) (h' : z ∈ G D R 1) : ad D.L R x *ᵥ z ∈ G D R 2 := ad_preserves_grading (j := 1) (k := 1) h h'
theorem vector_action_zero_on_level_k_plus_one (h : x ∈ G D R (k + 1)) : transpose_relation D.L R *ᵥ x = 0 := by
  have := congrArg (· *ᵥ x) (mul_W_is_zero (D := D) (R := R))
  simp only [← mulVec_mulVec, group_G_membership.1 h, mulVec_smul, zero_mulVec, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
end
theorem commutes_with_matrix_vector_mult {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : vec_2 n ℝ) : real_cast_bound_at_level A *ᵥ unit_conjugate x = unit_conjugate (A *ᵥ x) := (mat_vec_mul_commutes_real_embedding A x).symm
theorem adjoint_complexification (x : vec_2 n ℝ) : real_cast_bound_at_level (ad D.L ℝ x) = ad D.L ℂ (unit_conjugate x) := (ad_complex_lifts_real x).symm
theorem complex_adjoint_commutes_with (x u : vec_2 n ℝ) : ad D.L ℂ (unit_conjugate x) *ᵥ unit_conjugate u = unit_conjugate (ad D.L ℝ x *ᵥ u) := by rw [← adjoint_complexification, commutes_with_matrix_vector_mult]
theorem preserves_special_eigenspace_transform : unit_conjugate (bounded_of_le ℝ D.w) = bounded_of_le ℂ D.w := vec_map_rat_cast_compat_ring_hom ofRealHom _
theorem one_is_one : real_cast_bound_at_level (1 : sq_matrix n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem real_linear_map_commutes_with {m : ℕ} (f : ℂ →ₗ[ℝ] ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (x : vec_2 n ℂ) : f ∘ (real_cast_bound_at_level A *ᵥ x) = A *ᵥ (f ∘ x) :=
  funext fun i => by simp [real_cast_bound_at_level, mulVec, dotProduct, ← real_smul]
theorem real_part_preserves_grading (f : ℂ →ₗ[ℝ] ℝ) (h : s ∈ G D ℂ k) : f ∘ s ∈ G D ℝ k := by
  rw [group_G_membership, ← real_linear_map_commutes_with, show real_cast_bound_at_level (W D ℝ) = W D ℂ from map_matrix_W_compat ofRealHom, group_G_membership.1 h]
  exact funext fun i => by simpa using f.map_smul (k : ℝ) (s i)
theorem complex_decomposition_real_imag (x : vec_2 n ℂ) : x = unit_conjugate (reLm ∘ x) + I • unit_conjugate (imLm ∘ x) := funext fun i => by simp [unit_conjugate, mul_comm I]
theorem is_nilpotent_iff_complexified : parabolic_automorphism_structure D.L a ↔ parabolic_automorphism_structure D.L (real_cast_bound_at_level a) := ⟨fun h x => by
    have : ∀ u, real_cast_bound_at_level a * ad D.L ℂ (unit_conjugate u) = ad D.L ℂ (real_cast_bound_at_level a *ᵥ unit_conjugate u) * real_cast_bound_at_level a := fun u => by rw [commutes_with_matrix_vector_mult, ← adjoint_complexification, ← adjoint_complexification, ← complexify_preserves_matrix_mul, h, complexify_preserves_matrix_mul]
    rw [complex_decomposition_real_imag x, mulVec_add, mulVec_smul, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, this, this],
  fun h x => map_r_matrix_injective (by rw [complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, adjoint_complexification, adjoint_complexification, h, commutes_with_matrix_vector_mult])⟩
theorem fixes_extends_to_complex (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (h : s ∈ G D ℂ 2) : real_cast_bound_at_level a *ᵥ s = s := by
  rw [complex_decomposition_real_imag s, mulVec_add, mulVec_smul, commutes_with_matrix_vector_mult, commutes_with_matrix_vector_mult, f _ (real_part_preserves_grading _ h), f _ (real_part_preserves_grading _ h)]
def scaled_lambda (D : theta_structure_torus_fourier_theta_series n) (v : vec_2 n ℝ) : sq_matrix n ℝ := 1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2
theorem cayley_exponential_complexification (v : vec_2 n ℝ) : real_cast_bound_at_level (scaled_lambda D v) = e2 D (unit_conjugate v) := by
  change ofRealHom.mapMatrix _ = _
  rw [scaled_lambda, map_add, map_add, map_one, map_matrix_half_commutes, map_pow, e2, ad_complex_lifts_real]; rfl
theorem e2_nilpotent_inverse (h : ad D.L ℂ s ^ 3 = 0) : parabolic_automorphism_structure D.L (e2 D s) ∧ e2 D s * e2 D (-s) = 1 := ⟨nilpotent_adjugate_in_group h, by rw [e2, e2, ad_negation_simultaneous_diagonalization_lie]; exact truncated_expansion_inverse h⟩
theorem embedding_is_odd (v : vec_2 n ℝ) : unit_conjugate (-v) = -unit_conjugate v := map_neg (real_to_complex_linear_map_simultaneous_diagonalization_lie n) v
theorem embedding_preserves_zero_special_eigenspace_transform : unit_conjugate (0 : vec_2 n ℝ) = 0 := map_zero (real_to_complex_linear_map_simultaneous_diagonalization_lie n)
theorem cayley_exp_grade_k_plus_one (h : v ∈ G D ℝ (k + 1)) : parabolic_automorphism_structure D.L (scaled_lambda D v) ∧ scaled_lambda D v * scaled_lambda D (-v) = 1 ∧ ∀ s ∈ G D ℝ 2, scaled_lambda D v *ᵥ s = s :=
  ⟨is_nilpotent_iff_complexified.2 (cayley_exponential_complexification (D := D) v ▸ (e2_nilpotent_inverse (mem_submodule_eigenvector (scaled_evaluation_set h))).1), map_r_matrix_injective (by rw [complexify_preserves_matrix_mul, cayley_exponential_complexification, cayley_exponential_complexification, embedding_is_odd, (e2_nilpotent_inverse (mem_submodule_eigenvector (scaled_evaluation_set h))).2, one_is_one]),
    fun s m => by simp [scaled_lambda, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, hi_expand (show _ ∈ G D ℝ (k + 3) from ad_preserves_grading (k := 2) h m)]⟩
theorem e2_linear_on_grade_two (h : s ∈ G D ℂ 2) : e2 D s = 1 + ad D.L ℂ s := by rw [e2, pow_two, ad_product_zero_on_level_two h h, smul_zero, add_zero]
def m₀ (D : theta_structure_torus_fourier_theta_series n) (y : vec_2 n ℝ) : vec_2 n ℂ := -I • unit_conjugate y - (2 : ℂ)⁻¹ • bounded_of_le ℂ D.w
theorem factorization_special_eigenspace_transform (y v : vec_2 n ℝ) (s : vec_2 n ℂ) : iterated_twist D y v s = (1 + ad D.L ℂ s) *ᵥ e2 D (unit_conjugate v) *ᵥ m₀ D y := by
  rw [mulVec_mulVec, ← cayley_exponential_complexification]
  exact congrArg (((1 + ad D.L ℂ s) * real_cast_bound_at_level (scaled_lambda D v)) *ᵥ ·) (funext fun i => by simp [m₀, unit_conjugate, bounded_of_le, div_eq_inv_mul])
theorem expansion_special_eigenspace_transform (h : is_admissible_sub D y) (boolean_component_weight : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : iterated_twist D y v s = m₀ D y + (I • ad D.L ℂ (unit_conjugate y) *ᵥ unit_conjugate v + (2 : ℂ)⁻¹ • unit_conjugate v) +
    ((I / 2) • ad D.L ℂ (unit_conjugate v) *ᵥ ad D.L ℂ (unit_conjugate y) *ᵥ unit_conjugate v + s) := by
  obtain ⟨a, b, c⟩ := transform_action_identities h boolean_component_weight hs
  rw [m₀, ← a, ← b, ← c, c_vertex_element]
theorem at_zero_special_eigenspace_transform (h : is_admissible_sub D y) (hs : s ∈ G D ℂ 2) : iterated_twist D y 0 s = m₀ D y + s := by simp [expansion_special_eigenspace_transform h (zero_mem _) hs, embedding_preserves_zero_special_eigenspace_transform]
theorem adds_grade_two (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) : (1 + ad D.L ℂ s') *ᵥ iterated_twist D y v s = iterated_twist D y v (s' + s) := by
  rw [factorization_special_eigenspace_transform, factorization_special_eigenspace_transform, mulVec_mulVec, add_mul, mul_add, mul_add, ad_product_zero_on_level_two hs' hs, ad_additive_adjoint_structure_constants]
  congr 1; noncomm_ring
theorem adds_grade_one (h : is_admissible_sub D y) (boolean_component_weight : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (hv' : v' ∈ G D ℝ 1) :
    e2 D (unit_conjugate v') *ᵥ iterated_twist D y v s = iterated_twist D y (v' + v) (s + (2 : ℂ)⁻¹ • ad D.L ℂ (unit_conjugate v') *ᵥ unit_conjugate v) := by
  have a := scaled_evaluation_set (k := 0) h.1
  have b := scaled_evaluation_set boolean_component_weight
  have c := scaled_evaluation_set hv'
  have j := (twisted_discriminant _ _ _).symm.trans (ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) (unit_conjugate y) (ad_level_one_maps_to_level_two c b))
  rw [complex_lift_vanishes h, ad_antisymmetric_simultaneous_diagonalization_lie (_ *ᵥ _)] at j
  rw [expansion_special_eigenspace_transform h boolean_component_weight hs, expansion_special_eigenspace_transform h (add_mem hv' boolean_component_weight) (add_mem hs (Submodule.smul_mem _ _ (ad_level_one_maps_to_level_two c b))), show unit_conjugate (v' + v) = unit_conjugate v' + unit_conjugate v from
    map_add (real_to_complex_linear_map_simultaneous_diagonalization_lie n) _ _]
  simp only [e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, ad_on_w_gives_negative_scalar c,
    ad_antisymmetric_simultaneous_diagonalization_lie (unit_conjugate v') (unit_conjugate y), ad_self_zero, ad_additive_adjoint_structure_constants, ad_grade_one_times_grade_two_is_zero c hs, ad_grade_one_times_grade_two_is_zero c (ad_level_one_maps_to_level_two b (ad_level_zero_maps_to_level_k a b)), ad_grade_one_times_grade_two_is_zero c (ad_level_one_maps_to_level_two c (ad_level_zero_maps_to_level_k a b)), ad_grade_one_times_grade_two_is_zero c (ad_level_one_maps_to_level_two c b), mulVec_zero]
  linear_combination (norm := module) (I / 2) • j
theorem equivariance_special_eigenspace_transform (ha : parabolic_automorphism_structure D.L a) (w : a *ᵥ bounded_of_le ℝ D.w = bounded_of_le ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (hs : s ∈ G D ℂ 2) :
    real_cast_bound_at_level a *ᵥ iterated_twist D y v s = iterated_twist D (a *ᵥ y) (a *ᵥ v) s := by
  simp only [factorization_special_eigenspace_transform, e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add (real_cast_bound_at_level a), mulVec_sub (real_cast_bound_at_level a),
    mulVec_smul (real_cast_bound_at_level a), (is_nilpotent_iff_complexified.1 ha).commutator_x, ← preserves_special_eigenspace_transform, commutes_with_matrix_vector_mult, w, fixes_extends_to_complex f hs]
theorem G_is_in_domain (ha : parabolic_automorphism_structure D.L a) (w : a *ᵥ bounded_of_le ℝ D.w = bounded_of_le ℝ D.w) (m : v ∈ G D ℝ k) : a *ᵥ v ∈ G D ℝ k := by
  rw [group_G_membership, ← mulVec_smul, ← group_G_membership.1 m, W, ha.commutator_x, w]
theorem unit_stability_criterion (ha : parabolic_automorphism_structure D.L a) (e : a * a' = 1) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (m : ∀ μ ∈ affine_set D μ₀, real_cast_bound_at_level a *ᵥ μ ∈ affine_set D μ₀)
    (m' : ∀ μ ∈ affine_set D μ₀, real_cast_bound_at_level a' *ᵥ μ ∈ affine_set D μ₀) : preserves_structure D μ₀ a :=
  ⟨(isUnit_det_of_right_inverse e).ne_zero, ha, f, (image_subset_iff.2 m).antisymm fun μ q =>
    ⟨_, m' μ q, show real_cast_bound_at_level a *ᵥ _ = μ by rw [mulVec_mulVec, ← complexify_preserves_matrix_mul, e, one_is_one, one_mulVec]⟩⟩
theorem stability_implies_eigenspace_preservation (h : preserves_structure D μ₀ a) (m : μ ∈ affine_set D μ₀) : real_cast_bound_at_level a *ᵥ μ ∈ affine_set D μ₀ := h.2.2.2.le ⟨μ, m, rfl⟩
theorem stability_inverse (h : preserves_structure D μ₀ a) : preserves_structure D μ₀ a⁻¹ := by
  have e := nonsing_inv_mul a h.1.isUnit
  refine unit_stability_criterion (parabolic_automorphism_structure.action_preserves_membership h.2.1 (mul_eq_one_comm.1 e)) e (fun s m => ?_) (fun μ q => ?_) fun _ => stability_implies_eigenspace_preservation h
  · conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, e, one_mulVec]
  · obtain ⟨ν, q, rfl⟩ := h.2.2.2.ge q
    change real_cast_bound_at_level _ *ᵥ real_cast_bound_at_level a *ᵥ ν ∈ _
    rwa [mulVec_mulVec, ← complexify_preserves_matrix_mul, e, one_is_one, one_mulVec]
theorem unit_product (h : preserves_structure D μ₀ a) (h' : preserves_structure D μ₀ b) : preserves_structure D μ₀ (a * b) :=
  unit_stability_criterion (a' := b⁻¹ * a⁻¹) (parabolic_automorphism_structure.mul h.2.1 h'.2.1) (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ h'.1.isUnit, mul_nonsing_inv _ h.1.isUnit])
    (fun s m => by rw [← mulVec_mulVec, h'.2.2.1 s m, h.2.2.1 s m]) (fun μ q => by rw [complexify_preserves_matrix_mul, ← mulVec_mulVec]; exact stability_implies_eigenspace_preservation h (stability_implies_eigenspace_preservation h' q))
    fun μ q => by rw [complexify_preserves_matrix_mul, ← mulVec_mulVec]; exact stability_implies_eigenspace_preservation (stability_inverse h') (stability_implies_eigenspace_preservation (stability_inverse h) q)
theorem one_is_in_domain : preserves_structure D μ₀ 1 :=
  unit_stability_criterion (fun _ => by simp) (mul_one 1) (fun _ _ => one_mulVec _) (by simp [one_is_one]) (by simp [one_is_one])
theorem exp_ad_trivial_weight_and_grade2 (w : def_root_group_frobenius D) (covering_property_fast_growing_bounds_algebraic : Y ∈ G D ℝ 0) (eigenvalue_condition_pullback : iterated_power_tower_bounded_height_finiteness D ℝ Y = 0) :
    exp (ad D.L ℝ Y) *ᵥ bounded_of_le ℝ D.w = bounded_of_le ℝ D.w ∧ ∀ s ∈ G D ℝ 2, exp (ad D.L ℝ Y) *ᵥ s = s :=
  ⟨exp_nilpotent_kernel_fixed (by rw [ad_on_w_gives_negative_scalar covering_property_fast_growing_bounds_algebraic]; simp), fun s m => exp_nilpotent_kernel_fixed (by rw [ad_x_mul_vec_G2_eigenvalue w _ m, eigenvalue_condition_pullback]; simp)⟩
theorem exp_ad_preserves_orbit (covering_property_fast_growing_bounds_algebraic : Y ∈ G D ℝ 0) (eigenvalue_condition_pullback : iterated_power_tower_bounded_height_finiteness D ℝ Y = 0) (m : y ∈ has_relatively_compact_range D y₀) : exp (ad D.L ℝ Y) *ᵥ y ∈ has_relatively_compact_range D y₀ := by
  rw [has_relatively_compact_range, connectedComponentIn_eq m]
  refine (isPreconnected_range ((continuous_exp_smul_delta_alt (ad D.L ℝ Y)).matrix_mulVec (continuous_const (y := y)))).subset_connectedComponentIn
    ⟨0, by simp⟩ (range_subset_iff.2 fun t => ?_) ⟨1, by simp⟩
  have := exp_ad_trivial_weight_and_grade2 (perturbation_weight (has_relatively_compact_range.nondegenerate_implies_pure m)) ((G D ℝ 0).smul_mem t covering_property_fast_growing_bounds_algebraic) (by rw [iterated_power_tower_bounded_height_finiteness, smul_dotProduct, ← iterated_power_tower_bounded_height_finiteness, eigenvalue_condition_pullback, smul_zero])
  exact ad_smul_linear_bilinear_symplectic_bounds (L := D.L) t Y ▸ (co_exp_ad_eq_xi (exp_conjugation_formula _) (exp_delta_mul_exp_neg_delta _) this.1 this.2 (has_relatively_compact_range.nondegenerate_implies_pure m)).1
theorem orbit_characterization_via_exp (h : is_admissible_sub D y₀) (m : y ∈ has_relatively_compact_range D y₀) : ∃ Y ∈ G D ℝ 0, iterated_power_tower_bounded_height_finiteness D ℝ Y = 0 ∧ y = exp (ad D.L ℝ Y) *ᵥ y₀ := by
  obtain ⟨k, L', α, β, A⟩ := val_adjugate D
  obtain ⟨Z, -, -, e⟩ := (lie_algebra_property_instance k L' _ (A.special_mu_set h)).2.2.2.2.2.1 _ (A.mulvec_maps_to_image h m)
  obtain ⟨Y, covering_property_fast_growing_bounds_algebraic, eigenvalue_condition_pullback, rfl⟩ : ∃ Y ∈ G D ℝ 0, iterated_power_tower_bounded_height_finiteness D ℝ Y = 0 ∧ map_int_poly_to_rat ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.alpha_mul_u_in_grading_zero Z) ((G D ℝ 0).smul_mem _ w_is_grade_zero),
    by rw [unfolding_x, ad_injective_via_dot_product (perturbation_weight h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.alpha_mul_w_zero, A.alpha_beta_projection_identity, smul_zero, sub_zero]⟩
  exact ⟨Y, covering_property_fast_growing_bounds_algebraic, eigenvalue_condition_pullback, (A.bijective_linear_mul h).injOn m (exp_ad_preserves_orbit covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback (mem_connectedComponentIn h))
    (e.trans (by rw [mulVec_mulVec, mulVec_mulVec, LT.A.matrix_intertwines_exp (A.alpha_adjoint_commute Y)]))⟩
section
variable (h : is_admissible_sub D y₀) (boolean_component_weight : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2)
include h boolean_component_weight hs
theorem one_plus_ad_preserves_eigenspace (m : s ∈ G D ℂ 2) (q : μ ∈ affine_set D (iterated_twist D y₀ v₀ s₀)) : (1 + ad D.L ℂ s) *ᵥ μ ∈ affine_set D (iterated_twist D y₀ v₀ s₀) := by
  obtain ⟨y, a, v, b, s', c, rfl⟩ := (height_bound_iff_monic_polynomial h boolean_component_weight hs).1 q
  exact (height_bound_iff_monic_polynomial h boolean_component_weight hs).2 ⟨y, a, v, b, _, add_mem m c, adds_grade_two c m⟩
theorem grade1_element_satisfies_stability (m : v ∈ G D ℝ 1) : preserves_structure D (iterated_twist D y₀ v₀ s₀) (scaled_lambda D v) := by
  have : ∀ v ∈ G D ℝ 1, ∀ μ ∈ affine_set D (iterated_twist D y₀ v₀ s₀), real_cast_bound_at_level (scaled_lambda D v) *ᵥ μ ∈ affine_set D (iterated_twist D y₀ v₀ s₀) := fun v m μ q => by
    obtain ⟨y, a, u, b, s, c, rfl⟩ := (height_bound_iff_monic_polynomial h boolean_component_weight hs).1 q
    exact (height_bound_iff_monic_polynomial h boolean_component_weight hs).2 ⟨y, a, _, add_mem m b, _, add_mem c (Submodule.smul_mem _ _ (ad_level_one_maps_to_level_two (scaled_evaluation_set m) (scaled_evaluation_set b))),
      by rw [cayley_exponential_complexification, adds_grade_one (has_relatively_compact_range.nondegenerate_implies_pure a) b c m]⟩
  exact unit_stability_criterion (cayley_exp_grade_k_plus_one m).1 (cayley_exp_grade_k_plus_one m).2.1 (cayley_exp_grade_k_plus_one m).2.2 (this _ m) (this _ (neg_mem m))
theorem one_plus_ad_L_real (m : t ∈ G D ℝ 2) : preserves_structure D (iterated_twist D y₀ v₀ s₀) (scaled_lambda D t) :=
  unit_stability_criterion (cayley_exp_grade_k_plus_one m).1 (cayley_exp_grade_k_plus_one m).2.1 (cayley_exp_grade_k_plus_one m).2.2 (fun _ q => by rw [cayley_exponential_complexification, e2_linear_on_grade_two (scaled_evaluation_set m)]; exact one_plus_ad_preserves_eigenspace h boolean_component_weight hs (scaled_evaluation_set m) q)
    fun _ q => by rw [cayley_exponential_complexification, e2_linear_on_grade_two (scaled_evaluation_set (neg_mem m))]; exact one_plus_ad_preserves_eigenspace h boolean_component_weight hs (scaled_evaluation_set (neg_mem m)) q
theorem exp_ad_stability_unit_eigenvalue (covering_property_fast_growing_bounds_algebraic : Y ∈ G D ℝ 0) (eigenvalue_condition_pullback : iterated_power_tower_bounded_height_finiteness D ℝ Y = 0) : preserves_structure D (iterated_twist D y₀ v₀ s₀) (exp (ad D.L ℝ Y)) := by
  have : ∀ Y ∈ G D ℝ 0, iterated_power_tower_bounded_height_finiteness D ℝ Y = 0 → ∀ μ ∈ affine_set D (iterated_twist D y₀ v₀ s₀), real_cast_bound_at_level (exp (ad D.L ℝ Y)) *ᵥ μ ∈ affine_set D (iterated_twist D y₀ v₀ s₀) :=
    fun Y covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback μ q => by
      obtain ⟨y, a, u, b, s, c, rfl⟩ := (height_bound_iff_monic_polynomial h boolean_component_weight hs).1 q
      have := exp_ad_trivial_weight_and_grade2 (perturbation_weight h) covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback
      exact (height_bound_iff_monic_polynomial h boolean_component_weight hs).2 ⟨_, exp_ad_preserves_orbit covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback a, _, G_is_in_domain (exp_conjugation_formula _) this.1 b, s, c, equivariance_special_eigenspace_transform (exp_conjugation_formula _) this.1 this.2 c⟩
  exact unit_stability_criterion (exp_conjugation_formula _) (exp_delta_mul_exp_neg_delta _) (exp_ad_trivial_weight_and_grade2 (perturbation_weight h) covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback).2 (this Y covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback)
    (ad_negation_simultaneous_diagonalization_lie (L := D.L) Y ▸ this _ (neg_mem covering_property_fast_growing_bounds_algebraic) (by rw [iterated_power_tower_bounded_height_finiteness, neg_dotProduct, ← iterated_power_tower_bounded_height_finiteness, eigenvalue_condition_pullback, neg_zero]))
end
theorem exponential_decay_bound_on_set (h : is_admissible_sub D y) (boolean_component_weight : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : real_cast_bound_at_level (scaled_lambda D v) *ᵥ iterated_twist D y 0 s = iterated_twist D y v s := by
  rw [cayley_exponential_complexification, adds_grade_one h (zero_mem _) hs boolean_component_weight]; simp [embedding_preserves_zero_special_eigenspace_transform]
theorem inverse_shift_cancels (h : is_admissible_sub D y) (boolean_component_weight : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : real_cast_bound_at_level (scaled_lambda D (-v)) *ᵥ iterated_twist D y v s = iterated_twist D y 0 s := by
  rw [← exponential_decay_bound_on_set h boolean_component_weight hs, mulVec_mulVec, ← complexify_preserves_matrix_mul, mul_eq_one_comm.1 (cayley_exp_grade_k_plus_one boolean_component_weight).2.1, one_is_one, one_mulVec]
theorem eigenspace_element_decomposition (h₀ : μ₀ ∈ special_mu_set D) (q : μ ∈ affine_set D μ₀) :
    ∃ a s, preserves_structure D μ₀ a ∧ s ∈ G D ℂ 2 ∧ μ = (real_cast_bound_at_level a * (1 + ad D.L ℂ s)) *ᵥ μ₀ := by
  obtain ⟨y₀, v₀, s₀, h, boolean_component_weight, hs, rfl⟩ := h₀
  obtain ⟨y, a, v, b, s, c, rfl⟩ := (height_bound_iff_monic_polynomial h boolean_component_weight hs).1 q
  obtain ⟨Y, covering_property_fast_growing_bounds_algebraic, eigenvalue_condition_pullback, rfl⟩ := orbit_characterization_via_exp h a
  have m : s - s₀ ∈ G D ℂ 2 := sub_mem c hs
  have := exp_ad_trivial_weight_and_grade2 (perturbation_weight h) covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback
  refine ⟨_, s - s₀, unit_product (grade1_element_satisfies_stability h boolean_component_weight hs b) (unit_product (exp_ad_stability_unit_eigenvalue h boolean_component_weight hs covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback) (grade1_element_satisfies_stability h boolean_component_weight hs (neg_mem (s := G D ℝ 1) boolean_component_weight))), m, ?_⟩
  change _ = _ *ᵥ iterated_twist D y₀ v₀ s₀
  rw [← mulVec_mulVec, adds_grade_two hs m, sub_add_cancel, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, ← mulVec_mulVec, ← mulVec_mulVec, inverse_shift_cancels h boolean_component_weight c,
    equivariance_special_eigenspace_transform (exp_conjugation_formula _) this.1 this.2 c, mulVec_zero, exponential_decay_bound_on_set (has_relatively_compact_range.nondegenerate_implies_pure a) b c]
end automorphic_transfer_framework.S
