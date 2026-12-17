import Proofs.alternating_form_basis

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.S
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Set
open NormedSpace (exp)
variable {n m : ℕ} {D : theta_structure_torus_fourier_theta_series n} {L' : structure_alt_jac m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ}
  {R : Type} [Field R] [CharZero R]

structure weight_split_data (D : theta_structure_torus_fourier_theta_series n) (L' : structure_alt_jac m) (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin m) ℚ) : Prop where
  inv : α * β = 1
  index_three : poly_p D ℚ * β = β
  ker : ∀ x, α *ᵥ x = 0 ↔ poly_p D ℚ * ad D.L ℚ x = 0
  hom : ∀ x, α * ad D.L ℚ x = ad L' ℚ (α *ᵥ x) * α
theorem coefficient_zero_on_inr {M : Matrix (Fin m) (Fin n) R} (h : ∀ x, poly_p D R * ad D.L R x = 0 → M *ᵥ x = 0) : M * poly_p D R = M := eigenvector_separation fun v => by
  rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  exact h _ (by rw [anticommutes_with_ad, mulVec_sub, (e_operators_on_grade_zero (zero_ring_subsingleton v)).1, sub_self, ad_zero_simultaneous_diagonalization_lie, zero_mul])
theorem val_adjugate (D : theta_structure_torus_fourier_theta_series n) : ∃ (m : ℕ) (L' : structure_alt_jac m), ∃ α β, weight_split_data D L' α β := by
  obtain ⟨m, L', α, β, a, b, c⟩ := coeff_is_integral (L := D.L) (LinearMap.ker (LinearMap.mulLeft ℚ (poly_p D ℚ) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ)) fun x y h => by
    change poly_p D ℚ * ad D.L ℚ _ = 0 at *
    rw [ad_antisymmetry_lie_algebra_adjoint_properties, mul_sub, ← mul_assoc, ← mul_assoc, h, ← ad_right_idempotent, mul_assoc _ _ (ad _ _ y), h]; simp
  exact ⟨m, L', α, poly_p D ℚ * β, by rw [← Matrix.mul_assoc, coefficient_zero_on_inr fun x => (b x).2, a], by rw [← Matrix.mul_assoc, is_idempotent], b, c⟩
namespace weight_split_data
variable (A : weight_split_data D L' α β) {x y : vec_2 n R}
include A
theorem alpha_beta_projection_identity (u : vec_2 m R) : map_int_poly_to_rat R α *ᵥ map_int_poly_to_rat R β *ᵥ u = u := by rw [mulVec_mulVec, ← matrix_map_rat_cast_mul, A.inv, matrix_map_rat_cast_one, one_mulVec]
theorem alpha_mul_u_in_grading_zero (u : vec_2 m R) : map_int_poly_to_rat R β *ᵥ u ∈ G D R 0 := by rw [← A.index_three, matrix_map_rat_cast_mul, base_change_from_Q_special_eigenspace_transform_2, ← mulVec_mulVec]; exact zero_ring_subsingleton _
theorem alpha_mul_x_zero_iff : map_int_poly_to_rat R α *ᵥ x = 0 ↔ poly_p D R * ad D.L R x = 0 :=
  ⟨fun h => matrix_eq_of_map_linear_eq fun φ => by
    rw [← base_change_from_Q_special_eigenspace_transform_2, map_mul_coe_commute, ad_map_linear_eq, (A.ker _).1 (by rw [← map_mulVec_rational_matrix, h]; exact funext fun _ => φ.map_zero), Matrix.map_zero _ φ.map_zero],
  fun h => vec_eq_of_map_linear_eq_zero fun φ => by rw [map_mulVec_rational_matrix, A.ker, ← ad_map_linear_eq, ← map_mul_coe_commute, base_change_from_Q_special_eigenspace_transform_2, h, Matrix.map_zero _ φ.map_zero]⟩
theorem alpha_adjoint_commute (x : vec_2 n R) : map_int_poly_to_rat R α * ad D.L R x = ad L' R (map_int_poly_to_rat R α *ᵥ x) * map_int_poly_to_rat R α :=
  matrix_eq_of_map_linear_eq fun φ => by rw [map_mul_coe_commute, right_mul_map_phi_commutes, ad_map_linear_eq, ad_map_linear_eq, map_mulVec_rational_matrix, A.hom]
theorem alpha_adjoint_bilinear (x y : vec_2 n R) : map_int_poly_to_rat R α *ᵥ ad D.L R x *ᵥ y = ad L' R (map_int_poly_to_rat R α *ᵥ x) *ᵥ map_int_poly_to_rat R α *ᵥ y := by
  rw [mulVec_mulVec, A.alpha_adjoint_commute, ← mulVec_mulVec]
theorem alpha_mul_projection_eq_alpha : map_int_poly_to_rat R α * poly_p D R = map_int_poly_to_rat R α := coefficient_zero_on_inr fun _ => A.alpha_mul_x_zero_iff.2
theorem alpha_mul_w_zero : map_int_poly_to_rat R α *ᵥ bounded_of_le R D.w = 0 := A.alpha_mul_x_zero_iff.2 (eigenvector_separation fun v => by
  rw [anticommutes_with_ad, (e_operators_on_grade_zero w_is_grade_zero).1, ← mulVec_mulVec, ← W, group_G_membership.1 (zero_ring_subsingleton v)]; simp)
theorem alpha_x_zero_iff_orthogonal (hx : x ∈ G D R 0) : map_int_poly_to_rat R α *ᵥ x = 0 ↔ ∀ y ∈ G D R 0, ad D.L R x *ᵥ y = 0 := by
  rw [A.alpha_mul_x_zero_iff, anticommutes_with_ad, (e_operators_on_grade_zero hx).1]
  exact ⟨fun h y m => by rw [← (e_operators_on_grade_zero m).1, mulVec_mulVec, h, zero_mulVec], fun h => eigenvector_separation fun v => by
    rw [← mulVec_mulVec, h _ (zero_ring_subsingleton v), zero_mulVec]⟩
theorem alpha_bilinear_trace_identity (x y : vec_2 n R) :
    (map_int_poly_to_rat R α *ᵥ x) ⬝ᵥ transpose_relation L' R *ᵥ map_int_poly_to_rat R α *ᵥ y = (poly_p D R * ad D.L R x * (poly_p D R * ad D.L R y)).trace := by
  have q : poly_p D R * ad D.L R y * map_int_poly_to_rat R β * map_int_poly_to_rat R α = poly_p D R * ad D.L R y := eigenvector_separation fun v => by
    have := congrArg (· *ᵥ y) (A.alpha_mul_x_zero_iff.1 (show map_int_poly_to_rat R α *ᵥ (v - map_int_poly_to_rat R β *ᵥ map_int_poly_to_rat R α *ᵥ v) = 0 by rw [mulVec_sub, A.alpha_beta_projection_identity, sub_self]))
    simp only [← mulVec_mulVec, zero_mulVec] at this ⊢
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, neg_eq_zero, mulVec_sub, mulVec_sub, sub_eq_zero] at this
    exact this.symm
  rw [ad_trace_bilinear_form, ← q, ← Matrix.mul_assoc, trace_mul_comm _ (map_int_poly_to_rat R α)]
  refine congrArg _ (eigenvector_separation fun u => ?_)
  simp only [← Matrix.mul_assoc, A.alpha_mul_projection_eq_alpha]
  simp only [← mulVec_mulVec, A.alpha_adjoint_bilinear]
  rw [mulVec_mulVec _ (map_int_poly_to_rat R α), A.alpha_mul_projection_eq_alpha, A.alpha_adjoint_bilinear, A.alpha_beta_projection_identity]
end weight_split_data

theorem cubic_element_adjoint_identity {L : structure_alt_jac n} {δ : sq_matrix n R} (d : ∀ y z, δ *ᵥ ad L R y *ᵥ z = ad L R (δ *ᵥ y) *ᵥ z + ad L R y *ᵥ δ *ᵥ z) {x u : vec_2 n R}
    (hx : (δ ^ 3) *ᵥ x = -(δ *ᵥ x)) (hu : (δ ^ 3) *ᵥ u = -(δ *ᵥ u))
    (h : (δ ^ 3) *ᵥ ad L R x *ᵥ δ *ᵥ u = -(δ *ᵥ ad L R x *ᵥ δ *ᵥ u)) :
    (1 + (2 : R) • δ ^ 2) *ᵥ ad L R ((1 + (2 : R) • δ ^ 2) *ᵥ x) *ᵥ u = ad L R x *ᵥ (1 + (2 : R) • δ ^ 2) *ᵥ u := by
  simp only [pow_three, ← mulVec_mulVec] at hx hu
  simp only [pow_three, pow_two, ← mulVec_mulVec, d, mulVec_add, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds,
    hx, hu, mulVec_neg, ad_negation_simultaneous_diagonalization_lie, neg_mulVec] at h ⊢
  linear_combination (norm := module) (4 / 3 : R) • h
theorem khatri_rao_transpose {L : structure_alt_jac n} (y : vec_2 n R) : (transpose_relation L R * left_mult_conjugation L y)ᵀ = transpose_relation L R * left_mult_conjugation L y := by
  have := ad_transpose_anti_commute (L := L) y
  simp only [left_mult_conjugation, transpose_mul, transpose_add, transpose_one, two_smul, pow_two, ad_trace_form_symmetric]
  linear_combination (norm := noncomm_ring) 2 * ((ad L R y)ᵀ * this - this * ad L R y)
variable {J J' J₀ d : vec_2 n ℝ}
theorem w_function_negation_symmetry (h : is_admissible_sub D J) {x : vec_2 n ℝ} (hx : x ∈ G D ℝ 0) (z : poly_p D ℝ * ad D.L ℝ x ≠ 0) :
    (poly_p D ℝ * ad D.L ℝ x * (poly_p D ℝ * ad D.L ℝ (left_mult_conjugation D.L J *ᵥ x))).trace < 0 := by
  obtain ⟨H, e⟩ : ∃ H : sq_matrix n ℝ, ∀ v, H *ᵥ v = poly_p D ℝ *ᵥ v - iterated_power_tower_bounded_height_finiteness D ℝ (poly_p D ℝ *ᵥ v) • bounded_of_le ℝ D.w :=
    ⟨(1 - vecMulVec (bounded_of_le ℝ D.w) _) * poly_p D ℝ, fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, iterated_power_tower_bounded_height_finiteness, dotProduct_comm]⟩
  have h0 : ∀ v, H *ᵥ v ∈ G D ℝ 0 := fun v => e v ▸ sub_mem (zero_ring_subsingleton v) ((G D ℝ 0).smul_mem _ w_is_grade_zero)
  have h1 : ∀ y ∈ G D ℝ 0, poly_p D ℝ * ad D.L ℝ y = ad D.L ℝ y * H ∧ H * (ad D.L ℝ y * H) = ad D.L ℝ y * H := fun y m =>
    ⟨eigenvector_separation fun v => by rw [anticommutes_with_ad, (e_operators_on_grade_zero m).1, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_sub, mulVec_smul, ad_on_w_gives_negative_scalar m]; simp,
      eigenvector_separation fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, e, (e_operators_on_grade_zero (ad_preserves_grading m (h0 v))).1, ad_mul_vec_is_zero, zero_smul, sub_zero]⟩
  have mt : left_mult_conjugation D.L J *ᵥ x ∈ G D ℝ 0 := by
    rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem hx ((G D ℝ 0).smul_mem _ (ad_preserves_grading (j := 0) h.1 (ad_preserves_grading (j := 0) h.1 hx)))
  have h2 : left_mult_conjugation D.L J * (ad D.L ℝ (left_mult_conjugation D.L J *ᵥ x) * H) = ad D.L ℝ x * left_mult_conjugation D.L J * H := eigenvector_separation fun v => by
    simp only [← mulVec_mulVec]
    exact cubic_element_adjoint_identity (twisted_discriminant J) (h.2.1 _ hx).1 (h.2.1 _ (h0 v)).1 (h.2.1 _ (ad_preserves_grading hx (ad_preserves_grading (j := 0) h.1 (h0 v)))).1
  refine LT.A.trace_nonneg_from_posdef (Q := -(Hᵀ * (transpose_relation D.L ℝ * left_mult_conjugation D.L J) * H) + (1 - H)ᵀ * (1 - H)) (PosDef.of_dotProduct_mulVec_pos ?_ fun v v0 => ?_) ?_ z
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_add, transpose_neg, transpose_mul, transpose_mul Hᵀ, khatri_rao_transpose, transpose_mul]; simp [mul_assoc]
  · rw [star_trivial, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec _ (1 - H)ᵀ,
      dotProduct_mulVec v, dotProduct_mulVec v, vecMul_transpose, vecMul_transpose]
    by_cases c : H *ᵥ v = 0
    · rw [sub_mulVec, c]
      simpa using (dotProduct_self_star_pos_iff (v := v)).2 v0
    · have := (h.2.1 _ (h0 v)).2 c (e v ▸ ad_injective_via_dot_product (perturbation_weight h) _)
      exact add_pos_of_pos_of_nonneg (neg_pos.2 this) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  · have a := congrArg transpose (h1 x hx).2
    have b := (h1 _ mt).2
    have c := ad_transpose_anti_commute (L := D.L) x
    rw [(h1 x hx).1, (h1 _ mt).1]
    simp only [transpose_mul, transpose_sub, transpose_one] at a ⊢
    linear_combination (norm := noncomm_ring) -(a * (transpose_relation D.L ℝ * left_mult_conjugation D.L J * H + 1 - H)) - Hᵀ * c * left_mult_conjugation D.L J * H -
      Hᵀ * transpose_relation D.L ℝ * h2 - (Hᵀ * transpose_relation D.L ℝ * left_mult_conjugation D.L J + 1 - Hᵀ) * b
theorem weight_split_data.special_mu_set (A : weight_split_data D L' α β) (h : is_admissible_sub D J) : map_int_poly_to_rat ℝ α *ᵥ J ∈ almost_complex_lattice_automorphic.special_mu_set L' := by
  refine ⟨eigenvector_separation fun u => ?_, PosDef.of_dotProduct_mulVec_pos (congrArg (-·) (khatri_rao_transpose _)) fun u u0 => ?_⟩
  · simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_neg, A.alpha_adjoint_bilinear, A.alpha_beta_projection_identity] using congrArg (map_int_poly_to_rat ℝ α *ᵥ ·) (h.2.1 _ (A.alpha_mul_u_in_grading_zero u)).1
  · have := w_function_negation_symmetry h (A.alpha_mul_u_in_grading_zero u) fun z => u0 ((A.alpha_beta_projection_identity u).symm.trans (A.alpha_mul_x_zero_iff.2 z))
    rw [← A.alpha_bilinear_trace_identity] at this
    simpa only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, left_mult_conjugation, pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      mulVec_add (map_int_poly_to_rat ℝ α), mulVec_smul (map_int_poly_to_rat ℝ α), A.alpha_adjoint_bilinear, A.alpha_beta_projection_identity] using this

def hermitian_complex_structure (D : theta_structure_torus_fourier_theta_series n) (J χ : vec_2 n ℝ) : Prop := ∀ v ∈ G D ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v
theorem co_exp_ad_eq_xi {a a' : sq_matrix n ℝ} (ha : parabolic_automorphism_structure D.L a) (e : a * a' = 1) (w : a *ᵥ bounded_of_le ℝ D.w = bounded_of_le ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s)
    (h : is_admissible_sub D J) : is_admissible_sub D (a *ᵥ J) ∧ ∀ χ, hermitian_complex_structure D J χ → hermitian_complex_structure D (a *ᵥ J) χ := by
  have g : ∀ {b : sq_matrix n ℝ}, parabolic_automorphism_structure D.L b → b *ᵥ bounded_of_le ℝ D.w = bounded_of_le ℝ D.w → ∀ k, ∀ x ∈ G D ℝ k, b *ᵥ x ∈ G D ℝ k := fun hb w k x m => by
    rw [group_G_membership, ← mulVec_smul, ← group_G_membership.1 m, W, hb.commutator_x, w]
  have s : ∀ k, ∀ x ∈ G D ℝ k, ∃ y ∈ G D ℝ k, (x ≠ 0 → y ≠ 0) ∧ x = a *ᵥ y := fun k x m => by
    have : x = a *ᵥ a' *ᵥ x := by rw [mulVec_mulVec, e, one_mulVec]
    refine ⟨_, g (ha.action_preserves_membership e) ?_ k x m, fun x0 z => x0 (by rw [this, z, mulVec_zero]), this⟩
    conv_lhs => rw [← w, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
  have k : ∀ u v, (a *ᵥ u) ⬝ᵥ transpose_relation D.L ℝ *ᵥ a *ᵥ v = u ⬝ᵥ transpose_relation D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ha.transpose_relation e]
  have p : ∀ χ, hermitian_complex_structure D J χ → hermitian_complex_structure D (a *ᵥ J) χ := fun χ p v m v0 => by
    obtain ⟨y, my, y0_in_domain_X, rfl⟩ := s _ v m
    rw [← ha.commutator_x, ← ha.commutator_x, f _ (ad_preserves_grading my (ad_preserves_grading (j := 0) h.1 my))]
    exact p y my (y0_in_domain_X v0)
  obtain ⟨h0, h1, ⟨χ, h2⟩, h3⟩ := h
  refine ⟨⟨g ha w 0 J h0, fun x m => ?_, ⟨χ, fun v m => ⟨?_, p χ (fun v m => (h2 v m).2) v m⟩⟩, fun s m => ?_⟩, p⟩
  · obtain ⟨y, my, y0_in_domain_X, rfl⟩ := s _ x m
    refine ⟨?_, fun x0 q => ?_⟩
    · simpa only [pow_three, ← mulVec_mulVec, mulVec_neg, ha.commutator_x] using congrArg (a *ᵥ ·) (h1 y my).1
    · have := (h1 y my).2 (y0_in_domain_X x0) (by rw [← k, w, q])
      rw [← mulVec_mulVec, ← k] at this
      simpa only [pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, mulVec_add a, mulVec_smul a, ha.commutator_x] using this
  · obtain ⟨y, my, -, rfl⟩ := s _ v m
    simpa only [pow_two, ← mulVec_mulVec, smul_mulVec, mulVec_smul a, mulVec_neg, ha.commutator_x] using congrArg (a *ᵥ ·) (h2 y my).1
  · rw [← f s m, ← ha.commutator_x, h3 s m, mulVec_zero]
theorem exp_nilpotent_kernel_fixed {N : sq_matrix n ℝ} {v : vec_2 n ℝ} (h : N *ᵥ v = 0) : exp N *ᵥ v = v := funext fun i => by
  have := LT.A.matrix_intertwines_exp (φ := of fun i (_ : Fin 1) => v i) (M := 0) (N := N)
    ((Matrix.mul_zero _).trans (Matrix.ext fun i _ => (congrFun h i).symm))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact (congrFun (congrFun this i) 0).symm
abbrev has_relatively_compact_range (D : theta_structure_torus_fourier_theta_series n) (J₀ : vec_2 n ℝ) := connectedComponentIn {J | is_admissible_sub D J} J₀
def germ_data_structure (D : theta_structure_torus_fourier_theta_series n) (α : Matrix (Fin m) (Fin n) ℚ) (J₀ J : vec_2 n ℝ) : Prop := (∀ χ, hermitian_complex_structure D J₀ χ → hermitian_complex_structure D J χ) ∧
  ∀ z ∈ G D ℝ 0, map_int_poly_to_rat ℝ α *ᵥ z = 0 → z ⬝ᵥ transpose_relation D.L ℝ *ᵥ (J - J₀) = 0
theorem has_relatively_compact_range.nondegenerate_implies_pure (h : J ∈ has_relatively_compact_range D J₀) : is_admissible_sub D J := connectedComponentIn_subset {J | is_admissible_sub D J} J₀ h
namespace weight_split_data
variable (A : weight_split_data D L' α β)
include A
theorem mulvec_maps_to_image (h : is_admissible_sub D J₀) : MapsTo (map_int_poly_to_rat ℝ α).mulVec (has_relatively_compact_range D J₀) (almost_complex_lattice_automorphic.affine_set L' (map_int_poly_to_rat ℝ α *ᵥ J₀)) := fun _ m =>
  (isPreconnected_connectedComponentIn.image (map_int_poly_to_rat ℝ α).mulVec
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := almost_complex_lattice_automorphic.special_mu_set L')
    (mem_image_of_mem _ (mem_connectedComponentIn h)) (image_subset_iff.2 fun _ q => A.special_mu_set (has_relatively_compact_range.nondegenerate_implies_pure q)) (mem_image_of_mem _ m)
theorem surj_onto_image (h : is_admissible_sub D J₀) {y : vec_2 m ℝ} (hy : y ∈ almost_complex_lattice_automorphic.affine_set L' (map_int_poly_to_rat ℝ α *ᵥ J₀)) : ∃ J ∈ has_relatively_compact_range D J₀, map_int_poly_to_rat ℝ α *ᵥ J = y ∧ germ_data_structure D α J₀ J := by
  obtain ⟨Z, -, -, rfl⟩ := (lie_algebra_property_instance m L' _ (A.special_mu_set h)).2.2.2.2.2.1 y hy
  obtain ⟨Y, covering_property_fast_growing_bounds_algebraic, eigenvalue_condition_pullback, rfl⟩ : ∃ Y ∈ G D ℝ 0, iterated_power_tower_bounded_height_finiteness D ℝ Y = 0 ∧ map_int_poly_to_rat ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.alpha_mul_u_in_grading_zero Z) ((G D ℝ 0).smul_mem _ w_is_grade_zero),
    by rw [unfolding_x, ad_injective_via_dot_product (perturbation_weight h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.alpha_mul_w_zero, A.alpha_beta_projection_identity, smul_zero, sub_zero]⟩
  have p := fun t : ℝ => co_exp_ad_eq_xi (a := exp (t • ad D.L ℝ Y)) (ad_smul_linear_bilinear_symplectic_bounds (L := D.L) t Y ▸ exp_conjugation_formula _) (exp_delta_mul_exp_neg_delta _)
    (exp_nilpotent_kernel_fixed (by rw [smul_mulVec, ad_on_w_gives_negative_scalar covering_property_fast_growing_bounds_algebraic]; simp)) (fun s m => exp_nilpotent_kernel_fixed (by rw [smul_mulVec, ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) _ m, eigenvalue_condition_pullback]; simp)) h
  refine ⟨exp (ad D.L ℝ Y) *ᵥ J₀, (isPreconnected_range ((continuous_exp_smul_delta_alt (ad D.L ℝ Y)).matrix_mulVec
    (continuous_const (y := J₀)))).subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 fun t => (p t).1) ⟨1, by simp⟩,
    by rw [mulVec_mulVec, LT.A.matrix_intertwines_exp (A.alpha_adjoint_commute Y), mulVec_mulVec], by simpa using (p 1).2, fun z z0 q => ?_⟩
  rw [mulVec_sub, dotProduct_sub, sub_eq_zero]
  conv_lhs => rw [← exp_nilpotent_kernel_fixed (N := ad D.L ℝ Y) (v := z) (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, (A.alpha_x_zero_iff_orthogonal z0).1 q Y covering_property_fast_growing_bounds_algebraic, neg_zero])]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (exp_conjugation_formula Y).transpose_relation (exp_delta_mul_exp_neg_delta _)]
theorem cast_vec_int_to_rat (h : is_admissible_sub D J) (d0 : d ∈ G D ℝ 0) (q : map_int_poly_to_rat ℝ α *ᵥ d = 0) (a : bounded_of_le ℝ D.w ⬝ᵥ transpose_relation D.L ℝ *ᵥ d = 0)
    (b : d ⬝ᵥ transpose_relation D.L ℝ *ᵥ d = 0) : d = 0 := by_contra fun z => by
  have := (h.2.1 d d0).2 z ((dot_product_symmetry _ _).trans a)
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie J d, (A.alpha_x_zero_iff_orthogonal d0).1 q J h.1] at this
  simp [b] at this
theorem uniform_ball (h : is_admissible_sub D J) (h' : is_admissible_sub D J') (q : map_int_poly_to_rat ℝ α *ᵥ (J - J') = 0) : ad D.L ℝ (J - J') ^ 3 = -ad D.L ℝ (J - J') := by
  have z := (A.alpha_x_zero_iff_orthogonal (sub_mem (S := Submodule ℝ _) h.1 h'.1)).1 q
  have c := congrArg (ad D.L ℝ) (z J h.1)
  have total_scale : ∀ s ∈ G D ℝ 2, ad D.L ℝ (J - J') *ᵥ s = 0 := fun s m => by rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, h.2.2.2 s m, h'.2.2.2 s m, sub_zero]
  refine eigenvector_separation fun v => ?_
  rw [← c_vertex_element (D := D) v]
  simp only [mulVec_add, neg_mulVec, z _ (zero_ring_subsingleton v), total_scale _ (double_poly_map v)]
  rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec (lie_adjoint_and_bilinear_forms D ℝ *ᵥ v), z _ (zero_ring_subsingleton v), total_scale _ (double_poly_map v), ← pow_succ]
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, ad_zero_simultaneous_diagonalization_lie, ad_subtractive_simultaneous_diagonalization_lie] at c
  have a1 := congrArg (ad D.L ℝ J *ᵥ ·) (h.2.2.1.choose_spec _ (identity_map_ofReal v)).1
  have a2 := (h.2.2.1.choose_spec _ (ad_preserves_grading (j := 0) h'.1 (identity_map_ofReal v))).1
  have a3 := congrArg (ad D.L ℝ J *ᵥ ·) (h'.2.2.1.choose_spec _ (identity_map_ofReal v)).1
  have a_le_t_minus_invR_times_J_with_Q := congrArg (ad D.L ℝ J' *ᵥ ·) (h'.2.2.1.choose_spec _ (identity_map_ofReal v)).1
  rw [ad_subtractive_simultaneous_diagonalization_lie]
  generalize ad D.L ℝ J = X, ad D.L ℝ J' = Y at *
  rw [show (X - Y) ^ (2 + 1) = X * X ^ 2 - (X ^ 2 * Y + X ^ 2 * Y + X ^ 2 * Y) + (X * Y ^ 2 + X * Y ^ 2 + X * Y ^ 2) - Y * Y ^ 2 by
    linear_combination (norm := noncomm_ring) 2 * (X * c) + c * X - 2 * (c * Y) - Y * c]
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, mulVec_neg, mulVec_zero] at *
  linear_combination (norm := module) (4 : ℝ)⁻¹ • (a1 - (3 : ℝ) • a2 + (3 : ℝ) • a3 - a_le_t_minus_invR_times_J_with_Q)
theorem span_of_algebra_map_image (h : is_admissible_sub D J₀) (left_kernel_of_one_minus_eps : J ∈ has_relatively_compact_range D J₀) : germ_data_structure D α J₀ J := by
  obtain ⟨Q, e⟩ : ∃ Q : sq_matrix n ℝ, ∀ v x, v ⬝ᵥ Q *ᵥ x = (poly_p D ℝ *ᵥ v - map_int_poly_to_rat ℝ β *ᵥ map_int_poly_to_rat ℝ α *ᵥ v) ⬝ᵥ transpose_relation D.L ℝ *ᵥ x :=
    ⟨(poly_p D ℝ - map_int_poly_to_rat ℝ β * map_int_poly_to_rat ℝ α)ᵀ * transpose_relation D.L ℝ, fun v x => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sub_mulVec, mulVec_mulVec]⟩
  obtain ⟨Λ, l⟩ := ((map_int_poly_to_rat ℝ α).mulVecLin.prod (Q.mulVecLin.prod (1 - poly_p D ℝ).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x q => by
      obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ : map_int_poly_to_rat ℝ α *ᵥ x = 0 ∧ Q *ᵥ x = 0 ∧ (1 - poly_p D ℝ) *ᵥ x = 0 := 
        ⟨congrArg Prod.fst q, congrArg (·.2.1) q, congrArg (·.2.2) q⟩
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at ev_negation_identity
      exact A.cast_vec_int_to_rat h (ev_negation_identity ▸ zero_ring_subsingleton x) q_bracket_bound (by simpa [pm_identity, A.alpha_mul_w_zero, e_operators_on_grade_zero w_is_grade_zero, -mulVec_mulVec] using (e (bounded_of_le ℝ D.w) x).symm)
        (by simpa [pm_identity, q_bracket_bound, ← ev_negation_identity, -mulVec_mulVec] using (e x x).symm))
  let f := fun J => (1 + ad D.L ℝ (Λ (0, Q *ᵥ (J - J₀), 0)) ^ 2).det
  have k : ∀ J ∈ has_relatively_compact_range D J₀, f J ≠ 0 → f J = 1 ∧ germ_data_structure D α J₀ J := fun J m z => by
    obtain ⟨J', m', q, p⟩ := A.surj_onto_image h (A.mulvec_maps_to_image h m)
    have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (has_relatively_compact_range.nondegenerate_implies_pure m).1 (has_relatively_compact_range.nondegenerate_implies_pure m').1
    have q' : map_int_poly_to_rat ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
    have e1 : Q *ᵥ (J' - J₀) = 0 := dotProduct_self_eq_zero.1 ((e _ _).trans (p.2 _ (sub_mem (zero_ring_subsingleton _) (A.alpha_mul_u_in_grading_zero _))
      (by rw [mulVec_sub, A.alpha_beta_projection_identity, mulVec_mulVec, A.alpha_mul_projection_eq_alpha, sub_self])))
    have e2 : Λ (0, Q *ᵥ (J - J₀), 0) = J - J' := (congrArg Λ (Prod.ext q'.symm (Prod.ext
      (show _ = Q *ᵥ (J - J') by rw [← sub_add_sub_cancel J J' J₀, mulVec_add, e1, add_zero])
      (show 0 = (1 - poly_p D ℝ) *ᵥ (J - J') by rw [sub_mulVec, (e_operators_on_grade_zero d0).1, one_mulVec, sub_self])))).trans (LinearMap.congr_fun l _)
    simp only [f, e2] at z ⊢
    have g_inverse_lipschitz : ad D.L ℝ (J - J') = 0 := ((isUnit_iff_isUnit_det _).2 z.isUnit).mul_left_eq_zero.1 (by
      linear_combination (norm := noncomm_ring) A.uniform_ball (has_relatively_compact_range.nondegenerate_implies_pure m) (has_relatively_compact_range.nondegenerate_implies_pure m') q')
    exact ⟨by simp [g_inverse_lipschitz], sub_eq_zero.1 (A.cast_vec_int_to_rat h d0 q' (by simp [ad_trace_bilinear_form, g_inverse_lipschitz]) (by simp [ad_trace_bilinear_form, g_inverse_lipschitz])) ▸ p⟩
  have c : Continuous f := (continuous_const.add (((ad_linear_map_simultaneous_diagonalization_lie D.L ℝ ∘ₗ Λ).continuous_of_finiteDimensional.comp (continuous_const.prodMk
    ((continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).prodMk continuous_const))).pow 2)).matrix_det
  refine (k J left_kernel_of_one_minus_eps fun z => ?_).2
  obtain ⟨J', m, q⟩ := isPreconnected_connectedComponentIn.intermediate_value left_kernel_of_one_minus_eps (mem_connectedComponentIn h) c.continuousOn
    (show (2⁻¹ : ℝ) ∈ _ from ⟨by rw [z]; norm_num, by simp [f, Prod.mk_zero_zero, ad_zero_simultaneous_diagonalization_lie]; norm_num⟩)
  have := (k J' m (by rw [q]; norm_num)).1
  norm_num [q] at this
theorem bijective_linear_mul (h : is_admissible_sub D J₀) : BijOn (map_int_poly_to_rat ℝ α).mulVec (has_relatively_compact_range D J₀) (almost_complex_lattice_automorphic.affine_set L' (map_int_poly_to_rat ℝ α *ᵥ J₀)) := by
  refine ⟨A.mulvec_maps_to_image h, fun J m J' m' q => ?_, fun y hy => (A.surj_onto_image h hy).imp fun _ a => ⟨a.1, a.2.1⟩⟩
  have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (has_relatively_compact_range.nondegenerate_implies_pure m).1 (has_relatively_compact_range.nondegenerate_implies_pure m').1
  have q' : map_int_poly_to_rat ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
  have k : ∀ z ∈ G D ℝ 0, map_int_poly_to_rat ℝ α *ᵥ z = 0 → z ⬝ᵥ transpose_relation D.L ℝ *ᵥ (J - J') = 0 := fun z a b => by
    rw [← sub_sub_sub_cancel_right J J' J₀, mulVec_sub, dotProduct_sub, (A.span_of_algebra_map_image h m).2 z a b, (A.span_of_algebra_map_image h m').2 z a b, sub_zero]
  exact sub_eq_zero.1 (A.cast_vec_int_to_rat h d0 q' (k _ w_is_grade_zero A.alpha_mul_w_zero) (k _ d0 q'))
theorem matrix_full_rank : α.rank = m :=
  le_antisymm (rank_le_height α) (by simpa [A.inv] using rank_mul_le_left α β)
end weight_split_data
theorem shift_deriv : ring_homomorphism_transfer := fun _ D J₀ h =>
  let ⟨m, L', α, _, A⟩ := val_adjugate D
  ⟨⟨m, L', _, A.special_mu_set h⟩, α, A.matrix_full_rank, A.hom, fun _ hx => A.alpha_x_zero_iff_orthogonal (R := ℚ) hx, rfl, A.bijective_linear_mul h, fun _ left_kernel_of_one_minus_eps z z0 q =>
    (A.span_of_algebra_map_image h left_kernel_of_one_minus_eps).2 _ (G_map_ring_hom (Rat.castHom ℝ) z0) ((map_rational_matrix_mulVec α z).trans (funext fun i => by simp [q]))⟩
end automorphic_transfer_framework.S
