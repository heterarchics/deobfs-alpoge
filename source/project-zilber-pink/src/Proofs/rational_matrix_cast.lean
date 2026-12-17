import Proofs.automorphic_transfer_framework
import Proofs.lattice_embedding_galois

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.S
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {L : structure_alt_jac n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {a b c : Type}

def map_int_poly_to_rat (R : Type) [Field R] (A : Matrix a b ℚ) : Matrix a b R := A.map (Rat.cast : ℚ → R)
theorem matrix_map_rat_cast_mul [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : map_int_poly_to_rat R (A * B) = map_int_poly_to_rat R A * map_int_poly_to_rat R B :=
  Matrix.map_mul (f := Rat.castHom R)
theorem matrix_map_rat_cast_one [DecidableEq a] : map_int_poly_to_rat R (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_map_rat_cast_rat (A : Matrix a b ℚ) : map_int_poly_to_rat ℚ A = A := rfl
theorem vec_map_rat_cast_rat (x : vec_2 n ℚ) : bounded_of_le ℚ x = x := rfl
theorem rational_matrix_map_compat (f : R →+* R') (A : Matrix a b ℚ) : (map_int_poly_to_rat R A).map f = map_int_poly_to_rat R' A := Matrix.ext fun _ _ => map_ratCast f _
theorem vec_map_rat_cast_compat_ring_hom (f : R →+* R') (x : vec_2 n ℚ) : f ∘ bounded_of_le R x = bounded_of_le R' x := funext fun _ => map_ratCast f _
theorem map_rational_matrix_mulVec (A : Matrix a (Fin n) ℚ) (x : vec_2 n ℚ) : map_int_poly_to_rat R A *ᵥ bounded_of_le R x = fun i => ((A *ᵥ x) i : R) :=
  funext fun i => ((Rat.castHom R).map_mulVec A x i).symm
theorem map_ad_map (f : R →+* R') (x : vec_2 n R) : (ad L R x).map f = ad L R' (f ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem dL_coe_commute : map_int_poly_to_rat R (transpose_relation L ℚ) = transpose_relation L R := by ext; simp [map_int_poly_to_rat, transpose_relation]
theorem matrix_eq_of_map_linear_eq {M N : Matrix a b R} (h : ∀ φ : R →ₗ[ℚ] ℚ, M.map φ = N.map φ) : M = N := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h φ) i) j)
theorem vec_eq_of_map_linear_eq_zero {x : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 := funext fun i =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
section
variable (φ : R →ₗ[ℚ] ℚ)
theorem map_mulVec_rational_matrix [Fintype b] (A : Matrix a b ℚ) (y : b → R) : φ ∘ (map_int_poly_to_rat R A *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by simp [map_int_poly_to_rat, mulVec, dotProduct, ← Rat.smul_def]
theorem map_mul_coe_commute [Fintype b] (A : Matrix a b ℚ) (M : Matrix b c R) : (map_int_poly_to_rat R A * M).map φ = A * M.map φ := by
  ext; simp [map_int_poly_to_rat, mul_apply, ← Rat.smul_def]
theorem right_mul_map_phi_commutes [Fintype b] (M : Matrix a b R) (A : Matrix b c ℚ) : (M * map_int_poly_to_rat R A).map φ = M.map φ * A := by
  ext; simp [map_int_poly_to_rat, mul_apply, mul_comm (M _ _), ← Rat.smul_def, mul_comm (φ _)]
theorem ad_map_linear_eq (x : vec_2 n R) : (ad L R x).map φ = ad L ℚ (φ ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, mul_comm (x _), ← zsmul_eq_mul, mul_comm (φ _)]
theorem map_smul_rational_matrix_special_eigenspace_transform (t : R) (A : Matrix a b ℚ) : (t • map_int_poly_to_rat R A).map φ = φ t • A := by
  ext; simp [map_int_poly_to_rat, mul_comm t, ← Rat.smul_def, mul_comm (φ _)]
theorem map_dot_product_rational_vector (x : vec_2 n R) (u : vec_2 n ℚ) : φ (x ⬝ᵥ bounded_of_le R u) = (φ ∘ x) ⬝ᵥ u := by
  simp [dotProduct, bounded_of_le, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
end

section
variable (D R)
def W : sq_matrix n R := ad D.L R (bounded_of_le R D.w)
def poly_p : sq_matrix n R := (2 : R)⁻¹ • ((W D R - 1) * (W D R - 2))
def poly_q : sq_matrix n R := W D R * (2 - W D R)
def lie_adjoint_and_bilinear_forms : sq_matrix n R := (2 : R)⁻¹ • (W D R * (W D R - 1))
def G (k : ℕ) : Submodule R (vec_2 n R) where
  carrier := to_onnf_abbrev D.L D.w R k
  add_mem' := fun h h' => (mulVec_add _ _ _).trans ((congrArg₂ (· + ·) h h').trans (smul_add _ _ _).symm)
  zero_mem' := (mulVec_zero _).trans (smul_zero _).symm
  smul_mem' := fun t _ h => (mulVec_smul _ _ _).trans ((congrArg (t • ·) h).trans (smul_comm _ _ _))
def iterated_power_tower_bounded_height_finiteness (x : vec_2 n R) : R := x ⬝ᵥ bounded_of_le R ((D.w ⬝ᵥ transpose_relation D.L ℚ *ᵥ D.w)⁻¹ • transpose_relation D.L ℚ *ᵥ D.w)
end
theorem group_G_membership {k : ℕ} {x : vec_2 n R} : x ∈ G D R k ↔ W D R *ᵥ x = (k : R) • x := Iff.rfl
section
variable (f : R →+* R')
theorem map_matrix_W_compat : f.mapMatrix (W D R) = W D R' := (map_ad_map f _).trans (by rw [vec_map_rat_cast_compat_ring_hom, W])
theorem map_matrix_half_commutes (M : sq_matrix n R) : f.mapMatrix ((2 : R)⁻¹ • M) = (2 : R')⁻¹ • f.mapMatrix M := by ext; simp [map_ofNat]
theorem map_idempotent_special_eigenspace_transform_2 : (poly_p D R).map f = poly_p D R' :=
  show f.mapMatrix _ = _ by simp only [poly_p, map_matrix_half_commutes, map_mul, map_sub, map_one, map_ofNat, map_matrix_W_compat]
theorem map_idempotent_special_eigenspace_transform_3 : (poly_q D R).map f = poly_q D R' := show f.mapMatrix _ = _ by simp only [poly_q, map_mul, map_sub, map_ofNat, map_matrix_W_compat]
theorem map_idempotent_special_eigenspace_transform_4 : (lie_adjoint_and_bilinear_forms D R).map f = lie_adjoint_and_bilinear_forms D R' :=
  show f.mapMatrix _ = _ by simp only [lie_adjoint_and_bilinear_forms, map_matrix_half_commutes, map_mul, map_sub, map_one, map_matrix_W_compat]
theorem G_map_ring_hom {k : ℕ} {x : vec_2 n R} (h : x ∈ G D R k) : f ∘ x ∈ G D R' k := funext fun i => by
  have := congrArg f (congrFun (group_G_membership.1 h) i)
  rw [f.map_mulVec] at this
  exact (congrArg (fun M : sq_matrix n R' => (M *ᵥ f ∘ x) i) (map_matrix_W_compat f)).symm.trans (this.trans (by simp))
theorem projection_commutes_with_map_special_eigenspace_transform (x : vec_2 n R) : f (iterated_power_tower_bounded_height_finiteness D R x) = iterated_power_tower_bounded_height_finiteness D R' (f ∘ x) := by rw [iterated_power_tower_bounded_height_finiteness, f.map_dotProduct, vec_map_rat_cast_compat_ring_hom, iterated_power_tower_bounded_height_finiteness]
end
theorem base_change_from_Q_special_eigenspace_transform_2 : map_int_poly_to_rat R (poly_p D ℚ) = poly_p D R := map_idempotent_special_eigenspace_transform_2 (Rat.castHom R)
theorem base_change_from_Q_special_eigenspace_transform_3 : map_int_poly_to_rat R (poly_q D ℚ) = poly_q D R := map_idempotent_special_eigenspace_transform_3 (Rat.castHom R)
theorem base_change_from_Q_special_eigenspace_transform_4 : map_int_poly_to_rat R (lie_adjoint_and_bilinear_forms D ℚ) = lie_adjoint_and_bilinear_forms D R := map_idempotent_special_eigenspace_transform_4 (Rat.castHom R)
theorem degree_2 : W D R * (W D R - 1) * (W D R - 2) = 0 := by
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_zero, map_matrix_W_compat] using
    congrArg (Rat.castHom R).mapMatrix (show W D ℚ * (W D ℚ - 1) * (W D ℚ - 2) = 0 from D.deg)
theorem scalar_two_mulvec_equals_smul (x : vec_2 n R) : (2 : sq_matrix n R) *ᵥ x = (2 : R) • x := by rw [← one_add_one_eq_two, add_mulVec, one_mulVec, two_smul]
theorem idempotents_sum_to_one : poly_p D R + poly_q D R + lie_adjoint_and_bilinear_forms D R = 1 := by
  refine smul_right_injective _ (two_ne_zero : (2 : R) ≠ 0) ?_
  simp only [poly_p, poly_q, lie_adjoint_and_bilinear_forms, smul_add, smul_inv_smul₀ (two_ne_zero : (2 : R) ≠ 0)]
  simp only [two_smul]
  noncomm_ring
theorem c_vertex_element (x : vec_2 n R) : poly_p D R *ᵥ x + poly_q D R *ᵥ x + lie_adjoint_and_bilinear_forms D R *ᵥ x = x := by rw [← add_mulVec, ← add_mulVec, idempotents_sum_to_one, one_mulVec]
theorem zero_ring_subsingleton (x : vec_2 n R) : poly_p D R *ᵥ x ∈ G D R 0 := by
  rw [group_G_membership, mulVec_mulVec, poly_p, mul_smul_comm, ← mul_assoc, degree_2]; simp
theorem identity_map_ofReal (x : vec_2 n R) : poly_q D R *ᵥ x ∈ G D R 1 := by
  rw [group_G_membership, mulVec_mulVec, show W D R * poly_q D R = poly_q D R by
    rw [poly_q]; linear_combination (norm := noncomm_ring) -degree_2 (D := D) (R := R), Nat.cast_one, one_smul]
theorem double_poly_map (x : vec_2 n R) : lie_adjoint_and_bilinear_forms D R *ᵥ x ∈ G D R 2 := by
  rw [group_G_membership, mulVec_mulVec, lie_adjoint_and_bilinear_forms, mul_smul_comm, show W D R * (W D R * (W D R - 1)) = 2 * (W D R * (W D R - 1)) by
    linear_combination (norm := noncomm_ring) degree_2 (D := D) (R := R), ← mul_smul_comm, ← mulVec_mulVec, scalar_two_mulvec_equals_smul, Nat.cast_ofNat]
variable {x y z : vec_2 n R} {j k : ℕ}
theorem e_operators_eigenvalues_on_grade_k (h : x ∈ G D R k) : poly_p D R *ᵥ x = (2⁻¹ * ((k - 1) * (k - 2)) : R) • x ∧ poly_q D R *ᵥ x = (k * (2 - k) : R) • x ∧
    lie_adjoint_and_bilinear_forms D R *ᵥ x = (2⁻¹ * (k * (k - 1)) : R) • x := by
  simp only [poly_p, poly_q, lie_adjoint_and_bilinear_forms, smul_mulVec, ← mulVec_mulVec, sub_mulVec, scalar_two_mulvec_equals_smul, one_mulVec, mulVec_sub, mulVec_smul, group_G_membership.1 h]
  refine ⟨?_, ?_, ?_⟩ <;> module
theorem e_operators_on_grade_zero (h : x ∈ G D R 0) : poly_p D R *ᵥ x = x ∧ poly_q D R *ᵥ x = 0 ∧ lie_adjoint_and_bilinear_forms D R *ᵥ x = 0 := by simpa using e_operators_eigenvalues_on_grade_k h
theorem e_operators_on_grade_one (h : x ∈ G D R 1) : poly_p D R *ᵥ x = 0 ∧ poly_q D R *ᵥ x = x ∧ lie_adjoint_and_bilinear_forms D R *ᵥ x = 0 := by
  have := e_operators_eigenvalues_on_grade_k h; norm_num at this; exact this
theorem e_operators_on_grade_two (h : x ∈ G D R 2) : poly_p D R *ᵥ x = 0 ∧ poly_q D R *ᵥ x = 0 ∧ lie_adjoint_and_bilinear_forms D R *ᵥ x = x := by
  have := e_operators_eigenvalues_on_grade_k h; norm_num at this; exact this
theorem ad_preserves_grading (h : x ∈ G D R j) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R (j + k) := by
  rw [group_G_membership] at *
  rw [W, twisted_discriminant, ← W, h, h', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, Nat.cast_add, add_smul]
theorem hi_expand (h : x ∈ G D R (k + 3)) : x = 0 := by
  have := congrArg (· *ᵥ x) (degree_2 (D := D) (R := R))
  simp only [← mulVec_mulVec, sub_mulVec, scalar_two_mulvec_equals_smul, one_mulVec, mulVec_sub, mulVec_smul, group_G_membership.1 h, zero_mulVec] at this
  have e : (((k + 3) * (k + 2) * (k + 1) : ℕ) : R) • x = 0 := by rw [← this]; push_cast; module
  exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (by positivity))
theorem ad_grade_one_times_grade_two_is_zero (h : x ∈ G D R 1) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := ad_preserves_grading h h'; hi_expand (k := 0) this
theorem ad_grade_two_times_grade_one_is_zero (h : x ∈ G D R 2) (h' : y ∈ G D R 1) : ad D.L R x *ᵥ y = 0 := have := ad_preserves_grading h h'; hi_expand (k := 0) this
theorem ad_grade_two_times_grade_two_is_zero (h : x ∈ G D R 2) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := ad_preserves_grading h h'; hi_expand (k := 1) this
theorem w_is_grade_zero : bounded_of_le R D.w ∈ G D R 0 := by rw [group_G_membership, W, ad_self_zero]; simp
theorem ad_on_w_gives_negative_scalar (h : x ∈ G D R k) : ad D.L R x *ᵥ bounded_of_le R D.w = -((k : R) • x) := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← W, group_G_membership.1 h]
theorem is_lift_unique (h0 : x ∈ G D R 0) (h1 : y ∈ G D R 1) (h2 : z ∈ G D R 2) :
    poly_p D R *ᵥ (x + y + z) = x ∧ poly_q D R *ᵥ (x + y + z) = y ∧ lie_adjoint_and_bilinear_forms D R *ᵥ (x + y + z) = z := by
  simp [mulVec_add, e_operators_on_grade_zero h0, e_operators_on_grade_one h1, e_operators_on_grade_two h2]
theorem commutator_span (x y : vec_2 n R) : poly_p D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (poly_p D R *ᵥ x) *ᵥ poly_p D R *ᵥ y ∧
    poly_q D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (poly_p D R *ᵥ x) *ᵥ poly_q D R *ᵥ y + ad D.L R (poly_q D R *ᵥ x) *ᵥ poly_p D R *ᵥ y ∧
    lie_adjoint_and_bilinear_forms D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (poly_p D R *ᵥ x) *ᵥ lie_adjoint_and_bilinear_forms D R *ᵥ y + ad D.L R (poly_q D R *ᵥ x) *ᵥ poly_q D R *ᵥ y +
      ad D.L R (lie_adjoint_and_bilinear_forms D R *ᵥ x) *ᵥ poly_p D R *ᵥ y := by
  have := is_lift_unique (ad_preserves_grading (zero_ring_subsingleton (D := D) x) (zero_ring_subsingleton y)) (add_mem (ad_preserves_grading (zero_ring_subsingleton x) (identity_map_ofReal y)) (ad_preserves_grading (identity_map_ofReal x) (zero_ring_subsingleton y)))
    (add_mem (add_mem (ad_preserves_grading (zero_ring_subsingleton x) (double_poly_map y)) (ad_preserves_grading (identity_map_ofReal x) (identity_map_ofReal y))) (ad_preserves_grading (double_poly_map x) (zero_ring_subsingleton y)))
  refine (?_ : _ = ad D.L R x *ᵥ y) ▸ this
  conv_rhs => rw [← c_vertex_element (D := D) x, ← c_vertex_element (D := D) y]
  simp only [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add (ad _ _ _), ad_grade_one_times_grade_two_is_zero (identity_map_ofReal x) (double_poly_map y), ad_grade_two_times_grade_one_is_zero (double_poly_map x) (identity_map_ofReal y), ad_grade_two_times_grade_two_is_zero (double_poly_map x) (double_poly_map y)]
  abel
theorem eigenvector_separation [Fintype b] [DecidableEq b] {M N : Matrix a b R} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem is_idempotent : poly_p D R * poly_p D R = poly_p D R := eigenvector_separation fun v => by rw [← mulVec_mulVec, (e_operators_on_grade_zero (zero_ring_subsingleton v)).1]
theorem anticommutes_with_ad (x : vec_2 n R) : poly_p D R * ad D.L R x = ad D.L R (poly_p D R *ᵥ x) * poly_p D R :=
  eigenvector_separation fun v => by rw [← mulVec_mulVec, (commutator_span x v).1, mulVec_mulVec]
theorem ad_right_idempotent (x : vec_2 n R) : poly_p D R * ad D.L R x * poly_p D R = poly_p D R * ad D.L R x := by rw [anticommutes_with_ad, mul_assoc, is_idempotent]
theorem mul_W_is_zero : transpose_relation D.L R * W D R = 0 := by
  have e : (W D R)ᵀ * transpose_relation D.L R = -(transpose_relation D.L R * W D R) := ad_transpose_anti_commute _
  have d := degree_2 (D := D) (R := R)
  have d' := congrArg transpose d
  simp only [transpose_mul, transpose_sub, transpose_one, transpose_ofNat, transpose_zero] at d'
  generalize (W D R)ᵀ = V at *
  generalize W D R = U, transpose_relation D.L R = K at *
  have h : K * U * (U + 1) * (U + 2) = 0 := by
    linear_combination (norm := noncomm_ring) (V - 2) * (V - 1) * e - (V - 2) * e * U + e * (U + 1) * U - d' * K
  refine smul_right_injective _ (by norm_num : (12 : R) ≠ 0) ?_
  have q : ∀ M : sq_matrix n R, (12 : R) • M = 12 * M := fun M => by
    rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [q]
  linear_combination (norm := noncomm_ring) (h - K * d) * (3 - U) + 6 * (K * d)
theorem ad_mul_vec_orthogonal (x y : vec_2 n R) : (ad D.L R x *ᵥ y) ⬝ᵥ transpose_relation D.L R *ᵥ bounded_of_le R D.w = 0 := by
  rw [ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, ← W, mulVec_neg, mulVec_mulVec, mul_W_is_zero]; simp
theorem unfolding_x (x : vec_2 n R) : iterated_power_tower_bounded_height_finiteness D R x = (bounded_of_le R D.w ⬝ᵥ transpose_relation D.L R *ᵥ bounded_of_le R D.w)⁻¹ * (x ⬝ᵥ transpose_relation D.L R *ᵥ bounded_of_le R D.w) := by
  rw [← dL_coe_commute, map_rational_matrix_mulVec]; simp [iterated_power_tower_bounded_height_finiteness, bounded_of_le, dotProduct, Finset.mul_sum, mul_left_comm]
theorem ad_mul_vec_is_zero (x y : vec_2 n R) : iterated_power_tower_bounded_height_finiteness D R (ad D.L R x *ᵥ y) = 0 := by rw [unfolding_x, ad_mul_vec_orthogonal, mul_zero]
theorem vanishes_on_G_succ (h : x ∈ G D R (k + 1)) : iterated_power_tower_bounded_height_finiteness D R x = 0 := by
  have := ad_mul_vec_is_zero (D := D) (bounded_of_le R D.w) x
  rw [← W, group_G_membership.1 h, iterated_power_tower_bounded_height_finiteness, smul_dotProduct, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
def def_root_group_frobenius (D : theta_structure_torus_fourier_theta_series n) : Prop := D.w = 0 ∨ iterated_power_tower_bounded_height_finiteness D ℚ D.w = 1
theorem perturbation_weight {J : vec_2 n ℝ} (h : is_admissible_sub D J) : def_root_group_frobenius D := by
  by_contra! c
  rw [def_root_group_frobenius, not_or] at c
  have e : bounded_of_le ℝ D.w ⬝ᵥ transpose_relation D.L ℝ *ᵥ bounded_of_le ℝ D.w = 0 := by
    by_contra e
    exact c.2 ((Rat.castHom ℝ).injective (((projection_commutes_with_map_special_eigenspace_transform _ _).trans (unfolding_x _)).trans ((inv_mul_cancel₀ e).trans (map_one _).symm)))
  have := (h.2.1 _ w_is_grade_zero).2 (fun z => c.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun z i))) e
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_on_w_gives_negative_scalar h.1] at this
  simp [e] at this
theorem zero_w_in_G_zero (h : D.w = 0) (x : vec_2 n R) : x ∈ G D R 0 := by
  rw [group_G_membership, W, h, show bounded_of_le R (0 : vec_2 n ℚ) = 0 from funext fun _ => Rat.cast_zero, ad_zero_simultaneous_diagonalization_lie]; simp
theorem ad_injective_via_dot_product (h : def_root_group_frobenius D) (x : vec_2 n R) : (x - iterated_power_tower_bounded_height_finiteness D R x • bounded_of_le R D.w) ⬝ᵥ transpose_relation D.L R *ᵥ bounded_of_le R D.w = 0 := by
  obtain h | h := h
  · rw [h, show bounded_of_le R (0 : vec_2 n ℚ) = 0 from funext fun _ => Rat.cast_zero]; simp
  · have e := ((projection_commutes_with_map_special_eigenspace_transform (Rat.castHom R) _).trans (unfolding_x _)).symm.trans ((congrArg _ h).trans (map_one _))
    rw [sub_dotProduct, smul_dotProduct, unfolding_x, smul_eq_mul]
    change _ * (bounded_of_le R D.w ⬝ᵥ _) = 1 at e
    linear_combination -(x ⬝ᵥ transpose_relation D.L R *ᵥ bounded_of_le R D.w) * e
theorem ad_x_mul_eigenvalue (h : def_root_group_frobenius D) (x : vec_2 n R) : ad D.L R x * lie_adjoint_and_bilinear_forms D R = (2 * iterated_power_tower_bounded_height_finiteness D R x) • lie_adjoint_and_bilinear_forms D R := matrix_eq_of_map_linear_eq fun φ => by
  rw [← base_change_from_Q_special_eigenspace_transform_4, right_mul_map_phi_commutes, map_smul_rational_matrix_special_eigenspace_transform, ad_map_linear_eq, two_mul, map_add, iterated_power_tower_bounded_height_finiteness, map_dot_product_rational_vector, ← two_mul]
  generalize φ ∘ x = u
  refine eigenvector_separation fun v => ?_
  have := D.exists_commute _ (sub_mem (zero_ring_subsingleton (D := D) u) ((G D ℚ 0).smul_mem _ w_is_grade_zero)) (ad_injective_via_dot_product h (poly_p D ℚ *ᵥ u)) _ (double_poly_map v)
  rw [ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, smul_mulVec, ← W, group_G_membership.1 (double_poly_map v), sub_eq_zero] at this
  change _ = ((2 * iterated_power_tower_bounded_height_finiteness D ℚ u) • _) *ᵥ v
  conv_lhs => rw [← c_vertex_element (D := D) u]
  conv_rhs => rw [← c_vertex_element (D := D) u]
  rw [← mulVec_mulVec, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, add_mulVec, add_mulVec, this, ad_grade_one_times_grade_two_is_zero (identity_map_ofReal u) (double_poly_map v), ad_grade_two_times_grade_two_is_zero (double_poly_map u) (double_poly_map v),
    iterated_power_tower_bounded_height_finiteness, iterated_power_tower_bounded_height_finiteness, add_dotProduct, add_dotProduct, ← iterated_power_tower_bounded_height_finiteness, ← iterated_power_tower_bounded_height_finiteness, ← iterated_power_tower_bounded_height_finiteness, vanishes_on_G_succ (identity_map_ofReal u), vanishes_on_G_succ (double_poly_map u), smul_mulVec]
  module
theorem ad_x_mul_vec_G2_eigenvalue (h : def_root_group_frobenius D) (x : vec_2 n R) (m : y ∈ G D R 2) : ad D.L R x *ᵥ y = (2 * iterated_power_tower_bounded_height_finiteness D R x) • y := by
  rw [← (e_operators_on_grade_two m).2.2, mulVec_mulVec, ad_x_mul_eigenvalue h, smul_mulVec]
end automorphic_transfer_framework.S
