import Proofs.matrix_rank_injectivity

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
variable {n W : ℕ} {D H : data_bundle_almost_complex_lattice_automorphic} {l : sq_matrix D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : vec_2 D.n ℝ} {q : ℚ}
  {y : vec_2 H.n ℝ} {γ : gl_int D.n} {γ' : gl_int H.n}
abbrev matrix_int_cast {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin a) (Fin b) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem rank_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) : matrix_int_cast (A * B) = matrix_int_cast A * matrix_int_cast B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem rank_injective_integer_matrix_properties {a b : ℕ} : Function.Injective (matrix_int_cast : Matrix (Fin a) (Fin b) ℤ → _) := map_injective Int.cast_injective
theorem rat_matrix_integer_lift {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : denominators_bounded_by 1 A) : ∃ B, matrix_int_cast B = A := let ⟨q, _, l, k⟩ := h
  ⟨of fun i j => (A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 ((by omega : q = 1) ▸ k i j))⟩
theorem zmod_matrix_equiv_iff {n M : ℕ} {A : sq_matrix n ℤ} : congruent_mod_n M A 1 ↔ ∃ B, matrix_int_cast A = 1 + (M : ℚ) • matrix_int_cast B := ⟨fun h => by
    choose B e using h
    exact ⟨of B, Matrix.ext fun i j => by simp [sub_eq_iff_eq_add'.1 (e i j), one_apply]⟩,
  fun ⟨B, e⟩ i j => ⟨B i j, Int.cast_injective (α := ℚ) (by simpa [one_apply, sub_eq_iff_eq_add'] using congrFun₂ e i j)⟩⟩
theorem exists_group_element_from_scalar {g g' s : sq_matrix D.n ℚ} {M : ℕ} (i : D.Hom D g) (e : g * g' = 1) (d' : denominators_bounded_by 1 g') (d : denominators_bounded_by 1 s) (k : g = 1 + (M : ℚ) • s) :
    ∃ γ ∈ D.tag_of M, map_int_to_rat γ = g := by
  obtain ⟨⟨B, rfl⟩, S, rfl⟩ := rat_matrix_integer_lift d', rat_matrix_integer_lift d
  obtain ⟨A, rfl⟩ : ∃ A, matrix_int_cast A = g := ⟨1 + of fun i j => M * S i j, k ▸ Matrix.ext fun i j => by simp [one_apply]⟩
  have j : D.matroid_isomorphism D (matrix_int_cast A) := ⟨lift_mul_invariance.2 (.of_mul_eq_one _ e), rfl, i⟩
  replace e : A * B = 1 := rank_injective_integer_matrix_properties ((rank_mul _ _).trans (e.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have z : ∀ x, matrix_int_cast (ad D.L ℤ x) = ad D.L ℚ (cast_vec_int_to_rat x) := fun x => Matrix.ext fun i j => by simp [ad, cast_vec_int_to_rat, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, ((field_property_instance D M).1 _).2 ⟨⟨fun x => rank_injective_integer_matrix_properties ?_, ?_⟩, zmod_matrix_equiv_iff.2 ⟨S, k⟩⟩, rfl⟩
  · rw [rank_mul, rank_mul, z, z, i.1]; exact congrArg (ad D.L ℚ · * _) (funext fun i => by simp [cast_vec_int_to_rat, mulVec, dotProduct])
  exact (congrArg (·.mulVec '' D.X) (Top.special_element_embedding.algebra_map_int_to_real A)).symm.trans ((Set.image_subset_iff.2 i.2).antisymm (equiv_implies_bijective_and_image_containment j).2)
theorem group_element_gives_hom {M : ℕ} (m : γ ∈ D.tag_of M) : D.matroid_isomorphism D (map_int_to_rat γ) ∧ ∃ B, map_int_to_rat γ = 1 + (M : ℚ) • matrix_int_cast B :=
  let a := ((field_property_instance D M).1 γ).1 m; ⟨(field_property_instance D M).2 γ a.1, zmod_matrix_equiv_iff.1 a.2⟩
theorem inverse_property (γ : gl_int n) : map_int_to_rat γ * map_int_to_rat γ⁻¹ = 1 ∧ map_int_to_rat γ⁻¹ * map_int_to_rat γ = 1 := gl_int_to_matrix_R_inv γ
theorem intertwiner_inverse_swap {A : Matrix (Fin D.n) (Fin H.n) ℚ} (e : map_int_to_rat γ * A = A * map_int_to_rat γ') : map_int_to_rat γ⁻¹ * A = A * map_int_to_rat γ'⁻¹ := by
  rw [← Matrix.mul_one (_ * A), ← (inverse_property γ').1, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, ← e, ← Matrix.mul_assoc, (inverse_property γ).2,
    Matrix.one_mul]
theorem intertwiner_multiplicative {A : Matrix (Fin D.n) (Fin H.n) ℚ} {δ δ'} (e : map_int_to_rat γ * A = A * map_int_to_rat γ') (f : map_int_to_rat δ * A = A * map_int_to_rat δ') :
    map_int_to_rat (γ * δ) * A = A * map_int_to_rat (γ' * δ') := by
  rw [show map_int_to_rat (γ * δ) = map_int_to_rat γ * map_int_to_rat δ from gl_int_to_matrix_R_mul _ _, show map_int_to_rat (γ' * δ') = map_int_to_rat γ' * map_int_to_rat δ' from gl_int_to_matrix_R_mul _ _, Matrix.mul_assoc, f,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem matrix_vector_intertwining {a b : ℕ} {A : sq_matrix a ℚ} {B : sq_matrix b ℚ} {C : Matrix (Fin a) (Fin b) ℚ} (e : A * C = C * B) (u) :
    map_to_real_x A *ᵥ map_to_real_x C *ᵥ u = map_to_real_x C *ᵥ map_to_real_x B *ᵥ u := by rw [mulVec_mulVec, mulVec_mulVec, ← rat_det_mul, ← rat_det_mul, e]
theorem action_via_norm (γ : gl_int n) (u) : multiplicative_action_instance γ u = map_to_real_x (map_int_to_rat γ) *ᵥ u := congrArg (· *ᵥ u) (mapping_identity γ).symm
variable (D l) in
def polynomial_closure : Submodule ℝ (vec_2 D.n ℝ) where
  carrier := {z | map_to_real_x l *ᵥ z = z ∧ ∀ a, map_to_real_x l *ᵥ a = a → ⁅a, z⁆ = 0}
  add_mem' u v := ⟨by rw [mulVec_add, u.1, v.1], fun a e => by rw [lie_add, u.2 a e, v.2 a e, add_zero]⟩
  zero_mem' := ⟨mulVec_zero _, fun a _ => lie_zero a⟩
  smul_mem' _ _ u := ⟨by rw [mulVec_smul, u.1], fun a e => by rw [lie_smul, u.2 a e, smul_zero]⟩
theorem level3_element_fixes_z (m : γ ∈ D.tag_of 3) (e : map_int_to_rat γ * l = l * map_int_to_rat γ) {x} (h : x ∈ symplectic_structure D (over_morphism_component_properties l)) {z} (a : z ∈ int_lattice_subgroup D.n) (b : z ∈ polynomial_closure D l) :
    map_to_real_x (map_int_to_rat γ) *ᵥ z = z := by
  obtain ⟨i, B, k⟩ := group_element_gives_hom m
  have r := (rational_point_implies_lattice_condition i).1
  have C := matrix_entry_bound_conjTranspose h.1
  have g : ∀ z ∈ polynomial_closure D l, map_to_real_x (map_int_to_rat γ) *ᵥ z ∈ polynomial_closure D l := fun z b => ⟨by rw [← matrix_vector_intertwining e, b.1], fun a f => by
    rw [← one_mulVec a, ← coe_matrix_one, ← (inverse_property γ).1, rat_det_mul, ← mulVec_mulVec]
    exact (group_action_preserves_bracket r _ _).symm.trans (by rw [b.2 _ (by rw [← matrix_vector_intertwining (intertwiner_inverse_swap e), f]), mulVec_zero])⟩
  have q : ∀ u, ∀ z ∈ polynomial_closure D l, 𝐐[D, x] (map_to_real_x (map_int_to_rat γ) *ᵥ u) (map_to_real_x (map_int_to_rat γ) *ᵥ z) = 𝐐[D, x] u z := fun u z b => by
    rw [quadratic_form_on_kernel_of_adjoint ((g z b).2 x h.2), quadratic_form_on_kernel_of_adjoint (b.2 x h.2)]; exact congrArg _ (group_action_preserves_bilinear_form r u z)
  induction o : ⌊𝐐[D, x] z z⌋₊ using Nat.strong_induction_on generalizing z with | _ o ih =>
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ : ∃ w ∈ int_lattice_subgroup D.n, map_to_real_x (map_int_to_rat γ) *ᵥ z - z = (3 : ℝ) • w := ⟨_, int_matrix_maps_lattice_into_lattice B a, by
    rw [k, map_add_is_add, coe_matrix_one, map_smul_is_smul, Top.special_element_embedding.algebra_map_int_to_real, add_mulVec, one_mulVec, add_sub_cancel_left, smul_mulVec]; simp⟩
  have W_cubed_zero : w ∈ polynomial_closure D l := (smul_mem_iff _ three_ne_zero).1 (w_of_WEx_identity ▸ sub_mem (g z b) b)
  by_contra d
  have p := C.p_inv_positive (x := z) fun o => d (by rw [o, mulVec_zero])
  have s := C.f_subadditivity_property (map_to_real_x (map_int_to_rat γ) *ᵥ z) z
  obtain ⟨j, t⟩ := bilinear_form_on_lattice_is_integer a a
  rw [w_of_WEx_identity, quadratic_form_scalar_homogeneity_filtration_weight_decomposition, q z z b] at s
  have := q z w W_cubed_zero
  rw [ih _ (o ▸ (Nat.floor_lt (C.twisted_form_nonneg w)).2 (by
    rw [natCast_floor_eq_intCast_floor p.le, quadratic_form_on_kernel_of_adjoint (b.2 x h.2), t, ← Int.cast_neg, Int.floor_intCast, Int.cast_neg, ← t,
      ← quadratic_form_on_kernel_of_adjoint (b.2 x h.2)]; linarith)) w_of_EE_identity W_cubed_zero rfl, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, w_of_WEx_identity] at this
  exact d (sub_eq_zero.1 (by rw [w_of_WEx_identity, C.q_vanishes_beyond_n (x := w) (by simpa using this), smul_zero]))
def definable_by_bounded_degree_polynomials (D : data_bundle_almost_complex_lattice_automorphic) (l : sq_matrix D.n ℚ) (W : ℕ) : Set (vec_2 D.n ℝ) := {z | z ∈ int_lattice_subgroup D.n ∧ z ∈ polynomial_closure D l ∧ -iterate_f_bound D z z ≤ W}
theorem span_monotone_in_bound {W' : ℕ} (w : W ≤ W') : span ℝ (definable_by_bounded_degree_polynomials D l W) ≤ span ℝ (definable_by_bounded_degree_polynomials D l W') :=
  span_mono fun _ a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 w)⟩
variable (n W D H l φ ψ c q) in
structure alternating_bilinear_trace_nondegenerate : Prop where
  L : equiv_data_structure_approximation_exponent_transfer D H l φ ψ c q
  o : base_change_data n W D
  o' : base_change_data n W H
  d1 : denominators_bounded_by 1 φ
  sat : ∀ B : sq_matrix H.n ℚ, denominators_bounded_by 1 (φ * B) → denominators_bounded_by 1 B
  dp : denominators_bounded_by W ψ
  dl : denominators_bounded_by W l
  w_of_EE_identity : q ≤ W
  w_of_WEx_identity : 1 ≤ W * q
  z : c ∈ span ℝ (definable_by_bounded_degree_polynomials D l W)
namespace alternating_bilinear_trace_nondegenerate
variable (I : alternating_bilinear_trace_nondegenerate n W D H l φ ψ c q)
include I
theorem mono {W' : ℕ} (w : W ≤ W') : alternating_bilinear_trace_nondegenerate n W' D H l φ ψ c q := ⟨I.L, I.o.mono w, I.o'.mono w, I.d1, I.sat, denominator_bound_monotone I.dp w, denominator_bound_monotone I.dl w,
  I.w_of_EE_identity.trans (Nat.cast_le.2 w), I.w_of_WEx_identity.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w) I.L.q0.le), span_monotone_in_bound w I.z⟩
theorem level3_fixes_c (m : γ ∈ D.tag_of 3) (e : map_int_to_rat γ * l = l * map_int_to_rat γ) : map_to_real_x (map_int_to_rat γ) *ᵥ c = c :=
  (span_le (p := LinearMap.eqLocus (map_to_real_x (map_int_to_rat γ)).mulVecLin .id)).2 (fun _ a => level3_element_fixes_z m e (I.L.lift_zero_mem y0_in_X_adjoint_action_invariant_subspace) a.1 a.2.1) I.z
theorem lift_zmod_equidistribution_approximation (m : γ ∈ D.tag_of 3) (e : map_int_to_rat γ * l = l * map_int_to_rat γ) : ∃ γ' ∈ H.tag_of 3, map_int_to_rat γ * φ = φ * map_int_to_rat γ' := by
  have Y := I.L
  have j := rank_in_subset.1 Y.S.hom.2.1
  have fx : ∀ γ ∈ D.tag_of 3, map_int_to_rat γ * l = l * map_int_to_rat γ → ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), map_to_real_x (map_int_to_rat γ) *ᵥ x ∈ symplectic_structure D (over_morphism_component_properties l) := fun γ m e x a =>
    ⟨(group_element_gives_hom m).1.2.2.2 x a.1, (matrix_vector_intertwining e x).symm.trans (congrArg _ a.2)⟩
  have k : ∀ γ ∈ D.tag_of 3, map_int_to_rat γ * l = l * map_int_to_rat γ → map_int_to_rat γ * φ = φ * (ψ * map_int_to_rat γ * φ) := fun γ m e => map_int_poly_to_rat fun u => by
    obtain ⟨b, f⟩ := Y.all (A := map_int_to_rat γ) (fun x a x' a' => Y.prod_pow_units (fx γ m e x a) (fx γ m e x' a')) u
    simp only [← mulVec_mulVec, ← f, mulVecLin_apply]
    rw [mulVec_mulVec b ψ, Y.factorial_le_f, one_mulVec]
  have matrix_right_inverse := k γ m e
  have matrix_left_inverse := k _ (inv_mem m) (intertwiner_inverse_swap e)
  obtain ⟨i, B, b⟩ := group_element_gives_hom m
  have s : ψ * map_int_to_rat γ * φ = 1 + ((3 : ℕ) : ℚ) • (ψ * matrix_int_cast B * φ) := by
    rw [b, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Y.factorial_le_f, Matrix.mul_smul, Matrix.smul_mul]
  refine (exists_group_element_from_scalar (g := ψ * map_int_to_rat γ * φ) ⟨fun x => lift_factorization_existence j ?_, fun y a => ?_⟩ (lift_factorization_existence j (by
    rw [← Matrix.mul_assoc, ← matrix_right_inverse, Matrix.mul_assoc, ← matrix_left_inverse, ← Matrix.mul_assoc, (inverse_property γ).1, Matrix.one_mul, Matrix.mul_one]))
    (I.sat _ (matrix_left_inverse ▸ den_cocycle_identity (scaled_aeval_is_integer _) I.d1)) (I.sat _ ?_) s).imp fun _ => And.imp_right fun a => matrix_right_inverse.trans (congrArg _ a.symm)
  · rw [← Matrix.mul_assoc, ← matrix_right_inverse, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, i.2.2.1, Matrix.mul_assoc, matrix_right_inverse,
      ← Matrix.mul_assoc φ (ad _ _ _), (Y.S.hom.2.2 _).1, mulVec_mulVec, mulVec_mulVec, ← matrix_right_inverse, Matrix.mul_assoc _ φ, ← matrix_right_inverse]
  · obtain ⟨y', p, f⟩ := Y.surjectivity_alpha (fx γ m e _ (Y.lift_zero_mem a)).1 (fx γ m e _ (Y.lift_zero_mem a)).2
    rw [mulVec_add, I.level3_fixes_c m e, add_left_inj, matrix_vector_intertwining matrix_right_inverse] at f
    exact ((Y.height_one_real _).symm.trans ((congrArg _ f).trans (Y.height_one_real _)) ▸ p :)
  rw [s, b, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_right_inj, Matrix.smul_mul, Matrix.mul_smul] at matrix_right_inverse
  exact smul_right_injective _ (by norm_num) matrix_right_inverse ▸ den_cocycle_identity (scaled_aeval_is_integer B) I.d1
theorem commutativity_preservation_under_translation (m : y ∈ H.X) {k : ℕ} {S} (s : S ⊆ bounded_by_s_class H y (W ^ k)) (h : y ∈ span ℝ S) : ∃ S' ⊆ bounded_by_s_class D (map_to_real_x φ *ᵥ y + c) (W ^ (k + 1) : ℕ),
    map_to_real_x φ *ᵥ y + c ∈ span ℝ S' ∧ ((∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → ∀ a ∈ S', ∀ b ∈ S', ⁅a, b⁆ = 0) := by
  rw [Nat.cast_pow]
  refine ⟨(map_to_real_x φ).mulVecLin '' S ∪ definable_by_bounded_degree_polynomials D l W, Set.union_subset (Set.image_subset_iff.2 fun u a => pow_succ' (W : ℝ) k ▸ I.L.up I.d1 I.w_of_EE_identity (s a) m)
    fun z a => ⟨a.1, (quadratic_form_on_kernel_of_adjoint (a.2.1.2 _ (I.L.lift_zero_mem m).2)).trans_le (a.2.2.trans ((r_le_f_r I.o.iterate_R_ge_two k).trans_eq (pow_one _)))⟩,
    add_mem (span_mono Set.subset_union_left (apply_mem_span_image_of_mem_span _ h)) (span_mono Set.subset_union_right I.z), fun k => ?_⟩
  rintro _ (⟨a, p, rfl⟩ | p) _ (⟨b, r, rfl⟩ | r)
  exacts [(I.L.phi_preserves_bracket a b).symm.trans (by rw [k a p b r, mulVec_zero]), r.2.1.2 _ (I.L.l_fixes_phi_v_u a), sc_from_ack (p.2.1.2 _ (I.L.l_fixes_phi_v_u b)), r.2.1.2 _ p.2.1.1]
end alternating_bilinear_trace_nondegenerate
theorem main_existence_with_rank (w : spectral_and_orbit_bound) (z : bounded_rational_solution_existence_bounded_complex_field_properties) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q, alternating_bilinear_trace_nondegenerate n W D H l φ ψ c q → ∀ y ∈ H.X,
    (multiplicative_submultiplicative H W y → multiplicative_submultiplicative D (W ^ k) (map_to_real_x φ *ᵥ y + c)) ∧ (multiplicative_submultiplicative D W (map_to_real_x φ *ᵥ y + c) → multiplicative_submultiplicative H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := commuting_basis_from_involution w z n
  obtain ⟨c2, b⟩ := commuting_subset_span_bound w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, cancellation_mod_three⟩ := a H W y (map_int_to_rat 1) I.o' s (group_element_gives_hom (M := 3) (one_mem _)).1 (denominator_bound_monotone (scaled_aeval_is_integer _) (one_le_two.trans I.o.2.2.2))
      ((action_via_norm 1 y).symm.trans ((congrArg (· *ᵥ y) gl_int_to_matrix_R_one).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, sum_bounded_by_next_growth⟩ := I.commutativity_preservation_under_translation (k := c1 + 2) m (s1.trans (sublevel_set_monotone_in_bound (computable_pred_nat_le_computable_function_closure_5 I.o.iterate_R_ge_two (by omega)))) cancellation_mod_three
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.lift_zero_mem m).1 t1 (sum_bounded_by_next_growth fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, cancellation_mod_three⟩ := a D W _ l I.o s I.L.i I.dl (I.L.lift_zero_mem m).2
  obtain ⟨k, kappa_injective, e⟩ := I.L.bounded_of_succ I.dp I.w_of_WEx_identity m
  refine b H _ y ((k • (map_to_real_x ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ kappa_injective).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • map_to_real_x ψ *ᵥ u, k • map_to_real_x ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.G_property_6 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.height_one_real, I.L.G_property_7, add_zero] using
    apply_mem_span_image_of_mem_span (k • (map_to_real_x ψ).mulVecLin) cancellation_mod_three
end
variable {D H : data_bundle_almost_complex_lattice_automorphic} {n W : ℕ} {T r : ℝ}
theorem quadratic_form_bound_approximation_exponent_transfer (l : D.n ≤ n) (t : 2 ≤ T) {p a b} (m : a ∈ D.X) (m' : b ∈ D.X) (u : compatible_subring_structure D r p a) (v : compatible_subring_structure D r p b) (z : r ^ 2 ≤ 1) :
    𝐐[D, b] (a - b) (a - b) ≤ T ^ (n * 3 + 7) * r ^ 2 := by
  have k := nat_le_pow_T l t
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have f : ∀ a ∈ D.X, compatible_subring_structure D r p a → ∀ v, 𝐐[D, p] v v ≤ 5 * T ^ n * 𝐐[D, a] v v := fun a m u v => (swap_sum_components (matrix_entry_bound_conjTranspose m) p v).trans
    (mul_le_mul_of_nonneg_right (by
      have := (matrix_entry_bound_conjTranspose m).integral_add_strict (p - a) a
      rw [sub_add_cancel, twisted_bilinear_form_eval a (p - a)] at this
      linarith [u.2, quadratic_form_bound_on_lattice (X_mem_domain_of_L m)]) ((matrix_entry_bound_conjTranspose m).twisted_form_nonneg v))
  have g1 := (f b m' v b).trans (mul_le_mul_of_nonneg_left ((quadratic_form_bound_on_lattice (X_mem_domain_of_L m')).trans (nat_le_pow_main_reduction_assembly l t)) (by positivity))
  have g2 := (f a m u (p - a)).trans (mul_le_mul_of_nonneg_left ((twisted_bilinear_form_eval _ _ _).trans_le u.2) (by positivity))
  have eta2_over_eta3_cubed := (swap_sum_components (matrix_entry_bound_conjTranspose u.1) b (p - a)).trans (mul_le_mul (by nlinarith : _ ≤ 11 * (T ^ n * T ^ n)) g2 ((matrix_entry_bound_conjTranspose u.1).twisted_form_nonneg _) (by positivity))
  have analytic_zeta_polynomial_dependence_result := (matrix_entry_bound_conjTranspose m').f_subadditivity_property (p - b) (p - a)
  have integer_null_vector_existence_result := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) (by linarith : 1 ≤ T ^ n)) (sq_nonneg r)
  have existence_bound_lie_auxiliary := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two t 7) (by positivity : 0 ≤ (T ^ n) ^ 3 * r ^ 2)
  rw [sub_sub_sub_cancel_left, twisted_bilinear_form_eval b (p - b)] at analytic_zeta_polynomial_dependence_result
  rw [pow_add, pow_mul]
  linarith [v.2, sq_nonneg r]
theorem power_bound_from_linear (t : 2 ≤ W) {a b c i : ℕ} (p : a ≤ W ^ (i + 1)) (q : b ≤ W ^ (i + 1)) (u : c ≤ W ^ (i + 1)) (k : ℕ) :
    (a + b + c + 2) ^ k ≤ W ^ ((i + 3) * k) := by
  have : 2 ≤ W ^ (i + 1) := t.trans (Nat.le_self_pow i.succ_ne_zero W)
  have := Nat.mul_le_mul_left (W ^ (i + 1)) (Nat.mul_le_mul t t)
  exact pow_mul W _ k ▸ Nat.pow_le_pow_left (by rw [pow_succ, pow_succ, mul_assoc]; omega) k
theorem pow_le_pow_bound (t : 2 ≤ W) {a b : ℕ} (p : a ≤ W) (q : b ≤ W) (k : ℕ) : (a + b + 2) ^ k ≤ W ^ (3 * k) :=
  power_bound_from_linear (i := 0) (c := 0) t (p.trans_eq (pow_one W).symm) (q.trans_eq (pow_one W).symm) (Nat.zero_le _) k
theorem scaling_property_j (h : h_evaluation_property) (n : ℕ) : ∃ k, ∀ W D l y, base_change_data n W D → D.matroid_isomorphism D l → denominators_bounded_by W l → y ∈ symplectic_structure D (over_morphism_component_properties l) →
    ∃ x ∈ symplectic_structure D (over_morphism_component_properties l), section_data D (W ^ (k + 1)) x := let ⟨c, h⟩ := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, monotone_T_centralizer_extension_2 a.2.1
    ((pow_le_pow_bound o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem existence_of_element_with_property (h : h_evaluation_property) (n : ℕ) : ∃ k, ∀ W D, base_change_data n W D → ∃ x, section_data D (W ^ (k + 1)) x := (scaling_property_j h n).imp fun _ h W D o =>
  (h W D (map_int_to_rat 1) _ o (group_element_gives_hom (M := 3) (one_mem _)).1 (denominator_bound_monotone (scaled_aeval_is_integer _) (one_le_two.trans o.2.2.2))
    ⟨y0_in_X_adjoint_action_invariant_subspace, by rw [mapping_identity, gl_int_to_matrix_R_one, one_mulVec]⟩).imp fun _ a => a.2
theorem property_R_monotone_with_params (w : spectral_and_orbit_bound) (h : h_evaluation_property) (z : property_with_bound) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q Γ, alternating_bilinear_trace_nondegenerate n W D H l φ ψ c q → filtration_pair D Γ W →
    ∃ Γ', filtration_pair H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, map_int_to_rat γ * φ = φ * map_int_to_rat γ' ∧ map_int_to_rat γ * l = l * map_int_to_rat γ := by
  obtain ⟨c0, s⟩ := block_extract_lower_right w n
  obtain ⟨c1, h⟩ := existence_of_element_with_property h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨abs_le_one_cases, w⟩ := w n
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ : ∃ b, (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * abs_le_one_cases + (1 + (n * 3 + 7)) ≤ b := ⟨_, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, coefficient_true_branch⟩ := h W H I.o'
  have w_of_EE_identity := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono w_of_EE_identity
  replace v : filtration_pair D Γ _ := ⟨v.1, v.2.1, v.2.2.trans w_of_EE_identity⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v coefficient_true_branch
  have t := I.o.iterate_R_ge_two
  replace w_of_EE_identity := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (gl_int H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, map_int_to_rat γ * φ = φ * map_int_to_rat γ' ∧ map_int_to_rat γ * l = l * map_int_to_rat γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', intertwiner_multiplicative e e', intertwiner_multiplicative f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [map_int_to_rat], by simp [map_int_to_rat]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, intertwiner_inverse_swap e, intertwiner_inverse_swap f⟩ }
  have t1 : ∀ δ : H.tag_of 3, section_data H W (map_to_real_x (map_int_to_rat δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! scaled_by_alpha_centralizer_extension_2 (N := 1) (group_element_gives_hom (inv_mem δ.2)).1 (inv_eq_right_inv (inverse_property δ.1).2 ▸ scaled_aeval_is_integer _) coefficient_true_branch
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 eta2_over_eta3_cubed _ analytic_zeta_polynomial_dependence_result using fun δ : H.tag_of 3 => s2 l _ I.L.i (denominator_bound_monotone I.dl w_of_EE_identity) (I.L.lift_zero_mem (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, double_submodule_via_product, -⟩ := I.commutativity_preservation_under_translation (t1 δ).1 subset_rfl (poly_property_implies_full_span B trivial)
    exact perturbed_point I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).iterate_R_ge_two (I.L.lift_zero_mem (t1 δ).1).1 (span_mono u1 double_submodule_via_product) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (computable_pred_nat_le_computable_function_closure_5 t bound_iterated)))
  have j : Function.Injective fun a : H.tag_of 3 ⧸ Γ'.subgroupOf (H.tag_of 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : map_int_to_rat ((γ δ')⁻¹ * γ δ) = map_int_to_rat (γ δ')⁻¹ * map_int_to_rat (γ δ) := gl_int_to_matrix_R_mul _ _
    have e1 : map_int_to_rat ((γ δ')⁻¹ * γ δ) * l = l * map_int_to_rat ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← eta2_over_eta3_cubed, e, ← mul_one (p δ').1, ← (inverse_property (γ δ')).1, ← mul_assoc (p δ').1, eta2_over_eta3_cubed, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (inverse_property _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.lift_zmod_equidistribution_approximation (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have e_base_sequence : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have matrix_left_inverse := quadratic_form_bound_approximation_exponent_transfer I.o.1 t ((membership_implies_lattice_condition (v.1 (g1 δ))).2 _ (I.L.lift_zero_mem (t1 δ).1).1) ((membership_implies_lattice_condition (v.1 (g1 δ'))).2 _ (I.L.lift_zero_mem (t1 δ').1).1)
      (e ▸ analytic_zeta_polynomial_dependence_result δ) (analytic_zeta_polynomial_dependence_result δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 e_base_sequence.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), gl_int_to_matrix_R_mul, ← mulVec_mulVec, ← mulVec_sub, quadratic_form_invariance_under_group (membership_implies_lattice_condition (v.1 (g1 δ'))).1, ← mapping_identity,
      show over_morphism_component_properties _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (matrix_vector_intertwining e2 _) (I.level3_fixes_c (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.imag_det_def, I.L.height_one_real, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at matrix_left_inverse
    rw [coercion_difference, quadratic_form_equals_bilinear, action_via_norm, mulVec_mulVec, ← rat_det_mul, show map_int_to_rat _ * map_int_to_rat δ'.1⁻¹ = map_int_to_rat γ' * map_int_to_rat δ.1⁻¹ from (gl_int_to_matrix_R_mul _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (gl_int_to_matrix_R_mul _ _)), rat_det_mul, ← mulVec_mulVec] at k
    have z0 := (matrix_entry_bound_conjTranspose (t1 δ').1).twisted_form_nonneg (map_to_real_x (map_int_to_rat γ') *ᵥ map_to_real_x (map_int_to_rat δ.1⁻¹) *ᵥ y - map_to_real_x (map_int_to_rat δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k matrix_left_inverse z0
    have unit_shift_lemma : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.w_of_WEx_identity : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left matrix_left_inverse (by positivity)))
    have := (product_le_pow_sum t (by exact_mod_cast pow_le_pow_bound I.o.2.2.2 le_rfl le_rfl abs_le_one_cases : (W + W + 2 : ℝ) ^ abs_le_one_cases ≤ _) unit_shift_lemma (by positivity)).trans
      (computable_pred_nat_le_computable_function_closure_5 (j := b + 1) t (k_leq_R_bound.trans b.le_succ))
    have pair_four_eq_neg_2 := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at pair_four_eq_neg_2
    exact (pair_four_eq_neg_2.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.lift_zmod_equidistribution_approximation (v.1 a) f
    Units.ext (rank_injective_integer_matrix_properties (lift_factorization_existence (rank_in_subset.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (power_bound_from_linear I.o.2.2.2 w_of_EE_identity w_of_EE_identity le_rfl c2)))⟩, fun _ => .rfl⟩

end almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data
