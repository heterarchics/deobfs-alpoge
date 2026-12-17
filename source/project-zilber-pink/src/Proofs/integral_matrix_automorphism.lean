import Proofs.adic_valuation_splitting
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix data_bundle_almost_complex_lattice_automorphic
open L (gl_int_to_matrix_R_mul gl_int_to_matrix_R_inv gl_int_to_matrix_R_one)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound map_int_to_rat)
variable {D : data_bundle_almost_complex_lattice_automorphic} {d d' M n : ℕ} {α β : sq_matrix D.n ℚ}
theorem mul_integral_extension_automorphism_2 (A B : sq_matrix n ℤ) : map_int_to_rat (A * B) = map_int_to_rat A * map_int_to_rat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem hom_composition_action (α β : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) : transpose_2 (D' := D) (α * β) y = transpose_2 (D := D) α (transpose_2 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem hom_identity_action (y : vec_2 D.n ℝ) : transpose_2 (D' := D) 1 y = y := (congrArg (· *ᵥ y) (map_one (Rat.castHom ℝ).mapMatrix)).trans (one_mulVec y)
theorem hom_one_x : D.Hom D 1 := ⟨by simp, fun y hy => (congrArg (· ∈ D.X) (hom_identity_action y)).mpr hy⟩
theorem hom_compose (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [mul_assoc, h'.1, ← mul_assoc, h.1, mul_assoc, mulVec_mulVec], fun y m => (congrArg (· ∈ D.X) (hom_composition_action α β y)).mpr (h.2 _ (h'.2 y m))⟩
theorem den_one_iff_int_mul {α : sq_matrix n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, map_int_to_rat A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem iff_integral_extension_automorphism : multiplier_structure D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, map_int_to_rat A = (d : ℚ) • α) ∧
    ∃ A, map_int_to_rat A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨den_one_iff_int_mul.2 h4 i j, den_one_iff_int_mul.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, den_one_iff_int_mul.1 fun i j => (h4 i j).1, den_one_iff_int_mul.1 fun i j => (h4 j i).2⟩
theorem right_inv_2 (h : multiplier_structure D D d α) : α * α⁻¹ = 1 := (iff_integral_extension_automorphism.1 h).2.1
theorem left_inv_2 (h : multiplier_structure D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (right_inv_2 h)
theorem inv_integral_extension_automorphism (h : multiplier_structure D D d α) : multiplier_structure D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := iff_integral_extension_automorphism.1 h
  exact ⟨h0, h3, _, h2, h1, left_inv_2 h, fun i j => ⟨den_one_iff_int_mul.2 h5 i j, den_one_iff_int_mul.2 h4 j i⟩⟩
theorem mul_integral_extension_automorphism_3 (h : multiplier_structure D D d α) (h' : multiplier_structure D D d' β) : multiplier_structure D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := iff_integral_extension_automorphism.1 h
  obtain ⟨g_at_base, g1, g2, eta2_over_eta3_cubed, ⟨A', analytic_zeta_polynomial_dependence_result⟩, B', integer_null_vector_existence_result⟩ := iff_integral_extension_automorphism.1 h'
  rw [iff_integral_extension_automorphism, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 g_at_base, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], hom_compose h2 g2, hom_compose eta2_over_eta3_cubed h3,
    ⟨A * A', by rw [mul_integral_extension_automorphism_2, h4, analytic_zeta_polynomial_dependence_result, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [mul_integral_extension_automorphism_2, h5, integer_null_vector_existence_result, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem norm_one_is_unit (h : 0 < d) : multiplier_structure D D d 1 := ⟨h, hom_one_x, 1, hom_one_x, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem mem_set_iff_norm_and_coprime {γ : gl_int D.n} : γ ∈ D.tag_of M ↔ preserves_structure D.L D.y₀ γ ∧ congruent_mod_n M γ.1 1 := (L.field_property_instance D M).1 γ
theorem character_mul_homomorphism (γ δ : gl_int n) : map_int_to_rat (γ * δ).1 = map_int_to_rat γ.1 * map_int_to_rat δ.1 := gl_int_to_matrix_R_mul γ δ
theorem is_unit_inverse (γ : gl_int n) : (map_int_to_rat γ.1)⁻¹ = map_int_to_rat γ⁻¹.1 := inv_eq_right_inv (gl_int_to_matrix_R_inv γ).1
theorem hom_group_action_equiv (γ : gl_int D.n) (y : vec_2 D.n ℝ) : transpose_2 (map_int_to_rat γ.1) y = multiplicative_action_instance γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem eq_int_cast_map (γ : gl_int n) : le_pow_base_bound (map_int_to_rat γ.1) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem mul_integral_extension_automorphism_4 (α β : sq_matrix n ℚ) : le_pow_base_bound (α * β) = le_pow_base_bound α * le_pow_base_bound β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem one_integral_extension_automorphism : le_pow_base_bound (1 : sq_matrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem unit_for {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : multiplier_structure D D 1 (map_int_to_rat γ.1) := by
  have k : ∀ γ ∈ D.tag_of M, D.Hom D (map_int_to_rat γ.1) := fun γ h => ((L.field_property_instance D M).2 γ (mem_set_iff_norm_and_coprime.1 h).1).2.2
  rw [iff_integral_extension_automorphism, is_unit_inverse, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (gl_int_to_matrix_R_inv γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem set_antitone_in_M {M' : ℕ} (h : M ∣ M') : D.tag_of M' ≤ D.tag_of M := fun _ u =>
  mem_set_iff_norm_and_coprime.2 ⟨(mem_set_iff_norm_and_coprime.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((mem_set_iff_norm_and_coprime.1 u).2 i j)⟩
theorem norm_injective : Function.Injective (map_int_to_rat : sq_matrix n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem norm_one_integral_extension_automorphism : map_int_to_rat (1 : sq_matrix n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem unit_norm_lift (h : multiplier_structure D D d α) {A B : sq_matrix D.n ℤ} (e : map_int_to_rat A = α) (e' : map_int_to_rat B = α⁻¹) : ∃ γ, preserves_structure D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := iff_integral_extension_automorphism.1 h
  have i : A * B = 1 := norm_injective (by rw [mul_integral_extension_automorphism_2, e, e', h1, norm_one_integral_extension_automorphism])
  let γ : gl_int D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, multiplicative_action_instance γ y = transpose_2 α y := fun y => e ▸ (hom_group_action_equiv γ y).symm
  have z : ∀ x, map_int_to_rat (ad D.L ℤ x) = ad D.L ℚ (cast_vec_int_to_rat x) := fun x => by
    ext i j; simp [map_int_to_rat, ad, cast_vec_int_to_rat, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => norm_injective ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((hom_composition_action _ _ y).symm.trans (by rw [h1, hom_identity_action]))⟩⟩, rfl⟩
  rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem conjugate_membership (h : multiplier_structure D D d α) {δ : gl_int D.n} (u : δ ∈ D.tag_of (M * d ^ 2)) : ∃ γ ∈ D.tag_of M, map_int_to_rat γ.1 = α⁻¹ * map_int_to_rat δ.1 * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := iff_integral_extension_automorphism.1 h
  have k : ∀ δ ∈ D.tag_of (M * d ^ 2), ∃ Z : sq_matrix D.n ℤ, map_int_to_rat (1 + (M : ℤ) • Z) = α⁻¹ * map_int_to_rat δ.1 * α := fun δ u => by
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using (mem_set_iff_norm_and_coprime.1 u).2
    have e : map_int_to_rat δ.1 = 1 + ((M : ℚ) * d ^ 2) • map_int_to_rat (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds i j)
      rw [← norm_one_integral_extension_automorphism]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_int_to_rat, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, left_inv_2 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (map_int_to_rat B * map_int_to_rat (of Z) * map_int_to_rat A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := unit_norm_lift (mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism h) (unit_for u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, is_unit_inverse, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, mem_set_iff_norm_and_coprime.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg map_int_to_rat g2).trans e⟩

theorem positive_d : multiplier_structure D D 1 1 := norm_one_is_unit one_pos
theorem action_preserves_X_integral_extension_automorphism (h : multiplier_structure D D d α) {y : vec_2 D.n ℝ} (m : y ∈ D.X) : transpose_2 α y ∈ D.X := h.2.1.2 y m
theorem group_action_preserves_subset {γ : gl_int D.n} (h : γ ∈ D.tag_of M) {y : vec_2 D.n ℝ} (m : y ∈ D.X) : multiplicative_action_instance γ y ∈ D.X := hom_group_action_equiv γ y ▸ action_preserves_X_integral_extension_automorphism (unit_for h) m
theorem action_composition_group_action_height_bounds_2 (γ δ : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance (γ * δ) y = multiplicative_action_instance γ (multiplicative_action_instance δ y) := by rw [← hom_group_action_equiv, ← hom_group_action_equiv, ← hom_group_action_equiv, character_mul_homomorphism, hom_composition_action]
theorem gl_rep_one (y : vec_2 D.n ℝ) : multiplicative_action_instance 1 y = y := by rw [← hom_group_action_equiv, Units.val_one, norm_one_integral_extension_automorphism, hom_identity_action]
theorem exists_conjugating_element_integral_extension_automorphism (h : multiplier_structure D D d α) {δ : gl_int D.n} (u : δ ∈ D.tag_of (M * d ^ 2)) : ∃ γ ∈ D.tag_of M, α * map_int_to_rat δ.1 = map_int_to_rat γ.1 * α := by
  obtain ⟨γ, m, e⟩ := conjugate_membership (inv_integral_extension_automorphism h) u
  exact ⟨γ, m, by rw [e, inv_eq_left_inv (right_inv_2 h), mul_assoc, left_inv_2 h, mul_one]⟩
section
variable {A B E : sq_matrix n ℤ}
theorem congruent_mod_N_refl : congruent_mod_n M A A := fun _ _ => by simp
theorem relation_M_symmetric (h : congruent_mod_n M A B) : congruent_mod_n M B A := fun i j => by simpa using (h i j).neg_right
theorem relation_M_transitive (h : congruent_mod_n M A B) (h' : congruent_mod_n M B E) : congruent_mod_n M A E := fun i j => by simpa using (h i j).add (h' i j)
theorem approx_cong_of_dvd {M' : ℕ} (l : M' ∣ M) (h : congruent_mod_n M A B) : congruent_mod_n M' A B := fun i j => (Int.natCast_dvd_natCast.2 l).trans (h i j)
theorem relation_M_multiplicative {A' B' : sq_matrix n ℤ} (h : congruent_mod_n M A B) (h' : congruent_mod_n M A' B') : congruent_mod_n M (A * A') (B * B') := fun i j => by
  rw [show A * A' - B * B' = (A - B) * A' + B * (A' - B') by rw [sub_mul, mul_sub, sub_add_sub_cancel], Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  exact (Finset.dvd_sum fun k _ => (h i k).mul_right _).add (Finset.dvd_sum fun k _ => (h' k j).mul_left _)
end
variable {C : D.galois_descent_data_approximation_admissibility} {σ : ℂ ≃+* ℂ} {y y' : vec_2 D.n ℝ} {u : ℕ → sq_matrix D.n ℤ}
theorem action_element_satisfies_C_relation {γ : gl_int D.n} (h : γ ∈ D.tag_of 3) (m : y ∈ D.X) : C.is_Galois_equivariant_pair (.refl ℂ) y (multiplicative_action_instance γ y) fun _ => γ.1 :=
  (C.one y m _ _).2 ⟨γ, h, rfl, fun _ _ => congruent_mod_N_refl⟩
theorem C_relation_left_action_scaling (h : C.is_Galois_equivariant_pair σ y y' u) {γ : gl_int D.n} (m : γ ∈ D.tag_of 3) : C.is_Galois_equivariant_pair σ y (multiplicative_action_instance γ y') fun N => γ.1 * u N :=
  C.mul σ (.refl ℂ) _ _ _ _ _ h (action_element_satisfies_C_relation m (C.wf _ _ _ _ h).2.1)
theorem C_relation_right_action_scaling {γ : gl_int D.n} (h : C.is_Galois_equivariant_pair σ (multiplicative_action_instance γ y) y' u) (m : γ ∈ D.tag_of 3) (k : y ∈ D.X) : C.is_Galois_equivariant_pair σ y y' fun N => u N * γ.1 :=
  C.mul (.refl ℂ) σ _ _ _ _ _ (action_element_satisfies_C_relation m k) h
theorem two_relations_factor {y'' u'} (h : C.is_Galois_equivariant_pair σ y y' u) (h' : C.is_Galois_equivariant_pair σ y y'' u') :
    ∃ γ ∈ D.tag_of 3, y'' = multiplicative_action_instance γ y' ∧ ∀ N, 0 < N → congruent_mod_n N (u' N) (γ.1 * u N) := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  have k := C.mul _ _ _ _ _ _ _ a h'
  rw [RingEquiv.symm_trans_self] at k
  obtain ⟨γ, m, e, c⟩ := (C.one y' (C.wf _ _ _ _ h).2.1 _ _).1 k
  exact ⟨γ, m, e, fun N n => relation_M_transitive (by simpa only [mul_one, mul_assoc] using relation_M_multiplicative (congruent_mod_N_refl (A := u' N)) (relation_M_symmetric (b N n)))
    (relation_M_multiplicative (c N n) congruent_mod_N_refl)⟩
theorem C_relation_eval_divisibility (h : C.is_Galois_equivariant_pair σ y y' u) (m : 0 < M) (m' : 3 ∣ M) {x : vec_2 D.n ℝ} (k : x ∈ D.X) : ∃ x' w, C.is_Galois_equivariant_pair σ x x' w ∧ congruent_mod_n M (w M) (u M) :=
  let ⟨_, _, a⟩ := C.lin M σ y y' u m m' h; (a x k).1
theorem lift_matches_truncation (h : C.is_Galois_equivariant_pair σ y y' u) {M' : ℕ} (m : 0 < M) (l : M' ∣ M) : congruent_mod_n M' (u M') (u M) := (C.wf _ _ _ _ h).2.2.2.1 M' M m l

end almost_complex_lattice_automorphic.integral_extension_automorphism
