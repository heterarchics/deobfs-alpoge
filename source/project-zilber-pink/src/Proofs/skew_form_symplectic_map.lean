import Proofs.equivariant_matrix

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.S
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over anti_commutes_with_J)
open theta_series_lie_algebra (submodule_of_sub make_tuple is_product_function neighborhood_structure seminorm_axioms)
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R']

variable (D R) in
def analytic_path_structure (χ : vec_2 n ℚ) : sq_matrix n R := -((poly_q D R)ᵀ * (of fun a => bounded_of_le R χ ᵥ* (D.L.c a).map Int.cast) * poly_q D R)
theorem skew_form_base_change (χ : vec_2 n ℚ) : map_int_poly_to_rat R (analytic_path_structure D ℚ χ) = analytic_path_structure D R χ := by
  rw [analytic_path_structure, analytic_path_structure, ← base_change_from_Q_special_eigenspace_transform_3 (R := R)]; ext; simp [map_int_poly_to_rat, mul_apply, vecMul, dotProduct, bounded_of_le]
theorem skew_form_bilinear_identity (χ : vec_2 n ℚ) (u v : vec_2 n R) : u ⬝ᵥ analytic_path_structure D R χ *ᵥ v = -(bounded_of_le R χ ⬝ᵥ ad D.L R (poly_q D R *ᵥ u) *ᵥ poly_q D R *ᵥ v) := by
  rw [analytic_path_structure, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad, sum_mulVec,
    dotProduct_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, dotProduct_smul, dotProduct_mulVec]; rfl)
theorem map_j_ideal (f : R →+* R') : (J (Fin g) R).map f = J (Fin g) R' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem symplectic_entry_map_ring_hom (f : R →+* R') (i j) : f (J (Fin g) R i j) = J (Fin g) R' i j := congrFun (congrFun (map_j_ideal f) i) j
theorem map_ring_hom_special_eigenspace_transform_2 (f : R →+* R') (c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : neighborhood_structure r R) :
    (submodule_of_sub c a v S).map f = submodule_of_sub (f c) (a.map f) (v.map f) (S.map f) := by
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective j <;>
    simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, symplectic_entry_map_ring_hom, mul_apply, one_apply, apply_ite f]
theorem symplectic_pairing_map_ring_hom (f : R →+* R') (p q : is_product_function g r R) : (make_tuple p q).map f = make_tuple (p.map f) (q.map f) := by
  ext; simp [make_tuple, symplectic_entry_map_ring_hom, mul_apply]
theorem invariance_under (x : vec_2 n R) : iterated_power_tower_bounded_height_finiteness D R (poly_p D R *ᵥ x) = iterated_power_tower_bounded_height_finiteness D R x := by
  conv_rhs => rw [← c_vertex_element (D := D) x, iterated_power_tower_bounded_height_finiteness, add_dotProduct, add_dotProduct, ← iterated_power_tower_bounded_height_finiteness, ← iterated_power_tower_bounded_height_finiteness, ← iterated_power_tower_bounded_height_finiteness, vanishes_on_G_succ (identity_map_ofReal x), vanishes_on_G_succ (double_poly_map x), add_zero, add_zero]

structure automorphic_data_structure_automorphic_equivariance_bounds (D : theta_structure_torus_fourier_theta_series n) (g r : ℕ) where
  χ : Fin r → vec_2 n ℚ
  E : Fin r → Matrix (fin_g_coproduct g) (Fin n) ℚ
  F : Fin r → Matrix (Fin n) (fin_g_coproduct g) ℚ
  one : ∑ j, E j * F j = 1
  algebraic_extension_formally_etale : ∀ i j, F i * E j = if i = j then poly_q D ℚ else 0
  theta_specialization : ∀ i j, (E i)ᵀ * J (Fin g) ℚ * E j = if i = j then analytic_path_structure D ℚ (χ j) else 0
theorem exists_extension_with_character {J₀ : vec_2 n ℝ} (h : is_admissible_sub D J₀) (χ : Fin r → vec_2 n ℚ) (p : ∀ j, hermitian_complex_structure D J₀ (bounded_of_le ℝ (χ j))) :
    ∃ g, ∃ k : automorphic_data_structure_automorphic_equivariance_bounds D g r, k.χ = χ := by
  obtain ⟨B, hB⟩ : ∃ B : (Fin r → vec_2 n ℚ) →ₗ[ℚ] (Fin r → vec_2 n ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = ∑ j, u j ⬝ᵥ analytic_path_structure D ℚ (χ j) *ᵥ v j :=
    ⟨∑ j, (toLinearMap₂' ℚ (analytic_path_structure D ℚ (χ j))).compl₁₂ (.proj j) (.proj j), fun u v => by simp [toLinearMap₂'_apply']⟩
  have sg : ∀ j v, Pi.single j (poly_q D ℚ *ᵥ v) ∈ Submodule.pi Set.univ fun _ : Fin r => G D ℚ 1 := fun j v i _ => by
    by_cases e : i = j <;> simp [e, identity_map_ofReal]
  obtain ⟨g, b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := alternating_form_hyperbolic_basis B (fun u v => by
      simp only [hB, skew_form_bilinear_identity, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, dotProduct_neg])
    (Submodule.pi Set.univ fun _ => G D ℚ 1) fun v m q => funext fun j => by_contra fun z => by
      have e : analytic_path_structure D ℚ (χ j) *ᵥ v j = 0 := dotProduct_self_eq_zero.1 (by
        have := q _ (sg j (analytic_path_structure D ℚ (χ j) *ᵥ v j))
        rw [hB, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same, skew_form_bilinear_identity, (e_operators_on_grade_one (identity_map_ofReal _)).2.1] at this
        rwa [skew_form_bilinear_identity])
      have m' : bounded_of_le ℝ (v j) ∈ G D ℝ 1 := G_map_ring_hom (Rat.castHom ℝ) (m j trivial)
      have := skew_form_bilinear_identity (D := D) (χ j) (ad D.L ℝ J₀ *ᵥ bounded_of_le ℝ (v j)) (bounded_of_le ℝ (v j))
      rw [← skew_form_base_change, map_rational_matrix_mulVec, e, (e_operators_on_grade_one m').2.1, (e_operators_on_grade_one (ad_preserves_grading (j := 0) h.1 m')).2.1, ad_antisymmetric_simultaneous_diagonalization_lie (_ *ᵥ _), dotProduct_neg, neg_neg] at this
      exact (p j _ m' fun c => z (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))).ne (.trans (by simp [dotProduct]) this)
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ : ∃ F : Fin r → Matrix (Fin n) (fin_g_coproduct g) ℚ, (∀ j c, F j *ᵥ c ∈ G D ℚ 1) ∧
      (∀ z k, B (b k) z = (∑ j, (F j)ᵀ *ᵥ analytic_path_structure D ℚ (χ j) *ᵥ z j) k) ∧ ∑ j, (F j)ᵀ * (analytic_path_structure D ℚ (χ j) * F j) = J (Fin g) ℚ :=
    ⟨fun j => of fun a i => b i j a, fun j c => by
      rw [mulVec_eq_sum]; exact sum_mem fun i _ => Submodule.smul_mem _ (c i) (bound_iterated i j trivial) |> (op_smul_eq_smul (c i) (b i j) ▸ ·),
      fun z k => by rw [hB, Finset.sum_apply]; rfl, Matrix.ext fun i k => by rw [← k_leq_R_bound, hB, Matrix.sum_apply]; rfl⟩
  have p1 : ∀ j, analytic_path_structure D ℚ (χ j) * poly_q D ℚ = analytic_path_structure D ℚ (χ j) ∧ (poly_q D ℚ)ᵀ * analytic_path_structure D ℚ (χ j) = analytic_path_structure D ℚ (χ j) := fun j =>
    ⟨matrix_bilinear_form_injective fun u v => by rw [← mulVec_mulVec, skew_form_bilinear_identity, skew_form_bilinear_identity, (e_operators_on_grade_one (identity_map_ofReal _)).2.1], matrix_bilinear_form_injective fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, skew_form_bilinear_identity, skew_form_bilinear_identity, (e_operators_on_grade_one (identity_map_ofReal _)).2.1]⟩
  have pair_element : ∀ M : Matrix (fin_g_coproduct g) (Fin n) ℚ, J (Fin g) ℚ * (-J (Fin g) ℚ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, mul_neg, J_squared, neg_neg, Matrix.one_mul]
  have algebraic_extension_formally_etale : ∀ i j, F i * (-J (Fin g) ℚ * ((F j)ᵀ * analytic_path_structure D ℚ (χ j))) = if i = j then poly_q D ℚ else 0 := fun i j => eigenvector_separation fun v => by
    have := congrFun (card_le_two_pow_T ((fun i => F i *ᵥ (-J (Fin g) ℚ * ((F j)ᵀ * analytic_path_structure D ℚ (χ j))) *ᵥ v) - Pi.single j (poly_q D ℚ *ᵥ v))
      (sub_mem (fun i _ => f1 i _) (sg j v)) fun k => by
        rw [map_sub, f2, f2, Finset.sum_eq_single j (f := fun i => (F i)ᵀ *ᵥ _ *ᵥ Pi.single (M := fun _ => vec_2 n ℚ) j _ i)
          (fun i _ e => by simp [e]) (by simp), Pi.single_eq_same]
        simp only [mulVec_mulVec (_ *ᵥ v)]
        rw [← sum_mulVec, l_fixes_vector_c, mulVec_mulVec, pair_element, mulVec_mulVec, Matrix.mul_assoc, (p1 j).1, sub_self]) i
    refine (mulVec_mulVec _ _ _).symm.trans ((sub_eq_zero.1 this).trans ?_)
    by_cases e : i = j <;> simp [e]
  refine ⟨g, ⟨χ, fun j => -J (Fin g) ℚ * ((F j)ᵀ * analytic_path_structure D ℚ (χ j)), F, ?_, algebraic_extension_formally_etale, fun i j => ?_⟩, rfl⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, l_fixes_vector_c, neg_mul, J_squared, neg_neg]
  · rw [Matrix.mul_assoc, pair_element, ← Matrix.mul_assoc, ← transpose_mul, algebraic_extension_formally_etale]
    by_cases e : i = j <;> simp [e, eq_comm (a := j), p1]

namespace automorphic_data_structure_automorphic_equivariance_bounds
variable (k : automorphic_data_structure_automorphic_equivariance_bounds D g r) {x y : vec_2 n R} {i j : Fin r}
theorem matrix_image (u : fin_g_coproduct g → R) : ∑ j, map_int_poly_to_rat R (k.E j) *ᵥ map_int_poly_to_rat R (k.F j) *ᵥ u = u := by
  have := congrArg (Rat.castHom R).mapMatrix k.one
  rw [map_sum, map_one] at this
  simp only [mulVec_mulVec, ← matrix_map_rat_cast_mul]
  rw [← sum_mulVec]
  exact (congrArg (· *ᵥ u) this).trans (one_mulVec u)
theorem orthogonality_E_F (x : vec_2 n R) : map_int_poly_to_rat R (k.F i) *ᵥ map_int_poly_to_rat R (k.E j) *ᵥ x = if i = j then poly_q D R *ᵥ x else 0 := by
  rw [mulVec_mulVec, ← matrix_map_rat_cast_mul, k.algebraic_extension_formally_etale]
  split_ifs
  exacts [by rw [base_change_from_Q_special_eigenspace_transform_3], by simp [map_int_poly_to_rat]]
theorem cross_inner_product_E (x y : vec_2 n R) : (map_int_poly_to_rat R (k.E i) *ᵥ x) ⬝ᵥ J (Fin g) R *ᵥ map_int_poly_to_rat R (k.E j) *ᵥ y =
    if i = j then -(bounded_of_le R (k.χ j) ⬝ᵥ ad D.L R (poly_q D R *ᵥ x) *ᵥ poly_q D R *ᵥ y) else 0 := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← map_j_ideal (Rat.castHom R)]
  change x ⬝ᵥ (map_int_poly_to_rat R (k.E i)ᵀ * map_int_poly_to_rat R _ * _) *ᵥ y = _
  rw [← matrix_map_rat_cast_mul, ← matrix_map_rat_cast_mul, k.theta_specialization]
  split_ifs
  exacts [by rw [skew_form_base_change, skew_form_bilinear_identity], by simp [map_int_poly_to_rat]]
theorem eisenstein_e2 (x : vec_2 n R) : map_int_poly_to_rat R (k.E j) *ᵥ poly_q D R *ᵥ x = map_int_poly_to_rat R (k.E j) *ᵥ x := by
  rw [← k.matrix_image (_ *ᵥ x), Finset.sum_eq_single j (fun i _ e => by simp [k.orthogonality_E_F, e, -mulVec_mulVec]) (by simp), k.orthogonality_E_F, ite_eq_left rfl]
theorem F_j_maps_into_G (u : fin_g_coproduct g → R) : map_int_poly_to_rat R (k.F j) *ᵥ u ∈ G D R 1 := by
  rw [← k.matrix_image u, mulVec_sum]
  exact sum_mem fun i _ => by rw [k.orthogonality_E_F]; split_ifs; exacts [identity_map_ofReal _, zero_mem _]
theorem ext1 {M N : matrix_over g R} (h : ∀ j, ∀ v ∈ G D R 1, M *ᵥ map_int_poly_to_rat R (k.E j) *ᵥ v = N *ᵥ map_int_poly_to_rat R (k.E j) *ᵥ v) : M = N := eigenvector_separation fun u => by
  rw [← k.matrix_image u, mulVec_sum, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => h j _ (k.F_j_maps_into_G u)
section
variable (R)
def a : vec_2 n R →ₗ[R] matrix_over g R where
  toFun x := ∑ j, map_int_poly_to_rat R (k.E j) * ad D.L R x * map_int_poly_to_rat R (k.F j) - iterated_power_tower_bounded_height_finiteness D R x • 1
  map_add' x y := by simp only [ad_additive_adjoint_structure_constants, iterated_power_tower_bounded_height_finiteness, add_dotProduct, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, add_smul]; abel
  map_smul' c x := by simp [ad_smul_linear_bilinear_symplectic_bounds, iterated_power_tower_bounded_height_finiteness, smul_sub, Finset.smul_sum, mul_smul]
def v : vec_2 n R →ₗ[R] is_product_function g r R where
  toFun x := of fun i j => (map_int_poly_to_rat R (k.E j) *ᵥ x) i
  map_add' x y := by ext; simp [mulVec_add]
  map_smul' c x := by ext; simp [mulVec_smul]
def s : vec_2 n R →ₗ[R] neighborhood_structure r R where
  toFun x := diagonal fun j => 2 * bounded_of_le R (k.χ j) ⬝ᵥ lie_adjoint_and_bilinear_forms D R *ᵥ x
  map_add' x y := by simp [mulVec_add, mul_add]
  map_smul' c x := by ext; simp [mulVec_smul, diagonal_apply, mul_left_comm]
def ρ₀ (x : vec_2 n R) : matrix_over (g + r) R := submodule_of_sub (-iterated_power_tower_bounded_height_finiteness D R x) (k.a R x) (k.v R x) (k.s R x)
end
theorem linear_combination_of_evaluations (M : seminorm_axioms) (x y : vec_2 n R) (t : R) : k.ρ₀ R (x + t • y) = k.ρ₀ R x + t • k.ρ₀ R y := by
  simp only [ρ₀, ((M g r).1 R _ _ _ _ _ _ _ _ _).1, map_add, map_smul, iterated_power_tower_bounded_height_finiteness, add_dotProduct, smul_dotProduct, smul_eq_mul, neg_add, mul_neg]
variable (R) in
def ρ (M : seminorm_axioms) : vec_2 n R →ₗ[R] matrix_over (g + r) R where
  toFun := k.ρ₀ R
  map_add' x y := by simpa using k.linear_combination_of_evaluations M x y 1
  map_smul' c x := by simpa [show k.ρ₀ R 0 = 0 by simpa using k.linear_combination_of_evaluations M 0 0 (1 : R)] using k.linear_combination_of_evaluations M 0 x c
theorem a_E_j_commute (x : vec_2 n R) (h : y ∈ G D R 1) :
    k.a R x *ᵥ map_int_poly_to_rat R (k.E j) *ᵥ y = map_int_poly_to_rat R (k.E j) *ᵥ ad D.L R (poly_p D R *ᵥ x) *ᵥ y - iterated_power_tower_bounded_height_finiteness D R x • map_int_poly_to_rat R (k.E j) *ᵥ y := by
  change (_ - _ : matrix_over g R) *ᵥ _ = _
  rw [sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single j (fun i _ e => by
    rw [← mulVec_mulVec, k.orthogonality_E_F, ite_eq_right e, mulVec_zero]) (by simp), ← mulVec_mulVec, k.orthogonality_E_F, ite_eq_left rfl, ← mulVec_mulVec,
    (e_operators_on_grade_one h).2.1, ← k.eisenstein_e2, (commutator_span x y).2.1, (e_operators_on_grade_one h).1, (e_operators_on_grade_one h).2.1, mulVec_zero, add_zero]
theorem coefficient_zero_on_inr (x : vec_2 n R) : k.a R (poly_p D R *ᵥ x) = k.a R x := k.ext1 fun _ _ h => by rw [k.a_E_j_commute _ h, k.a_E_j_commute _ h, invariance_under, (e_operators_on_grade_zero (zero_ring_subsingleton x)).1]
theorem v_invariant_under_proj (x : vec_2 n R) : k.v R (poly_q D R *ᵥ x) = k.v R x := Matrix.ext fun i _ => congrFun (k.eisenstein_e2 x) i
theorem bound_qa_le_j_negation_vector_bounds_3 (x : vec_2 n R) : k.s R (lie_adjoint_and_bilinear_forms D R *ᵥ x) = k.s R x := congrArg diagonal (by rw [(e_operators_on_grade_two (double_poly_map x)).2.2])
theorem a_is_weight_vector (w : def_root_group_frobenius D) (x : vec_2 n R) : anti_commutes_with_J (k.a R x) := k.ext1 fun j y h => dotProduct_eq _ _ fun u => by
  rw [← k.matrix_image u, dotProduct_sum, zero_mulVec, zero_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  have m := k.F_j_maps_into_G (j := i) u
  rw [dotProduct_comm, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_mulVec, vecMul_transpose, k.a_E_j_commute _ h,
    k.a_E_j_commute _ m]
  have := congrArg (bounded_of_le R (k.χ j) ⬝ᵥ ·) ((twisted_discriminant _ _ _).symm.trans (ad_x_mul_vec_G2_eigenvalue w (poly_p D R *ᵥ x) (ad_preserves_grading m h)))
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_add, k.cross_inner_product_E, invariance_under,
    (e_operators_on_grade_one h).2.1, (e_operators_on_grade_one m).2.1, (e_operators_on_grade_one (ad_preserves_grading (zero_ring_subsingleton x) h)).2.1, (e_operators_on_grade_one (ad_preserves_grading (zero_ring_subsingleton x) m)).2.1, smul_eq_mul] at this ⊢
  split_ifs
  exacts [by linear_combination -this, by simp]
theorem a_of_ad_bracket (x y : vec_2 n R) : k.a R (ad D.L R x *ᵥ y) = k.a R x * k.a R y - k.a R y * k.a R x := k.ext1 fun j u h => by
  simp only [sub_mulVec, ← mulVec_mulVec, k.a_E_j_commute _ h, mulVec_sub, mulVec_smul, k.a_E_j_commute _ (ad_preserves_grading (zero_ring_subsingleton _) h), ad_mul_vec_is_zero, (commutator_span x y).1, ad_antisymmetry_lie_algebra_adjoint_properties]
  module
theorem v_of_ad_bracket (x y : vec_2 n R) : k.v R (ad D.L R x *ᵥ y) =
    k.a R x * k.v R y - k.a R y * k.v R x + -iterated_power_tower_bounded_height_finiteness D R y • k.v R x - -iterated_power_tower_bounded_height_finiteness D R x • k.v R y := Matrix.ext fun i j => congrFun (show
      map_int_poly_to_rat R (k.E j) *ᵥ ad D.L R x *ᵥ y = k.a R x *ᵥ map_int_poly_to_rat R (k.E j) *ᵥ y - k.a R y *ᵥ map_int_poly_to_rat R (k.E j) *ᵥ x + -iterated_power_tower_bounded_height_finiteness D R y • map_int_poly_to_rat R (k.E j) *ᵥ x -
        -iterated_power_tower_bounded_height_finiteness D R x • map_int_poly_to_rat R (k.E j) *ᵥ y by
    rw [← k.eisenstein_e2, ← k.eisenstein_e2 x, ← k.eisenstein_e2 y, k.a_E_j_commute _ (identity_map_ofReal _), k.a_E_j_commute _ (identity_map_ofReal _), (commutator_span x y).2.1, ad_antisymmetric_simultaneous_diagonalization_lie (poly_q D R *ᵥ x), mulVec_add, mulVec_neg]
    module) i
theorem s_of_ad_bracket (w : def_root_group_frobenius D) (x y : vec_2 n R) : k.s R (ad D.L R x *ᵥ y) =
    make_tuple (k.v R x) (k.v R y) + (2 * -iterated_power_tower_bounded_height_finiteness D R y) • k.s R x - (2 * -iterated_power_tower_bounded_height_finiteness D R x) • k.s R y := Matrix.ext fun i j => by
  have e : ∀ x y, ((k.v R x)ᵀ * J (Fin g) R * k.v R y) i j = _ := fun x y =>
    (congrFun (congrFun (Matrix.mul_assoc _ _ _) i) j).trans (k.cross_inner_product_E x y)
  simp only [make_tuple, s, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, e, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply,
    (commutator_span x y).2.2, ad_antisymmetric_simultaneous_diagonalization_lie (lie_adjoint_and_bilinear_forms D R *ᵥ x), ad_antisymmetric_simultaneous_diagonalization_lie (poly_q D R *ᵥ y), ad_x_mul_vec_G2_eigenvalue w _ (double_poly_map _), invariance_under, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul]
  split_ifs with c
  exacts [by subst c; ring, by simp]
theorem rho_of_ad_bracket (M : seminorm_axioms) (w : def_root_group_frobenius D) (x y : vec_2 n R) : k.ρ R M (ad D.L R x *ᵥ y) = k.ρ R M x * k.ρ R M y - k.ρ R M y * k.ρ R M x := by
  refine Eq.trans ?_ (((M g r).1 R _ _ 0 _ _ _ _ _ _).2.2.2.2 (k.a_is_weight_vector w x) (k.a_is_weight_vector w y)).symm
  rw [← k.a_of_ad_bracket, ← k.v_of_ad_bracket, ← k.s_of_ad_bracket w, ← neg_zero, ← ad_mul_vec_is_zero (D := D) x y]; rfl
variable (f : R →+* R')
theorem a_commutes_with_map (x : vec_2 n R) : (k.a R x).map f = k.a R' (f ∘ x) := by
  change f.mapMatrix (_ - _) = _ - _
  rw [map_sub, map_sum, ← projection_commutes_with_map_special_eigenspace_transform]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [← rational_matrix_map_compat f, ← rational_matrix_map_compat f, ← map_ad_map, ← Matrix.map_mul, ← Matrix.map_mul]; rfl
  · ext; simp [one_apply, apply_ite f]
theorem v_commutes_with_map (x : vec_2 n R) : (k.v R x).map f = k.v R' (f ∘ x) :=
  Matrix.ext fun i j => (f.map_mulVec _ x i).trans (by rw [rational_matrix_map_compat]; rfl)
theorem s_commutes_with_map (x : vec_2 n R) : (k.s R x).map f = k.s R' (f ∘ x) := (diagonal_map f.map_zero).trans (congrArg diagonal (funext fun j => by
  rw [map_mul, map_ofNat, f.map_dotProduct, vec_map_rat_cast_compat_ring_hom, ← map_idempotent_special_eigenspace_transform_4 f, ← funext (f.map_mulVec _ x)]; rfl))
theorem rho_expand_via_basis (M : seminorm_axioms) (x : vec_2 n R) : ∑ i, x i • map_int_poly_to_rat R (k.ρ ℚ M (Pi.single i 1)) = k.ρ R M x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← show Rat.castHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun j => by by_cases e : j = i <;> simp [e]]
  exact congrArg _ ((map_ring_hom_special_eigenspace_transform_2 (Rat.castHom R) _ _ _ _).trans (by rw [map_neg, projection_commutes_with_map_special_eigenspace_transform, a_commutes_with_map, v_commutes_with_map, s_commutes_with_map]; rfl))
end automorphic_data_structure_automorphic_equivariance_bounds
end automorphic_transfer_framework.S
