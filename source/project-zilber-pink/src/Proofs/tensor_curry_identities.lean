import Proofs.int_rat_matrix_embedding_2
import Proofs.kronecker_stabilizer_uniformity
import Proofs.bilinear_form_shift_operator
import Proofs.matrix_rat_linear_map
import Proofs.diophantine_bounded_span
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def (cauchy_approximation projection_bound_statement_diophantine_bounded_span unique_fixed_point_nearby)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_implies_mem matrix_cast_mul map_injective_matrix map_all_ones_matrix)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem symplectic_trace_negative (l1 : inverse_sq_list) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {z : matrix_over g ℝ} (h : z * cast_to_complex τ = cast_to_complex τ * z) (h0 : z ≠ 0) :
    0 < -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := matrix_quadratic_form_bounds.number_theoretic_transfer.G.zero_from_trace_condition a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have left_kernel_of_one_minus_eps := J_squared (Fin g) ℝ
  rwa [Matrix.inv_eq_right_inv (B := -(cast_to_complex τ * J (Fin g) ℝ)) (by
    unfold neg_j_times_tau; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - left_kernel_of_one_minus_eps), transpose_transpose,
    show zᵀ * neg_j_times_tau τ * z * -(cast_to_complex τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold neg_j_times_tau
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * cast_to_complex τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this

theorem centralizer_commutation_under_hypotheses (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (f_i_nonzero : bilinear_form_shift_operator.ackermann_13) : unique_fixed_point_nearby := by
  intro g 𝒯 γ x ⟨τ₀, h₀⟩ hs h4 hst hx
  let φ : matrix_over g ℤ →+* matrix_over g ℝ := (Int.castRingHom ℝ).mapMatrix
  have alg_hom_map : ∀ z, toR (omega_is_good z) = φ z := fun z => by ext i j; simp [toR, omega_is_good, φ]
  have e1 : φ γ.1 * φ γ⁻¹.1 = 1 := by rw [← map_mul, poly_q.unit_mul_inv, map_one]
  let A : AddSubgroup (matrix_over g ℤ) :=
    { carrier := {z | ∀ τ ∈ 𝒯, φ z * cast_to_complex τ = cast_to_complex τ * φ z}
      add_mem' := fun a b τ h => by rw [map_add, add_mul, mul_add, a τ h, b τ h]
      zero_mem' := fun τ _ => by rw [map_zero, zero_mul, mul_zero]
      neg_mem' := fun a τ h => by rw [map_neg, neg_mul, mul_neg, a τ h] }
  have st : ∀ z ∈ A, γ.1 * z * γ⁻¹.1 ∈ A := fun z hz τ h => by
    have a := hz _ (hst τ h)
    rw [(choice_q_H_pi_bound g).1, (((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 γ⁻¹).1).2 τ (hs h)).2.1, alg_hom_map, inv_eq_left_inv e1] at a
    rw [map_mul, map_mul]
    linear_combination (norm := noncomm_ring) φ γ.1 * a * φ γ⁻¹.1 - φ γ.1 * φ z * φ γ⁻¹.1 * cast_to_complex τ * e1
      + e1 * (cast_to_complex τ * φ γ.1 * φ z * φ γ⁻¹.1)
  let B : A →+ A →+ ℤ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace) fun a b => by
      rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add])
    fun a b => AddMonoidHom.ext fun y => by
      show -((a.1 + b.1)ᵀ * _ * _ * _).trace = -(a.1ᵀ * _ * _ * _).trace + -(b.1ᵀ * _ * _ * _).trace
      rw [transpose_add, add_mul, add_mul, add_mul, trace_add, neg_add]
  have hB : ∀ x y, B x y = -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace := fun _ _ => rfl
  obtain ⟨D, hD, z, hz⟩ := poly_q.rep_mul_integrable x
  have key := f_i_nonzero A B (fun z => ⟨_, st z.1 z.2⟩) (fun a b => ?_) (fun a ha => ?_) (fun a b => ?_) (fun a => ?_)
    ⟨z, fun τ h => ?_⟩
  · have a1 : γ.1 * z = z * γ.1 := by
      have := congrArg (· * γ.1) (congrArg Subtype.val key)
      simpa only [mul_assoc, poly_q.unit_inv_mul, mul_one] using this
    have a2 := congrArg omega_is_good a1
    rw [poly_q.int_to_rat_mul, poly_q.int_to_rat_mul, hz, Matrix.mul_smul, Matrix.smul_mul] at a2
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') a2
  · rw [hB, hB, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_neg]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · have := symplectic_trace_negative l1 (hs h₀) (a.2 τ₀ h₀) fun e => ha (Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℝ))
      (e.trans (map_zero φ).symm)))
    rw [← poly_q.symplectic_form_map (Int.castRingHom ℝ), show (φ a.1)ᵀ = φ a.1ᵀ from rfl, ← map_mul, ← map_mul, ← map_mul] at this
    have e : (φ (a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ)).trace = ((a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ).trace : ℤ) :=
      (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
    rw [e] at this
    rw [hB]
    exact_mod_cast this
  · have s1 := SymplecticGroup.mem_iff'.1 γ.2
    have s2 := SymplecticGroup.mem_iff.1 γ⁻¹.2
    rw [hB, hB, show (γ.1 * a.1 * γ⁻¹.1)ᵀ * J (Fin g) ℤ * (γ.1 * b.1 * γ⁻¹.1) * J (Fin g) ℤ =
      γ⁻¹.1ᵀ * (a.1ᵀ * (γ.1ᵀ * J (Fin g) ℤ * γ.1) * b.1 * (γ⁻¹.1 * J (Fin g) ℤ)) by
        simp only [transpose_mul, mul_assoc], s1, trace_mul_comm, mul_assoc _ (γ⁻¹.1 * _), s2]
  · choose N hN using h4
    have e : γ.1 = 1 + 4 • of N := by
      rw [← sub_eq_iff_eq_add']; ext i j; rw [hN]; simp
    have e2 : γ.1 * a.1 * γ⁻¹.1 - a.1 = 4 • ((of N * a.1 - a.1 * of N) * γ⁻¹.1) := by
      have := poly_q.unit_mul_inv γ
      generalize γ⁻¹.1 = c at this ⊢
      rw [e] at this ⊢
      linear_combination (norm := noncomm_ring) a.1 * this
    refine ⟨⟨_, fun τ h => ?_⟩, Subtype.ext e2⟩
    have := (A.sub_mem (st _ a.2) a.2) τ h
    rw [e2, map_nsmul, smul_mul_assoc, mul_smul_comm] at this
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact smul_right_injective _ (by norm_num) this
  · rw [← alg_hom_map, hz, show toR ((D : ℚ) • x) = (D : ℝ) • toR x by ext i j; simp [toR], Matrix.mul_smul, Matrix.smul_mul, hx τ h]

section
variable {R : Type} [CommRing R]
def p_adics_uncountable (g r : ℕ) (R : Type) [CommRing R] : (fin_g_coproduct g × Fin r → R) ≃ₗ[R] theta_series_lie_algebra.is_product_function g r R where
  toFun x := of fun p j => x (p, j)
  invFun y p := y p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem curry_fin_mul_apply (x : fin_g_coproduct g × Fin r → R) (p j) : p_adics_uncountable g r R x p j = x (p, j) := rfl
theorem curry_fin_mul_mat_mul_vec (A : matrix_over g R) (x : fin_g_coproduct g × Fin r → R) :
    p_adics_uncountable g r R ((A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) *ᵥ x) = A * p_adics_uncountable g r R x := by
  ext p j
  simp [curry_fin_mul_apply, mulVec, dotProduct, Fintype.sum_prod_type (α₁ := fin_g_coproduct g), Matrix.one_apply, Matrix.mul_apply, -Fintype.sum_sum_type]
theorem uniqueness_of_w (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) R) (x : fin_g_coproduct g × Fin r → R) :
    cauchy_approximation (fun j k => of fun p q => P (p, j) (q, k)) (p_adics_uncountable g r R x) = p_adics_uncountable g r R (P *ᵥ x) := by
  ext p j
  simp [cauchy_approximation, curry_fin_mul_apply, Matrix.sum_apply, mulVec, dotProduct, Fintype.sum_prod_type_right (α₁ := fin_g_coproduct g), Matrix.mul_apply,
    single_apply, ite_and, -Fintype.sum_sum_type]
theorem tensor_one_neg (A : matrix_over g R) : (-A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) = -(A ⊗ₖ 1) := by ext; simp
theorem tensor_one_mul (A B : matrix_over g R) : A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * B ⊗ₖ 1 = (A * B) ⊗ₖ 1 := by
  rw [← mul_kronecker_mul, mul_one]
theorem tensor_one_transpose (A : matrix_over g R) : (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R))ᵀ = Aᵀ ⊗ₖ 1 := by
  rw [← kroneckerMap_transpose, transpose_one]
theorem tensor_one_map_ring_hom {R' : Type} [CommRing R'] (f : R →+* R') (A : matrix_over g R) :
    (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)).map f = A.map f ⊗ₖ 1 := by
  ext a b; simp [Matrix.one_apply, apply_ite f]
end

theorem projection_bound_statement_height_bounds_and_theta_series_approximation (l1 : inverse_sq_list) (e1 : bilinear_form_shift_operator.A_succ2_E1) : projection_bound_statement_diophantine_bounded_span := by
  intro g r
  obtain ⟨c, e1⟩ := e1 (fin_g_coproduct g × Fin r)
  refine ⟨2 * c, fun 𝔥 B τ X hX h_intro_96 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ h_intro_96.1
  have unitary_embedding : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [tensor_one_mul, J_squared, tensor_one_neg, one_kronecker_one]
  have intertwining_data_cone_pullback_descent : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (tensor_one_map_ring_hom (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have product_finite_type_cond : ∀ (A : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℝ) x y,
      bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering, intertwining_data_cone_pullback_descent, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have q_bracket_bound : (cast_to_complex τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = neg_j_times_tau τ ⊗ₖ 1 := by
    rw [tensor_one_transpose, tensor_one_mul, eq_neg_of_add_eq_zero_left a2]; rfl
  have pm_identity := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ real_span_lie 𝔥, ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, Y * y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B := fun Y hY y hy =>
    matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.span_membership_via_generators (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : matrix_over g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact linear_map_preserves_extension ⟨⟨(matrix_map_K_to_C ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (matrix_cast_mul (K := ℝ) A b).subst (motive := (· ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B)) (map_mem_extension (hB A hA b hb))) y hy)
  have h_tau_7 : ∀ Y ∈ real_span_lie 𝔥, ∀ x ∈ (extend_scalars_submodule_theta_series_lie_algebra ℝ B).comap (p_adics_uncountable g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (extend_scalars_submodule_theta_series_lie_algebra ℝ B).comap (p_adics_uncountable g r ℝ).toLinearMap := fun Y hY x hx => by
    show p_adics_uncountable g r ℝ _ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B
    rw [curry_fin_mul_mat_mul_vec]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, two_pow_le_ack_three, -, ad_H_is_diagonalizable⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (cast_to_complex τ ⊗ₖ 1) ((extend_scalars_submodule_theta_series_lie_algebra ℝ B).comap (p_adics_uncountable g r ℝ).toLinearMap) X
    ⟨by rw [tensor_one_transpose, J_transpose, tensor_one_neg], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, unitary_embedding, neg_neg]),
      by rw [tensor_one_mul, a1, tensor_one_neg, one_kronecker_one], fun x y => by
        rw [product_finite_type_cond, product_finite_type_cond, q_bracket_bound, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 pm_identity.1).eq, dotProduct_comm],
      fun x hx => by rw [bilinear_form_shift_operator.norm_sq_of_bounded_degree, product_finite_type_cond, q_bracket_bound]; simpa using pm_identity.dotProduct_mulVec_pos hx⟩
    ⟨unitary_embedding ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => linear_map_preserves_extension (p_adics_uncountable g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := poly_q.rational_matrix_denominator_bound fun p : fin_g_coproduct g × Fin r => b p.1 p.2
      have e : bilinear_form_shift_operator.evaluate_over_D z = (F : ℝ) • (p_adics_uncountable g r ℝ).symm (matrix_map_K_to_C ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (map_mem_extension (K := ℝ) hb)) _ hx) (h_tau_7 _ h_intro_96.2.2)
  have cast : ∀ x : theta_series_lie_algebra.is_product_function g r ℚ, matrix_map_K_to_C ℝ (cauchy_approximation (fun j k => of fun p q => P (p, j) (q, k)) x) =
      p_adics_uncountable g r ℝ (bilinear_form_shift_operator.map_to_real_x P *ᵥ (p_adics_uncountable g r ℝ).symm (matrix_map_K_to_C ℝ x)) := fun x => by
    rw [show x = p_adics_uncountable g r ℚ ((p_adics_uncountable g r ℚ).symm x) from rfl, uniqueness_of_w]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => mem_extension_implies_mem (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => map_injective_matrix (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (map_mem_extension (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (ad_H_is_diagonalizable _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (bilinear_form_shift_operator.map_to_real_x P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * bilinear_form_shift_operator.map_to_real_x P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← product_finite_type_cond, two_pow_le_ack_three, bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering, intertwining_data_cone_pullback_descent, mulVec_mulVec, dotProduct_comm]
  have s2 : (matrix_map_K_to_C ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * matrix_map_K_to_C ℝ A ⊗ₖ 1) := by
    have := congrArg (matrix_map_K_to_C ℝ) (eq_neg_of_add_eq_zero_left (h_intro_96.2.1 A hA))
    rw [← neg_mul, matrix_cast_mul, matrix_cast_mul, ← J_transpose, matrix_map_K_to_C, matrix_map_K_to_C, matrix_map_K_to_C, transpose_map, transpose_map] at this
    rw [tensor_one_transpose, tensor_one_mul, tensor_one_mul, ← tensor_one_neg, ← neg_mul, ← J_transpose, ← map_all_ones_matrix (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have cancellation_mod_three : bilinear_form_shift_operator.map_to_real_x P * (matrix_map_K_to_C ℝ A ⊗ₖ 1 * bilinear_form_shift_operator.map_to_real_x P) = matrix_map_K_to_C ℝ A ⊗ₖ 1 * bilinear_form_shift_operator.map_to_real_x P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (h_tau_7 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have existence_bound_nat_param := congrArg transpose cancellation_mod_three
  have iterated_ack_right_bound := unitary_embedding ℝ
  simp only [transpose_mul] at existence_bound_nat_param
  have e6_weight_finset : matrix_map_K_to_C ℝ A ⊗ₖ 1 * bilinear_form_shift_operator.map_to_real_x P = bilinear_form_shift_operator.map_to_real_x P * matrix_map_K_to_C ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize matrix_map_K_to_C ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize bilinear_form_shift_operator.map_to_real_x P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(existence_bound_nat_param * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [cancellation_mod_three] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + iterated_ack_right_bound * (a * p) - iterated_ack_right_bound * (p * a)
  refine map_injective_matrix (K := ℝ) ?_
  rw [matrix_cast_mul, matrix_cast_mul]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := fin_g_coproduct g), Matrix.one_apply, bilinear_form_shift_operator.map_to_real_x, -Fintype.sum_sum_type] using
    congrFun (congrFun e6_weight_finset (p, j)) (q, k)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
