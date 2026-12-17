import Proofs.reflection_map_cartan

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.quaternion_lie_algebra_lift
open Matrix Complex matrix_quadratic_form_bounds
open automorphic_forms.sl2_triple_structure_analytic_structural_axioms (bilinear_deriv_lift span_membership_set map_submodule_by_linear preserves_Q_and_set)
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
namespace N

def trace_of_triple_product (X Y Z : matrix_over g ℝ) : ℝ := (X * Y * X * Z).trace
theorem trace_triple_product_bilinear_expansion (X Y Z : matrix_over g ℝ) : trace_of_triple_product X (Y + Z) (Y + Z) = trace_of_triple_product X Y Y + 2 * trace_of_triple_product X Z Y + trace_of_triple_product X Z Z := by
  have : (X * Y * X * Z).trace = (X * Z * X * Y).trace := by
    rw [mul_assoc (X * Y), trace_mul_comm, ← mul_assoc]
  simp only [trace_of_triple_product, mul_add, add_mul, trace_add, this]
  ring
theorem property_closed_under_add {Y Z : matrix_over g ℝ} (a : anti_commutes_with_J Y) (b : anti_commutes_with_J Z) (t : ℝ) : anti_commutes_with_J (Y + t • Z) := by
  unfold anti_commutes_with_J at *
  rw [transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add, a, b,
    smul_zero, add_zero]
section
variable (l1 : inverse_sq_list) {τ : triplet_structure g} (h : τ ∈ symm_implies g) {Y Z : matrix_over g ℝ} (a : anti_commutes_with_J Y)
include l1 h a
theorem ring_equiv_agree_on_adjoin : (neg_j_times_tau τ)⁻¹ * Yᵀ * neg_j_times_tau τ = cast_to_complex τ * Y * cast_to_complex τ := by
  have s := ((l1 g).1 τ h).1
  rw [show (neg_j_times_tau τ)⁻¹ = -(cast_to_complex τ * J _ ℝ) from inv_eq_right_inv (by
    rw [neg_j_times_tau, neg_mul_neg, mul_assoc, ← mul_assoc (cast_to_complex τ), s, neg_one_mul, mul_neg, J_squared, neg_neg]), neg_j_times_tau]
  unfold anti_commutes_with_J at a
  linear_combination (norm := noncomm_ring) cast_to_complex τ * J (Fin g) ℝ * a * cast_to_complex τ - cast_to_complex τ * J_squared (Fin g) ℝ * Y * cast_to_complex τ
theorem trace_conjugation_equals_trace_form : (Yᵀ * neg_j_times_tau τ * Y * (neg_j_times_tau τ)⁻¹).trace = trace_of_triple_product (cast_to_complex τ) Y Y := by
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, ring_equiv_agree_on_adjoin l1 h a, trace_of_triple_product]
theorem trace_form_positive (n : Y ≠ 0) : 0 < trace_of_triple_product (cast_to_complex τ) Y Y := by
  have p := ((l1 g).1 τ h).2.2.1
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := Y.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_conjugation_equals_trace_form l1 h a] at this
theorem quadratic_form_nonneg_trace_quadratic_form_lattice : 0 ≤ trace_of_triple_product (cast_to_complex τ) Y Y := by
  obtain rfl | n := eq_or_ne Y 0
  exacts [by simp [trace_of_triple_product], (trace_form_positive l1 h a n).le]
theorem iterate_subset_prev (b : anti_commutes_with_J Z) : 2 * |(Z * Y).trace| ≤ trace_of_triple_product (cast_to_complex τ) Y Y + trace_of_triple_product (cast_to_complex τ) Z Z := by
  obtain ⟨s, c, -⟩ := (l1 g).1 τ h
  have k : anti_commutes_with_J (cast_to_complex τ * Z * cast_to_complex τ) := by
    unfold anti_commutes_with_J at *
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (cast_to_complex τ)ᵀ * Zᵀ * c - (cast_to_complex τ)ᵀ * b * cast_to_complex τ + c * Z * cast_to_complex τ
  have e : cast_to_complex τ * (cast_to_complex τ * Z * cast_to_complex τ) * cast_to_complex τ = Z := by
    linear_combination (norm := noncomm_ring) s * Z * cast_to_complex τ * cast_to_complex τ - Z * s
  have p := fun t => quadratic_form_nonneg_trace_quadratic_form_lattice l1 h (property_closed_under_add a k t)
  simp only [trace_triple_product_bilinear_expansion] at p
  simp only [trace_of_triple_product, mul_smul_comm, smul_mul_assoc, e, trace_smul, smul_eq_mul, trace_mul_comm Z (_ * _)] at p ⊢
  rcases abs_cases (Z * Y).trace with x | x <;> linarith [p 1, p (-1)]
end

def int_to_real_matrix_map : matrix_over g ℤ →+* matrix_over g ℝ := (Int.castRingHom ℝ).mapMatrix
theorem integer_vector_coeq_real (A : matrix_over g ℤ) : toR (omega_is_good A) = int_to_real_matrix_map A := by ext; simp [toR, omega_is_good, int_to_real_matrix_map]
theorem unit_inverse_product_is_one (δ : multiplicative_submultiplicative g) : int_to_real_matrix_map δ⁻¹.1 * int_to_real_matrix_map δ.1 = 1 := by
  rw [← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact map_one _
def ad (δ : multiplicative_submultiplicative g) : matrix_over g ℝ →ₐ[ℝ] matrix_over g ℝ :=
  .ofLinearMap (.mulRight ℝ (int_to_real_matrix_map δ⁻¹.1) ∘ₗ .mulLeft ℝ (int_to_real_matrix_map δ.1))
    ((congrArg (· * _) (mul_one _)).trans (mul_eq_one_comm.1 (unit_inverse_product_is_one δ))) fun A B => (quaternion_lie_algebra_lift.D.sandwich_mul_distrib (unit_inverse_product_is_one δ) A B).symm
theorem ad_map_apply (δ : multiplicative_submultiplicative g) (Y : matrix_over g ℝ) : ad δ Y = int_to_real_matrix_map δ.1 * Y * int_to_real_matrix_map δ⁻¹.1 := rfl
theorem ad_trace_invariant (δ : multiplicative_submultiplicative g) (Y : matrix_over g ℝ) : (ad δ Y).trace = Y.trace := by
  rw [ad_map_apply, trace_mul_comm, ← mul_assoc, unit_inverse_product_is_one, one_mul]
theorem quadratic_form_ad_invariant (δ : multiplicative_submultiplicative g) (X Y Z : matrix_over g ℝ) : trace_of_triple_product (ad δ X) (ad δ Y) (ad δ Z) = trace_of_triple_product X Y Z := by
  simp only [trace_of_triple_product, ← map_mul, ad_trace_invariant]
theorem ad_preserves_lattice (δ : multiplicative_submultiplicative g) {Y : matrix_over g ℝ} (a : anti_commutes_with_J Y) : anti_commutes_with_J (ad δ Y) := by
  have s := congrArg int_to_real_matrix_map (SymplecticGroup.mem_iff'.1 δ.2)
  rw [map_mul, map_mul, show int_to_real_matrix_map (J (Fin g) ℤ) = J (Fin g) ℝ from map_J _ _, show int_to_real_matrix_map δ.1ᵀ = (int_to_real_matrix_map δ.1)ᵀ from rfl] at s
  have i := mul_eq_one_comm.1 (unit_inverse_product_is_one δ)
  have j := congrArg transpose i
  unfold anti_commutes_with_J at *
  rw [transpose_mul, transpose_one] at j
  rw [ad_map_apply, transpose_mul, transpose_mul]
  generalize int_to_real_matrix_map δ⁻¹.1 = b at *
  generalize int_to_real_matrix_map δ.1 = r at *
  linear_combination (norm := noncomm_ring) bᵀ * a * b + bᵀ * Yᵀ * s * b + bᵀ * s * Y * b
    - bᵀ * Yᵀ * rᵀ * J (Fin g) ℝ * i - j * J (Fin g) ℝ * r * Y * b
theorem complex_lift_adjoint_compat (choice_q_H_pi_bound : symplectic_action_axiom) (δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : cast_to_complex (multiplicative_action_instance δ.1 τ) = ad δ (cast_to_complex τ) := by
  rw [(choice_q_H_pi_bound g).1, (((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 δ).1).2 τ h).2.1, integer_vector_coeq_real, inv_eq_left_inv (unit_inverse_product_is_one δ), ad_map_apply]
variable (K : quaternion_structure Q g)
theorem rational_matrix_denominator_bound : ∃ (D : ℕ) (C : Fin m → matrix_over g ℤ), 0 < D ∧ ∀ i, int_to_real_matrix_map (C i) = (D : ℝ) • K.matrix_map_subtype ℝ (Pi.single i 1) := by
  let q := fun p : Fin m × fin_g_coproduct g × fin_g_coproduct g => K.c p.1 p.2.1 p.2.2
  choose k hk using fun p => Finset.dvd_prod_of_mem (fun p => (q p).den) (Finset.mem_univ p)
  refine ⟨_, fun i => .of fun a b => k (i, a, b) * (q (i, a, b)).num,
    Finset.prod_pos fun p (_ : p ∈ Finset.univ) => (q p).den_pos, fun i => Matrix.ext fun a b => ?_⟩
  rw [hk (i, a, b), quaternion_structure.matrix_map_subtype, Fintype.linearCombination_apply_single, one_smul]
  change ((_ * _ : ℤ) : ℝ) = _ * (q (i, a, b) : ℝ)
  rw [Int.cast_mul, ← Rat.cast_intCast (q _).num, ← Rat.mul_den_eq_num]
  push_cast; ring
theorem lift_conjugation_transfer (δ : multiplicative_submultiplicative g) (h : neighborhood_structure m ℤ) (e : ∀ v, ad δ (K.matrix_map_subtype ℝ v) = K.matrix_map_subtype ℝ (imag_det_def ℝ h *ᵥ v)) : K.Lift (omega_is_good δ.1) h 1 := fun v => by
  have c : ∀ v, toR (K.matrix_map_subtype ℚ v) = K.matrix_map_subtype ℝ fun i => v i := fun v => Matrix.ext fun _ _ => by
    simp [toR, quaternion_structure.matrix_map_subtype, Fintype.linearCombination_apply, Matrix.sum_apply]
  have t : ∀ A B : matrix_over g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) ?_
  change toR _ = toR _
  rw [one_smul, t, t, c, c, integer_vector_coeq_real, show (fun i => ((imag_det_def ℚ h *ᵥ v) i : ℝ)) = imag_det_def ℝ h *ᵥ fun i => v i from
    funext fun i => by simp [imag_det_def, mulVec, dotProduct], ← e, ad_map_apply, mul_assoc, unit_inverse_product_is_one, mul_one]
end N
open N

theorem bounded_of_succ (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (alg : master_axioms) (affine_transform : klz_full_conditions) : congruence_lift_existence := by
  intro m g Q K N triangular_action_conditions z hz
  obtain ⟨-, q0, al, -⟩ := alg m g Q K
  obtain ⟨p1, p2, -⟩ := affine_transform m g Q K
  have sp := fun v => ((al ℝ).2.1 v).1
  have tr := fun v w => (((al ℝ).2.1 v).2 w).2.1
  have coefficient_true_branch : ∀ z ∈ K.transcendence_setup_transcendence_approximation_main, ∀ v, ∃ w, cast_to_complex (K.global_lift_condition z) * K.matrix_map_subtype ℝ v * cast_to_complex (K.global_lift_condition z) = K.matrix_map_subtype ℝ w := fun z h v =>
    let ⟨_, _, _, _, e⟩ := (p1 z h.1).2.2.2
    ⟨_, by rw [(p2 z h).2.1, e, ← map_neg]⟩
  clear al p1 alg affine_transform
  obtain ⟨D, C, zero_pos_def, hC⟩ := rational_matrix_denominator_bound K
  obtain ⟨N₂, hN⟩ := exists_nat_gt (∑ i, trace_of_triple_product (cast_to_complex (K.global_lift_condition z)) (K.matrix_map_subtype ℝ (Pi.single i 1)) (K.matrix_map_subtype ℝ (Pi.single i 1)))
  have g_at_base := K.pos
  refine ⟨2 * g * D ^ 2 * Q.det.natAbs ^ 2 * (N * (N₂ + 1)), by positivity, fun δ c ⟨z', hz', int_weight_to_lie⟩ => ?_⟩
  choose X hX using c
  have teichmuller_lift_zero_teichmuller_lift_aggregation : int_to_real_matrix_map δ.1 = 1 + (2 * g * D ^ 2 * Q.det ^ 2 * (N * (N₂ + 1)) : ℝ) • int_to_real_matrix_map (.of X) := by
    rw [← sub_eq_iff_eq_add', ← map_one int_to_real_matrix_map, ← map_sub]
    ext i j
    refine (congrArg (Int.cast : ℤ → ℝ) (hX i j)).trans ?_
    simp [int_to_real_matrix_map]
  obtain ⟨V, hV⟩ : ∃ V : neighborhood_structure m ℤ, ∀ i j, (Q * V) i j = -Q.det ^ 2 * (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace :=
    ⟨-Q.det • (Q.adjugate * .of fun i j => (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace), fun i j => by
      rw [Matrix.mul_smul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]
      simp only [Matrix.smul_apply, of_apply, smul_eq_mul]; ring⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + (N * (N₂ + 1) : ℤ) • V := ⟨_, rfl⟩
  let y := (ad δ).toLinearMap ∘ₗ K.matrix_map_subtype ℝ - K.matrix_map_subtype ℝ ∘ₗ (imag_det_def ℝ M).mulVecLin
  have hy : ∀ v, ad δ (K.matrix_map_subtype ℝ v) = y v + K.matrix_map_subtype ℝ (imag_det_def ℝ M *ᵥ v) := fun v => (sub_add_cancel _ _).symm
  clear_value y
  have witt_trunc_lift : ∀ v, anti_commutes_with_J (y v) := fun v => by simpa [hy] using property_closed_under_add (ad_preserves_lattice δ (sp v)) (sp (imag_det_def ℝ M *ᵥ v)) (-1)
  have h0 : ∀ i j, (K.matrix_map_subtype ℝ (Pi.single i 1) * y (Pi.single j 1)).trace = 0 := fun i j => by
    have a := congrArg (Int.castRingHom ℝ) (hV i j)
    rw [map_mul, AddMonoidHom.map_trace] at a
    change _ = _ * (int_to_real_matrix_map _).trace at a
    have b : ∀ Y, ad δ Y = Y + (int_to_real_matrix_map δ.1 * Y - Y * int_to_real_matrix_map δ.1) * int_to_real_matrix_map δ⁻¹.1 := fun Y => by
      rw [sub_mul, mul_assoc Y, mul_eq_one_comm.1 (unit_inverse_product_is_one δ), mul_one, add_sub_cancel, ad_map_apply]
    rw [eq_sub_of_add_eq (hy _).symm, b, teichmuller_lift_zero_teichmuller_lift_aggregation, add_mul 1, mul_add (K.matrix_map_subtype ℝ _) 1, one_mul, mul_one, add_sub_add_left_eq_sub,
      mul_sub, mul_add (K.matrix_map_subtype ℝ _), trace_sub, trace_add, tr, tr, mulVec_mulVec, ← quaternion_lie_algebra_lift.D.lift_mul_hom, hM, mul_add Q, mul_one, Matrix.mul_smul Q]
    simp only [map_mul, map_sub, hC, mul_smul_comm, smul_mul_assoc, ← smul_sub, trace_smul, smul_eq_mul, eq_intCast,
      imag_det_def, mulVec_single_one, single_one_dotProduct, col_apply, map_apply, Matrix.add_apply, Matrix.smul_apply] at a ⊢
    push_cast at a ⊢
    linear_combination 2 * g * (N * (N₂ + 1)) * a
  have h1 : ∀ w v, (K.matrix_map_subtype ℝ w * y v).trace = 0 := fun w v => by
    rw [pi_eq_sum_univ' v, map_sum, pi_eq_sum_univ' w, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, h0,
      smul_zero, Finset.sum_const_zero]
  have h2 : ∀ v w, (y v * y w).trace = -2 * g * v ⬝ᵥ imag_det_def ℝ (Q - Mᵀ * Q * M) *ᵥ w := fun v w => by
    have := ad_trace_invariant δ (K.matrix_map_subtype ℝ v * K.matrix_map_subtype ℝ w)
    rw [map_mul, hy, hy, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm _ (K.matrix_map_subtype ℝ _), h1,
      h1, tr, tr, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    rw [show imag_det_def ℝ (Q - Mᵀ * Q * M) = imag_det_def ℝ Q - imag_det_def ℝ (Mᵀ * Q * M) by ext; simp [imag_det_def], quaternion_lie_algebra_lift.D.lift_mul_hom, quaternion_lie_algebra_lift.D.lift_mul_hom, sub_mulVec,
      dotProduct_sub, show imag_det_def ℝ Mᵀ = (imag_det_def ℝ M)ᵀ from rfl]
    linarith
  have s := (p2 z hz).1
  have s' := (p2 z' hz').1
  have e' : cast_to_complex (K.global_lift_condition z') = ad δ (cast_to_complex (K.global_lift_condition z)) := int_weight_to_lie ▸ complex_lift_adjoint_compat choice_q_H_pi_bound δ s
  have h3 : ∀ w v, trace_of_triple_product (cast_to_complex (K.global_lift_condition z')) (K.matrix_map_subtype ℝ w) (y v) = 0 := fun w v =>
    (coefficient_true_branch z' hz' w).elim fun u e => by rw [trace_of_triple_product, e, h1]
  have h4 : ∀ i, trace_of_triple_product (cast_to_complex (K.global_lift_condition z')) (y (Pi.single i 1)) (y (Pi.single i 1)) < N₂ := fun i => by
    refine lt_of_le_of_lt ?_ ((Finset.single_le_sum (fun i _ => quadratic_form_nonneg_trace_quadratic_form_lattice l1 s (sp _)) (Finset.mem_univ i)).trans_lt hN)
    rw [← quadratic_form_ad_invariant δ (cast_to_complex (K.global_lift_condition z)), ← e', hy, trace_triple_product_bilinear_expansion, h3]
    linarith [quadratic_form_nonneg_trace_quadratic_form_lattice l1 s' (sp (imag_det_def ℝ M *ᵥ Pi.single i 1))]
  have h5 : Q - Mᵀ * Q * M = 0 := Matrix.ext fun i j => by
    refine Int.eq_zero_of_abs_lt_dvd (m := N₂ + 1) ⟨N * (-(Vᵀ * Q * M + Q * V)) i j, ?_⟩ ?_
    · rw [show Q - Mᵀ * Q * M = (N * (N₂ + 1) : ℤ) • -(Vᵀ * Q * M + Q * V) by
        nth_rewrite 1 [hM]
        rw [transpose_add, transpose_one, transpose_smul, add_mul, add_mul, one_mul]
        nth_rewrite 1 [hM]
        simp only [mul_add, mul_one, mul_smul_comm, smul_mul_assoc]
        module, Matrix.smul_apply, smul_eq_mul]
      ring
    · have := iterate_subset_prev l1 s' (witt_trunc_lift (Pi.single j 1)) (witt_trunc_lift (Pi.single i 1))
      rw [h2, mulVec_single_one, single_one_dotProduct, col_apply, imag_det_def, map_apply, abs_mul, abs_mul, abs_neg, abs_two,
        Nat.abs_cast] at this
      have g1 : (1 : ℝ) ≤ g := by exact_mod_cast g_at_base
      have : |(((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)| < N₂ + 1 := by
        nlinarith [h4 i, h4 j, abs_nonneg (((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)]
      exact_mod_cast this
  have reduction_coordinate_height_dichotomy := lift_conjugation_transfer K δ M fun v => by
    obtain ⟨u, e⟩ := coefficient_true_branch z hz v
    have a := congrArg (fun Y => (ad δ Y * y v).trace) e
    simp only [map_mul, ← e', hy, mul_add, add_mul, trace_add, h1, h2, h5] at a
    rw [hy, by_contra fun n : y v ≠ 0 => (trace_form_positive l1 s' (witt_trunc_lift v) n).ne' (by
      have b := h3 (imag_det_def ℝ M *ᵥ v) v
      rw [trace_of_triple_product] at b ⊢
      rw [b] at a
      simpa [imag_det_def] using a), zero_add]
  rw [sub_eq_zero] at h5
  have d := congrArg det h5
  rw [det_mul, det_mul, det_transpose, mul_right_comm, eq_comm, mul_eq_right₀ q0] at d
  obtain ⟨h, rfl⟩ := (isUnit_iff_isUnit_det M).2 (.of_mul_eq_one _ d)
  have t : ∀ δ : multiplicative_submultiplicative g, omega_is_good δ⁻¹.1 * omega_is_good δ.1 = 1 := fun δ => by
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨h, ⟨h5.symm, Set.Subset.antisymm ?_ fun w hw => ⟨map_submodule_by_linear h⁻¹ w, ((p2 w hw).2.2.2.2 δ⁻¹ h⁻¹
    (quaternion_lie_algebra_lift.D.lift_inv_x reduction_coordinate_height_dichotomy (one_mul 1) (mul_eq_one_comm.1 (t δ)) (t δ) h.mul_inv)).1, ?_⟩⟩, fun i j => ?_, reduction_coordinate_height_dichotomy⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ((p2 w hw).2.2.2.2 δ h reduction_coordinate_height_dichotomy).1
  · change imag_det_def ℂ _ *ᵥ imag_det_def ℂ _ *ᵥ w = w
    rw [mulVec_mulVec, ← quaternion_lie_algebra_lift.D.lift_mul_hom, h.mul_inv, quaternion_lie_algebra_lift.D.lift_one_hom, one_mulVec]
  · rw [hM, add_sub_cancel_left]
    exact (dvd_mul_right _ _).mul_right _

end automorphic_forms.quaternion_lie_algebra_lift
