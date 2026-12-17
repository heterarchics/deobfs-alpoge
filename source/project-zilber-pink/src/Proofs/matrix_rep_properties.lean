import Proofs.vandermonde_matrix_algebra
import Proofs.block_matrix_projections
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework Ext)
open theta_series_lie_algebra.pade_approximation_main (bounded_rational_matrix_lie_algebra_height_and_submodule conditional_vector_map matrix_linear_equiv_pi bound_composed int_to_complex_vec bezout_coprime_data derivation_frame_existence)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [CommRing R] (A B : matrix_over g R) (M : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) R)
theorem block_mul : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (A * B) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) A * extract_witness_from_existential_bounded_field_degree_framework (Fin r) B := blockDiagonal_mul (fun _ => A) fun _ => B
theorem to_matrix_transpose : (extract_witness_from_existential_bounded_field_degree_framework (Fin r) A)ᵀ = extract_witness_from_existential_bounded_field_degree_framework (Fin r) Aᵀ := blockDiagonal_transpose _
theorem to_matrix_one : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (1 : matrix_over g R) = 1 := blockDiagonal_one
theorem to_matrix_neg : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (-A) = -extract_witness_from_existential_bounded_field_degree_framework (Fin r) A := blockDiagonal_neg fun _ => A
theorem eval_matrix_map_simplify {S : Type} [CommRing S] (φ : R →+* S) : (extract_witness_from_existential_bounded_field_degree_framework (Fin r) A).map φ = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (A.map φ) :=
  blockDiagonal_map _ _ (map_zero φ)
theorem matrix_construction_mul_vec_eq_vec_mul (w : theta_series_lie_algebra.is_product_function g r R) : extract_witness_from_existential_bounded_field_degree_framework (Fin r) A *ᵥ orbit_embedding w = orbit_embedding (A * w) := by
  funext ⟨i, j⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, orbit_embedding, Matrix.mul_apply]
theorem matrix_construction_commutes_iff_entrywise : extract_witness_from_existential_bounded_field_degree_framework (Fin r) A * M = M * extract_witness_from_existential_bounded_field_degree_framework (Fin r) A ↔ ∀ p : Fin r × Fin r,
    A * M.submatrix (·, p.1) (·, p.2) = M.submatrix (·, p.1) (·, p.2) * A := by
  have e1 : ∀ i j i' j', (extract_witness_from_existential_bounded_field_degree_framework (Fin r) A * M) (i, j) (i', j') = (A * M.submatrix (·, j) (·, j')) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, Matrix.mul_apply]
  have e2 : ∀ i j i' j', (M * extract_witness_from_existential_bounded_field_degree_framework (Fin r) A) (i, j) (i', j') = (M.submatrix (·, j) (·, j') * A) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, Matrix.mul_apply]
  exact ⟨fun h p => Matrix.ext fun i i' => by rw [← e1, h, e2], fun h => Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => by
    rw [e1, e2, h (j, j')]⟩
end
theorem idempotent_real_matrix_trace_bound {κ : Type} [Fintype κ] [DecidableEq κ] {e : Matrix κ κ ℝ} (h : e * e = e) : e.trace ≤ Fintype.card κ := by
  have h1 : IsIdempotentElem (toLin' e) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, h]
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h1).trace, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact_mod_cast Submodule.finrank_le _

theorem diophantine_equiv_under_galois (choice_q_H_pi_bound : symplectic_action_axiom) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {D P} (h : trace_equality_condition (r := r) τ D P) (γ : multiplicative_submultiplicative g) :
    trace_equality_condition (multiplicative_action_instance γ.1 τ) D (extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ.1 * P * extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ⁻¹.1) := by
  have i_two_ge_one : ∀ γ : multiplicative_submultiplicative g, γ.1 * γ⁻¹.1 = 1 := fun γ => congrArg Subtype.val (mul_inv_cancel γ)
  have inv_gamma_mul_eq_one : extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ⁻¹.1 * extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ.1 = 1 := by
    rw [← block_mul, show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), to_matrix_one]
  have iterate_three_eq_compose : ∀ γ : multiplicative_submultiplicative g, (extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ.1)ᵀ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J _ ℤ) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J _ ℤ) * extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ⁻¹.1 := fun γ => by
    rw [to_matrix_transpose, ← block_mul, ← block_mul, ← mul_one (_ * J _ ℤ), ← i_two_ge_one γ, ← mul_assoc, SymplecticGroup.mem_iff'.1 γ.2]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc _ (_ * P), ← mul_assoc _ _ P, inv_gamma_mul_eq_one, one_mul, mul_assoc, ← mul_assoc P, h.2.1, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, iterate_three_eq_compose, ← mul_assoc Pᵀ, h.2.2.1, mul_assoc, ← mul_assoc, iterate_three_eq_compose, inv_inv]
    simp only [mul_assoc]
  · let φ := (Rat.castHom ℝ).comp (Int.castRingHom ℚ)
    have h4 : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex τ) * P.map φ = P.map φ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex τ) := h.2.2.2
    have iterate_four_eq_compose := congrArg (·.map φ) inv_gamma_mul_eq_one
    simp only [Matrix.map_mul, eval_matrix_map_simplify, Matrix.map_one _ (map_zero φ) (map_one φ)] at iterate_four_eq_compose
    show extract_witness_from_existential_bounded_field_degree_framework (Fin r) _ * (_ : Matrix _ _ ℤ).map φ = (_ : Matrix _ _ ℤ).map φ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) _
    rw [(choice_q_H_pi_bound g).1, (((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 γ).1).2 τ hτ).2.1, show toR (omega_is_good γ.1) = γ.1.map φ from rfl,
      inv_eq_right_inv (B := γ⁻¹.1.map φ) (by rw [← Matrix.map_mul, i_two_ge_one, Matrix.map_one _ (map_zero φ) (map_one φ)]),
      Matrix.map_mul, Matrix.map_mul, eval_matrix_map_simplify, eval_matrix_map_simplify, block_mul, block_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (extract_witness_from_existential_bounded_field_degree_framework _ (γ⁻¹.1.map φ)), ← mul_assoc (extract_witness_from_existential_bounded_field_degree_framework _ (γ⁻¹.1.map φ)), iterate_four_eq_compose, one_mul, one_mul, ← mul_assoc (extract_witness_from_existential_bounded_field_degree_framework _ (cast_to_complex τ)), h4,
      mul_assoc]

theorem uniform_polynomial_bound_on_diophantine_solutions (fr : gaussian_sum_period_domain.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) : ∃ f, pade_approximation_main.Poly f ∧ ∀ τ : triplet_structure g, hermite_reduction_conditions c₀ τ →
    ∀ D P, trace_equality_condition (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', hc', existence_bound_nat_param⟩ := fr.alg_dep_matroid_closure g c₀ c0
  have hc := lt_min hc' one_pos
  obtain ⟨C, iterated_ack_right_bound⟩ := fr.ring_hom_row_transfer_2 (fin_g_coproduct g × Fin r) _ (pow_pos hc 2)
  refine ⟨_, (pade_approximation_main.Poly.const ⌈C⌉₊).mul ((pade_approximation_main.Poly.identity_is_polynomial_growth.mul (pade_approximation_main.Poly.identity_is_polynomial_growth.mul (.const (Fintype.card (fin_g_coproduct g × Fin r))))).add (.const 1)),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.det_diophantine _ (Fin r) _ _ _ hc ((fr.det_diophantine _ (Fin r) _ _ _ hc' (existence_bound_nat_param τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (neg_j_times_tau τ) (1 : Matrix (Fin r) (Fin r) ℝ) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ) from kronecker_one _] at w
  have u : IsUnit (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ)).det := isUnit_det_of_right_inverse (B := extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ)⁻¹) (by
    rw [← block_mul, mul_nonsing_inv _ (by rw [((fr.complexification_tensor_lift_2 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), to_matrix_one])
  have tm : ∀ A B : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (A * B) = int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg int_matrix_to_real_matrix_quadratic_form_bounds h.2.1
  have h3 := congrArg int_matrix_to_real_matrix_quadratic_form_bounds h.2.2.1
  have h4 : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex τ) * bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat P) = bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat P) * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex τ) := h.2.2.2
  rw [show bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat P) = int_matrix_to_real_matrix_quadratic_form_bounds P by ext; simp [bilinear_form_shift_operator.map_to_real_x, bilinear_form_shift_operator.map_int_to_rat, int_matrix_to_real_matrix_quadratic_form_bounds]] at h4
  rw [tm, show int_matrix_to_real_matrix_quadratic_form_bounds ((D : ℤ) • P) = (D : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show int_matrix_to_real_matrix_quadratic_form_bounds (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℝ) from (eval_matrix_map_simplify _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show int_matrix_to_real_matrix_quadratic_form_bounds Pᵀ = (int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ from rfl] at h3
  have h5 : (int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (neg_j_times_tau τ) * int_matrix_to_real_matrix_quadratic_form_bounds P := by
    rw [neg_j_times_tau, to_matrix_neg, block_mul, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have zero_pos_def : (0 : ℝ) < D := by exact_mod_cast h.1
  have reduction_coordinate_height_dichotomy := idempotent_real_matrix_trace_bound (e := (D : ℝ)⁻¹ • int_matrix_to_real_matrix_quadratic_form_bounds P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ zero_pos_def.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ zero_pos_def] at reduction_coordinate_height_dichotomy
  have := iterated_ack_right_bound _ _ (D * (D * Fintype.card (fin_g_coproduct g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy zero_pos_def.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))

theorem prop_ext_implies_stabilizer_bound : ext_implies_stabilizer_conjugation_bound := by
  rintro ⟨fr, -⟩ g r
  obtain ⟨c₀, c0, red⟩ := fr.torus_shift_covering g
  obtain ⟨f, hf, H⟩ := uniform_polynomial_bound_on_diophantine_solutions fr g r c0
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, choice_cp_log_q_bound, -⟩ := fr.analytic_coord_subalg g
  obtain ⟨f', hf', H'⟩ := pade_approximation_main.uniform_bound_for_intersection 𝔰.toSubmodule
  have k := pade_approximation_main.Poly.const (Fintype.card (fin_g_coproduct g))
  obtain ⟨e, he⟩ := (hf'.comp ((k.mul ((pade_approximation_main.Poly.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((pade_approximation_main.bound_composed_is_poly (fin_g_coproduct g × Fin r)).comp (hf.add (pade_approximation_main.Poly.identity_is_polynomial_growth.mul (.const 1))))
  refine ⟨e, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := diophantine_equiv_under_galois fr.hL2 hτ h γ
  have matrix_int_cast : ∀ A B : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ, bilinear_form_shift_operator.map_int_to_rat (A * B) = bilinear_form_shift_operator.map_int_to_rat A * bilinear_form_shift_operator.map_int_to_rat B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have map_to_V : ∀ A : matrix_over g ℤ, bilinear_form_shift_operator.map_int_to_rat (extract_witness_from_existential_bounded_field_degree_framework (Fin r) A) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good A) := fun A => eval_matrix_map_simplify A (Int.castRingHom ℚ)
  have i_two_ge_one : extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good γ⁻¹.1) * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good γ.1) = 1 := by
    rw [← block_mul, ← pade_approximation_main.norm_inv_unit, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), to_matrix_one]
  have inv_gamma_mul_eq_one : ∀ w, symplectic_structure D (extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ.1 * P * extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ⁻¹.1) (omega_is_good γ.1 * w) ↔ symplectic_structure D P w := fun w => by
    rw [symplectic_structure, symplectic_structure, ← matrix_construction_mul_vec_eq_vec_mul, mulVec_mulVec, matrix_int_cast, matrix_int_cast, map_to_V, map_to_V, mul_assoc, i_two_ge_one, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (omega_is_good γ⁻¹.1)), i_two_ge_one, one_mulVec] using this
  generalize extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ.1 * P * extract_witness_from_existential_bounded_field_degree_framework (Fin r) γ⁻¹.1 = P' at h' inv_gamma_mul_eq_one
  have ib : bounded_rational_matrix_lie_algebra_height_and_submodule (f D) (bilinear_form_shift_operator.map_int_to_rat P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, integer_matrix_one, total_scale⟩ := choice_cp_log_q_bound (Set.range fun p : Fin r × Fin r => (bilinear_form_shift_operator.map_int_to_rat P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at integer_matrix_one total_scale
  let ψ : theta_series_lie_algebra.is_product_function g r ℚ →ₗ[ℚ] (fin_g_coproduct g × Fin r → ℚ) := toLin' (bilinear_form_shift_operator.map_int_to_rat P' - (D : ℚ) • 1) ∘ₗ (matrix_linear_equiv_pi ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ symplectic_structure D P' w := fun w => by
    show (bilinear_form_shift_operator.map_int_to_rat P' - (D : ℚ) • 1) *ᵥ orbit_embedding w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, symplectic_structure]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    pade_approximation_main.bound_matrix_monotone (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : fin_g_coproduct g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((bilinear_form_shift_operator.map_int_to_rat P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((bilinear_form_shift_operator.map_int_to_rat P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (integer_matrix_one A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    pade_approximation_main.bound_matrix_monotone (pade_approximation_main.bounded_dual_implies_rational_submodule ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (inv_gamma_mul_eq_one w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(total_scale _).2 ((matrix_construction_commutes_iff_entrywise _ (bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat P'))).1 h'.2.2.2), (s2 _).2 ((fr.complexification_tensor_lift_2 g).1 _ hγ.1).2.1⟩
  · rw [symplectic_structure, ← matrix_construction_mul_vec_eq_vec_mul, mulVec_mulVec, ← (matrix_construction_commutes_iff_entrywise _ _).2 ((integer_matrix_one a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact pade_approximation_main.bounded_integer_lift_iff_entrywise.2 fun i j => pade_approximation_main.bounded_integer_lift_iff_entrywise.1 (((pade_approximation_main.bounded_integer_lift_single i j).mul (ib.sub' (·, p.1) (·, p.2))).sub_2
      ((ib.sub' (·, p.1) (·, p.2)).mul (pade_approximation_main.bounded_integer_lift_single i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine pade_approximation_main.bounded_integer_lift_iff_entrywise.2 fun i j => (pade_approximation_main.bounded_integer_lift_iff_entrywise.1 (ib.sub_2 (pade_approximation_main.bounded_integer_lift_one.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((bilinear_form_shift_operator.map_int_to_rat P' - (D : ℚ) • 1) *ᵥ orbit_embedding (single i j 1)) p
    rw [show orbit_embedding (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [orbit_embedding, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff

end theta_series_lie_algebra.derivation_eval_structure
