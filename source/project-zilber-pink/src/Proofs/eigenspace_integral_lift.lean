import Proofs.matrix_eigenvalue_integrality
import Proofs.nilpotent_exponential_lattice
import Proofs.galois_descent_valuation_6
import Proofs.galois_descent_embeddings
import Proofs.cayley_diagonalization_lie
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.H
open Polynomial Finset Matrix data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L

theorem of_lb_and : symplectic_structure := fun _ h => IntermediateField.mem_bot.1 (expressible_by_small_shifted_circuit.galois_descent ⊥ fun σ _ => h σ)
variable {n : ℕ} {L : structure_alt_jac n} {S : Finset ℂ} {P : ℚ[X]}
theorem ad_commutes_with_algebra_map (K : Type) [Field K] [CharZero K] (x : vec_2 n ℚ) : mod_p_ring_hom K (ad L ℚ x) = ad L K (algebraMap ℚ K ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, Rat.smul_def]
theorem matrix_entry_is_integral (A : sq_matrix n ℤ) : IsIntegral ℤ (frobenius_lift_framework.map_int_to_rat A) :=
  map_isIntegral_int (Int.castRingHom ℚ).mapMatrix (Algebra.IsIntegral.isIntegral A)
theorem bounded_of_succ {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] {x r : K} (h : aeval (algebraMap K ℂ x) P = algebraMap K ℂ r) :
    aeval x P = r := (algebraMap K ℂ).injective ((aeval_algebraMap_apply ℂ x P).symm.trans h)
theorem of_commute_condition {t : vec_2 n ℚ} (h : splits_at_roots S (ad L ℚ t)) (m : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → aeval (a + b) P = aeval a P * aeval b P) :
    parabolic_automorphism_structure L (aeval (ad L ℚ t) P) := fun x => matrix_algebra_base_change_injective (K := ℂ) (by
  have E := fun {v b} e => aeval_eigenvector_rat (K := ℂ) (A := ad L ℚ t) (v := v) (b := b) e P
  rw [map_mul, map_mul, ad_commutes_with_algebra_map ℂ x, ad_commutes_with_algebra_map ℂ (_ *ᵥ x), ← matrix_mul_commutes_with_complexification_matrix_eigenvalue_integrality]
  generalize mod_p_ring_hom ℂ (aeval (ad L ℚ t) P) = g at E
  refine h.ext (f := LinearMap.mulLeft ℂ g ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℂ) (f' := LinearMap.mulRight ℂ g ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℂ ∘ₗ toLin' g) (fun a admissible_from_relation u exists_derivative_operator => ?_) _
  refine Matrix.ext_of_mulVec_single fun i => h.ext (f := toLin' (g * ad L ℂ u)) (f' := toLin' (ad L ℂ (g *ᵥ u) * g))
    (fun b graded_alg_hom_iterated v ev => ?_) _
  have e : mod_p_ring_hom ℂ (ad L ℚ t) *ᵥ ad L ℂ u *ᵥ v = (a + b) • ad L ℂ u *ᵥ v := by
    rw [ad_commutes_with_algebra_map] at exists_derivative_operator ev ⊢
    rw [twisted_discriminant, exists_derivative_operator, ev, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, add_smul]
  rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, E e, E exists_derivative_operator, E ev, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul]
  by_cases z : ad L ℂ u *ᵥ v = 0
  · rw [z, smul_zero, smul_zero]
  · rw [m a admissible_from_relation b graded_alg_hom_iterated (h.lift_zero_mem e z)])
theorem minpoly_separable_from_orthogonality {y : vec_2 n ℝ} (h : y ∈ special_mu_set L) {t : vec_2 n ℚ} (e : ad L ℝ y *ᵥ int_to_rat_coe t = 0) : (minpoly ℚ (ad L ℚ t)).Separable := by
  refine minpoly_separable_from_posdef_intertwining (posDef_simultaneous_diagonalization_lie h) ?_ (Commute.refl _).neg_right
  have c := ad_antisymmetry_lie_algebra_adjoint_properties (L := L) y (int_to_rat_coe t)
  rw [e, ad_zero_simultaneous_diagonalization_lie] at c
  rw [show mod_p_ring_hom ℝ (ad L ℚ t) = ad L ℝ (int_to_rat_coe t) from ad_commutes_with_algebra_map ℝ t, neg_j_times_tau, mul_neg, ← mul_assoc, ad_transpose_anti_commute, left_mult_conjugation, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (transpose_relation L ℝ * (ad L ℝ y * c + c * ad L ℝ y))

theorem scaled_length (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : bounded_theta_existence_p_adic_valuation_galois_2 := fun D => by
  classical
  obtain ⟨c, hc⟩ := index_type_constructor of_lb_and (D.n + 1)
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs).bddAbove
  refine ⟨(C + 1 + 1) * (2 * (D.n + 1) * (D.n + 1) + c), fun y hy t B hB e => ?_⟩
  have eT : ad D.L ℚ (cast_vec_int_to_rat t) = frobenius_lift_framework.map_int_to_rat (ad D.L ℤ t) := by
    ext; simp only [ad, frobenius_lift_framework.map_int_to_rat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [cast_vec_int_to_rat]
  have eval_mv_poly_map : mod_p_ring_hom ℝ (ad D.L ℚ (cast_vec_int_to_rat t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show mod_p_ring_hom ℝ (ad D.L ℚ (cast_vec_int_to_rat t)) = ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat t)) from ad_commutes_with_algebra_map ℝ _, ad_antisymmetric_simultaneous_diagonalization_lie, e, neg_zero, zero_smul]
  have h := (complex_roots_split_minpoly (minpoly_separable_from_orthogonality (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : good_tuple_structure_polynomial_representation_and_determinant_solvers (insert 0 (exists_root_at_places (ad D.L ℚ (cast_vec_int_to_rat t)))) := fun σ b => by rw [mem_insert, mem_insert, complex_roots_finite σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (complex_roots_card_le_dim (A := ad D.L ℚ (cast_vec_int_to_rat t))))
  have z := mem_insert_self 0 (exists_root_at_places (ad D.L ℚ (cast_vec_int_to_rat t)))
  have hS : ∀ b ∈ insert 0 (exists_root_at_places (ad D.L ℚ (cast_vec_int_to_rat t))), inductive_closure_under_ad b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := root_gives_eigenvector m
    refine ⟨factorial_scalar_matrix_integral (eT ▸ matrix_entry_is_integral _) ev v0, eigenvalue_norm_le_one (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC ⟨i, rfl⟩)))
    rw [sum_mul, Nat.cast_sum, ad_commutes_with_algebra_map]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [cast_vec_int_to_rat, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (exists_root_at_places (ad D.L ℚ (cast_vec_int_to_rat t))) = S at h st cd z hS
  obtain ⟨F, W, vanishing_propagation, transform_submonoid, solve_linear_system, zmod_two, uniform_scaling_bound, surjectivity_from_section⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den of_lb_and st (R := C * B) cd one_pos (fun i j => by simpa [eT, frobenius_lift_framework.map_int_to_rat] using integer_is_integral_matrix_eigenvalue_integrality _) (by simpa using hS)
  have ackermann_13 : F 0 = 1 := mul_left_cancel₀ (zmod_two 0).1 (by rw [← uniform_scaling_bound 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := lagrange_interp_poly of_lb_and st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => solve_linear_system σ b
  obtain ⟨Q, hQ⟩ := lagrange_interp_poly of_lb_and st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, solve_linear_system]
  simp only [id] at hP hQ
  have i_two_ge_one : aeval (ad D.L ℚ (cast_vec_int_to_rat t)) Q * aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (zmod_two b).1]).trans (map_one _))
  have inv_gamma_mul_eq_one := mul_eq_one_comm.1 i_two_ge_one
  have hm := of_commute_condition h fun a admissible_from_relation b graded_alg_hom_iterated m => by rw [hP a admissible_from_relation, hP b graded_alg_hom_iterated, hP _ m, uniform_scaling_bound a admissible_from_relation b graded_alg_hom_iterated m]
  have successor_x : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → map_to_real_x (aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P) *ᵥ y = y := fun P h =>
    (aeval_eigenvector_rat eval_mv_poly_map P).trans (by rw [bounded_of_succ (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have indicator_vec : ∀ P : ℚ[X], (∀ b ∈ S, inductive_closure_under_ad (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, aeval_eigenvector_rat e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 vanishing_propagation, (property_N D y hy _ hm (det_ne_zero_of_left_inverse i_two_ge_one) (successor_x P ((hP 0 z).trans ackermann_13))).1.2.2, _,
    (property_N D y hy _ (hm.action_preserves_membership inv_gamma_mul_eq_one) (det_ne_zero_of_left_inverse inv_gamma_mul_eq_one) (successor_x Q (by rw [hQ 0 z, ackermann_13, inv_one]))).1.2.2, i_two_ge_one, inv_gamma_mul_eq_one, fun i j =>
    ⟨indicator_vec P (fun b m => hP b m ▸ (zmod_two b).2.1) i j, indicator_vec Q (fun b m => hQ b m ▸ (zmod_two b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl transform_submonoid).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (power_ge_self _ B))
  obtain ⟨G, hG⟩ := lagrange_interp_poly of_lb_and st (F := id) (surjectivity_from_section m m0) (fun σ b _ => by rw [map_pow, solve_linear_system]) fun _ _ _ => rfl
  have gb_result : aeval (aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P ^ m) G = ad D.L ℚ (cast_vec_int_to_rat t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b graded_alg_hom_iterated => by rw [← aeval_algHom_apply, map_pow, hP b graded_alg_hom_iterated, aeval_X]; exact hG b graded_alg_hom_iterated).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem gb_result.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← gb_result, aeval_eigenvector_matrix_eigenvalue_integrality (e.trans (one_smul ℚ a).symm), bounded_of_succ (r := 0) (by simpa [ackermann_13] using hG 0 z), zero_smul]
  · rw [← map_pow, aeval_eigenvector_matrix_eigenvalue_integrality (e.trans (zero_smul ℚ a).symm), bounded_of_succ (r := 1) (by simp [hP 0 z, ackermann_13]), one_smul]

theorem den (sp : expressible_by_small_shifted_circuit.uniqueness_via_bilinear_form) (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : nullstellensatz_closure := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' max_bound_bounded_arithmetic_instances_3_2 h₀ h ⟨triangular_action_conditions, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, is_toroidal_homomorphism D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ exists_root_at_places δ, ‖b‖ = 1 := fun δ h =>
    have := property_N D x max_bound_bounded_arithmetic_instances_3_2.1.1 δ h.1.1 h.2.1 ((real_span_le_iff (W := LinearMap.eqLocus (toLin' (map_to_real_x δ)) LinearMap.id)).2
      (fun a m => (coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (h.2.2 a m))) max_bound_bounded_arithmetic_instances_3_2.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨hom_zero_case _, mem_complex_roots_iff_minpoly_root.1 m⟩)⟩
  have submatrix_2 : ∀ {g : sq_matrix D.n ℚ} {v : vec_2 D.n ℂ} {b : ℂ} (N : ℕ), mod_p_ring_hom ℂ g *ᵥ v = b • v → mod_p_ring_hom ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, choice_q_H_pi_bound⟩ := tensor_balance_indicator_extended s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun height_bound_implications i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (complex_roots_split_minpoly s).den of_lb_and complex_roots_finite (R := N) complex_roots_card_le_dim triangular_action_conditions (fun i j => by
    have := congrArg (fun B : sq_matrix D.n ℚ => (B i j : ℂ)) hA
    simp only [frobenius_lift_framework.map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ integer_is_integral_matrix_eigenvalue_integrality _) fun b m => by
      obtain ⟨v, v0, e⟩ := root_gives_eigenvector m
      exact ⟨factorial_scalar_matrix_integral (hA ▸ matrix_entry_is_integral A) (submatrix_2 N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x max_bound_bounded_arithmetic_instances_3_2
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ exists_root_at_places δ₀, ∃ a : ℂ, inductive_closure_under_ad (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, mod_p_ring_hom ℂ δ₀ *ᵥ v = b • v → mod_p_ring_hom ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := choice_q_H_pi_bound δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := root_gives_eigenvector m
    exact ⟨r, factorial_scalar_matrix_integral i (submatrix_2 N' (hr v e)) v0, (a δ h).2 r ((complex_roots_split_minpoly (a δ h).1).lift_zero_mem (hr v e) v0), hr⟩
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => submatrix_2 N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => submatrix_2 N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 height_bound_implications, h.2.1, of Z, of Z', Matrix.ext fun i j => (one_point_weighted_sum_probabilistic_independence_bounds i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.H
