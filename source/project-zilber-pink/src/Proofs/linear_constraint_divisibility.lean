import Proofs.orbit_growth_bounds
import Proofs.monotone_divisibility_bounds
import Proofs.integrality_galois_fixed_point

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace diophantine_approximation_bounds_7.E
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds automorphic_transfer_framework.ideal_saturation_main_theorems
open automorphic_transfer_framework.S hiding alternating_form_hyperbolic_basis hermitian_complex_structure invariance_under
open fast_growing_bounds_algebraic (A vanishing_ideal_cone_geometry fast_growing_structure iterate_99)
variable {s : Sc} {n m : ℕ} {D : theta_structure_torus_fourier_theta_series n} {L' : structure_alt_jac m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} {y : vec_2 n ℝ}

theorem vector_zero_from_linear_constraints (a : weight_split_data D L' α β) (h : is_admissible_sub D y) {d : vec_2 n ℚ} (d0 : d ∈ G D ℚ 0) (q : α *ᵥ d = 0)
    (k : (poly_p D ℚ - β * α)ᵀ *ᵥ transpose_relation D.L ℚ *ᵥ d = 0) : d = 0 := by
  have c : ∀ z ∈ G D ℚ 0, α *ᵥ z = 0 → bounded_of_le ℝ z ⬝ᵥ transpose_relation D.L ℝ *ᵥ bounded_of_le ℝ d = 0 := fun z p q => by
    have := congrArg (dotProduct z) k
    rw [dotProduct_mulVec, vecMul_transpose, sub_mulVec, ← mulVec_mulVec, q, (e_operators_on_grade_zero p).1, mulVec_zero, sub_zero] at this
    rw [← dL_coe_commute, map_rational_matrix_mulVec]
    simpa [dotProduct, automorphic_transfer_framework.bounded_of_le] using congrArg (Rat.cast : ℚ → ℝ) this
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (a.cast_vec_int_to_rat (d := bounded_of_le ℝ d) h (G_map_ring_hom (Rat.castHom ℝ) d0)
    ((map_rational_matrix_mulVec α d).trans (funext fun i => by simp [q])) (c D.w (w_is_grade_zero (R := ℚ)) (a.alpha_mul_w_zero (R := ℚ))) (c d d0 q)) i)
theorem exists_beta_prime_with_algebraic_property [u : bounded_by_s_class s D.L 0] [algebraic_element ℚ s D.w 0] [sc_reaches_class s m 0] [algebraic_element ℚ s α 0] [algebraic_element ℚ s β 20] (a : weight_split_data D L' α β) (h : is_admissible_sub D y) :
    ∃ β', algebraic_element ℚ s β' 50 ∧ weight_split_data D L' α β' ∧ ∀ x z, ad D.L ℚ (β' *ᵥ x) *ᵥ β' *ᵥ z = β' *ᵥ ad L' ℚ x *ᵥ z := by
  have := u.dim
  have cast_vec_int_to_rat := @vector_zero_from_linear_constraints _ _ _ _ _ _ _ a h
  have q_bracket_bound : α * (poly_p D ℚ - β * α) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, a.inv, Matrix.one_mul]; exact sub_eq_zero.2 (a.alpha_mul_projection_eq_alpha (R := ℚ))
  have pm_identity : poly_p D ℚ * (poly_p D ℚ - β * α) = poly_p D ℚ - β * α := by rw [mul_sub, ← Matrix.mul_assoc, a.index_three, is_idempotent]
  have ev_negation_identity : (poly_p D ℚ - β * α)ᵀ * (poly_p D ℚ - β * α)ᵀ = (poly_p D ℚ - β * α)ᵀ := by
    rw [← transpose_mul, sub_mul, pm_identity, Matrix.mul_assoc, q_bracket_bound, Matrix.mul_zero, sub_zero]
  have : algebraic_element ℚ s (poly_p D ℚ - β * α) 24 := ⟨cons_bit s _⟩
  generalize poly_p D ℚ - β * α = Q at *
  have q0 : ∀ v, Q *ᵥ v ∈ G D ℚ 0 ∧ α *ᵥ Q *ᵥ v = 0 := fun v =>
    ⟨by rw [← pm_identity, ← mulVec_mulVec]; exact zero_ring_subsingleton _, by rw [mulVec_mulVec, q_bracket_bound, zero_mulVec]⟩
  obtain ⟨N, _, four_arg_typed_product, d⟩ : ∃ N, algebraic_element ℚ s N 30 ∧ Qᵀ * transpose_relation D.L ℚ * Q = Qᵀ * N ∧ ∀ v, Q *ᵥ v = 0 → v ⬝ᵥ N *ᵥ v = v ⬝ᵥ v :=
    ⟨Qᵀ * transpose_relation D.L ℚ * Q + (1 - Qᵀ), ⟨cons_bit s _⟩, by linear_combination (norm := noncomm_ring) ev_negation_identity * (1 - transpose_relation D.L ℚ * Q), fun v e => by
      simp [add_mulVec, sub_mulVec, ← mulVec_mulVec, e, dotProduct_mulVec v Qᵀ, vecMul_transpose]⟩
  replace d : N * N⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun e => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine v0 (dotProduct_self_eq_zero.1 ((d v (cast_vec_int_to_rat (q0 v).1 (q0 v).2 ?_)).symm.trans (by rw [e, dotProduct_zero])))
    rw [mulVec_mulVec, mulVec_mulVec, four_arg_typed_product, ← mulVec_mulVec, e, mulVec_zero])
  have a' : weight_split_data D L' α ((1 - Q * N⁻¹ * Qᵀ * transpose_relation D.L ℚ) * β) := ⟨by simp [← Matrix.mul_assoc, Matrix.mul_sub, q_bracket_bound, a.inv],
    by simp [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, pm_identity, a.index_three], a.ker, a.hom⟩
  refine ⟨_, ⟨cons_bit s _⟩, a', fun x z => sub_eq_zero.1 (cast_vec_int_to_rat (sub_mem (ad_preserves_grading (j := 0) (k := 0) (a'.alpha_mul_u_in_grading_zero x) (a'.alpha_mul_u_in_grading_zero z)) (a'.alpha_mul_u_in_grading_zero _)) ?_ ?_)⟩
  · rw [← matrix_map_rat_cast_rat α, ← matrix_map_rat_cast_rat (_ * β), mulVec_sub, a'.alpha_adjoint_bilinear, a'.alpha_beta_projection_identity, a'.alpha_beta_projection_identity, a'.alpha_beta_projection_identity, sub_self]
  rw [mulVec_sub, mulVec_sub, sub_eq_zero]
  refine .trans (dotProduct_eq _ 0 fun v => ?_) ?_
  · rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, ← neg_inj, ← ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, ← matrix_map_rat_cast_rat (_ * β),
      (a.alpha_x_zero_iff_orthogonal (q0 v).1).1 (q0 v).2 _ (a'.alpha_mul_u_in_grading_zero x)]
    simp
  · rw [← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, show Qᵀ * transpose_relation D.L ℚ * (1 - Q * N⁻¹ * Qᵀ * transpose_relation D.L ℚ) = 0 by
      linear_combination (norm := noncomm_ring) -(four_arg_typed_product * N⁻¹ + Qᵀ * d) * Qᵀ * transpose_relation D.L ℚ - ev_negation_identity * transpose_relation D.L ℚ, zero_mulVec]

theorem block_to_move_alt (x : main_hypotheses_bundle_automorphic_transfer_framework_3) {F : ℕ → ℕ} (γ : fast_growing_structure F) : function_growth_property (iterate_99 F) := by
  intro n D μ₀ h₀ g r B 𝔲 e f R ⟨submatrix_2, shifted_finsupp_construction, ⟨sd, _⟩, c1, c2, _⟩
  obtain ⟨y₀, v, t, h, boolean_component_weight, ht, rfl⟩ := id h₀
  obtain ⟨s, b, l⟩ : ∃ s : Sc, s.R = R ∧ s.tower_10_pow_100 60 ≤ iterate_99 F R := ⟨sc_from_ack_two sd.1, rfl, infl_bound_via_A γ (by omega) R⟩
  subst b
  obtain ⟨u, _⟩ := fiber_set_bounded_dependence_structure (s := s) submatrix_2 le_rfl
  have := u.dim
  have : sc_reaches_class s B.D.n 0 := ⟨sd.2.1.1⟩
  have : algebraic_element ℚ s e.α 0 := matrix_eq_entrywise c1
  have : ∀ i, algebraic_element ℚ s (prime_in_base_ring e (Pi.single i 1)) 0 := fun i => matrix_eq_entrywise fun _ _ => c2 i _ _
  have abs_le_one_cases : ∀ z, algebraic_element ℚ s z 56 → ∀ i j, fast_growing_bounds_algebraic.rational_bounded_by (iterate_99 F s.R) (prime_in_base_ring e z i j) := fun z _ i j => by
    have := trace_quadratic_form_ratio holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality (denominator_monotone (property_z_monotone_in_R s 60 (q := (∑ k, z k • prime_in_base_ring e (Pi.single k 1)) i j)) l)
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] at this
    exact ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le this.2), this.1⟩
  have : algebraic_element ℚ s (e.α * e.αᵀ) 2 := ⟨cons_bit s _⟩
  have : algebraic_element ℚ s (poly_p D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) 20 := ⟨cons_bit s _⟩
  obtain ⟨β, _, a, hm⟩ := exists_beta_prime_with_algebraic_property (s := s) (L' := B.D.L) (α := e.α) (β := poly_p D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) ⟨by
    obtain ⟨c, hc⟩ := main_result e
    rw [← Matrix.mul_assoc, coefficient_zero_on_inr fun _ => (alpha_kernel_eq_projection_kernel e).2, ← Matrix.mul_assoc]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (PosDef.mul_conjTranspose_self _ fun p q o => by
      simpa [hc] using congrArg (· ᵥ* c) o).isUnit), by rw [← Matrix.mul_assoc, is_idempotent], fun _ => alpha_kernel_eq_projection_kernel e, fun z => (e.commutator_x z).2.1⟩ h
  have k : ∀ y ∈ has_relatively_compact_range D y₀, iterated_twist D y v t ∈ affine_set D (iterated_twist D y₀ v t) ∧ (e.σ (iterated_twist D y v t)).2 = map_int_poly_to_rat ℝ e.α *ᵥ y := fun y q => by
    have m := (height_bound_iff_monic_polynomial h boolean_component_weight ht).2 ⟨y, q, v, boolean_component_weight, t, ht, rfl⟩
    refine ⟨m, funext fun i => ofReal_injective (congrFun ((sigma_mu_in_BX e m).2.1.trans (?_ : _ = unit_conjugate _)) i)⟩
    rw [mulVec_smul, ← a.alpha_mul_projection_eq_alpha (R := ℂ), ← mulVec_mulVec, (transform_action_identities (has_relatively_compact_range.nondegenerate_implies_pure q) boolean_component_weight ht).1, mulVec_sub, mulVec_smul, mulVec_smul, a.alpha_mul_w_zero, mat_vec_mul_commutes_real_embedding,
      ← rational_matrix_map_compat ofRealHom]
    rw [smul_zero, sub_zero, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]; rfl
  obtain ⟨m, o'⟩ := k y₀ (mem_connectedComponentIn h)
  obtain ⟨y, q, o, -⟩ := a.surj_onto_image h ((connectedComponentIn_eq (o' ▸ (sigma_mu_in_BX e m).1.2)).le (mem_connectedComponentIn B.D.mem))
  obtain ⟨μ, m, o⟩ : ∃ μ ∈ affine_set D (iterated_twist D y₀ v t), (e.σ μ).2 = B.D.y₀ := ⟨_, (k y q).1, (k y q).2.trans o⟩
  have commutator_x := fun p q => (ad_bracket_invariant_identities e x h₀ p q).1.symm
  have submatrix_2 : ∀ {k} (M : Matrix (Fin n) (Fin k) ℚ) (c : vec_2 k ℚ), ∑ i, c i • prime_in_base_ring e (M *ᵥ Pi.single i 1) = prime_in_base_ring e (M *ᵥ c) := fun M c => by
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ']
  have z0 : ∀ p, (poly_p D ℚ - β * e.α) *ᵥ p ∈ G D ℚ 0 := fun p => by
    rw [sub_mulVec, ← mulVec_mulVec]; exact sub_mem (zero_ring_subsingleton p) (a.alpha_mul_u_in_grading_zero _)
  have integer_matrix_one : ∀ p, ∀ q ∈ G D ℚ 0, prime_in_base_ring e ((poly_p D ℚ - β * e.α) *ᵥ p) * prime_in_base_ring e q = prime_in_base_ring e q * prime_in_base_ring e ((poly_p D ℚ - β * e.α) *ᵥ p) := fun p q o => by
    rw [← sub_eq_zero, commutator_x, e.inj.2.2.2 _ (z0 p) (by
      rw [sub_mulVec, mulVec_sub, alpha_idempotent_on_projection, mulVec_mulVec, ← Matrix.mul_assoc, a.inv, Matrix.one_mul, sub_self]) q o, map_zero]
  refine ⟨n, ⟨fun i => prime_in_base_ring e (β *ᵥ Pi.single i 1), fun i => prime_in_base_ring e ((poly_p D ℚ - β * e.α) *ᵥ Pi.single i 1), real_part_of_2i_mu μ, theta_series_lie_algebra.delta_i (e.σ μ).1,
    Fintype.linearIndependent_iff.2 fun c o => congrFun (?_ : c = 0), fun i j => ?_, fun _ => (rho_decomposition_exists e x _).2.1, fun _ => (rho_decomposition_exists e x _).2.1,
    fun _ => ⟨fun _ => integer_matrix_one _ _ (a.alpha_mul_u_in_grading_zero _), fun _ => integer_matrix_one _ _ (z0 _)⟩, (sigma_mu_in_BX e m).1.1.2, (((x.G.f.complexification_tensor_lift g).1 _ (sigma_mu_in_BX e m).1.1.2).2.2.2.2 _).2 (matrix_eq_of_map_linear_eq fun φ => ?_)⟩,
    (le_of_add_le_left shifted_finsupp_construction).trans ((s.up (i := 0)).trans l), (count_in_set s _ _).trans l, fun i => abs_le_one_cases _ ⟨cons_bit s _⟩, fun i => abs_le_one_cases _ ⟨cons_bit s _⟩⟩
  · rw [submatrix_2] at o
    have := congrArg (e.α *ᵥ ·) (f (β *ᵥ c - iterated_power_tower_bounded_height_finiteness D ℚ (β *ᵥ c) • D.w) (sub_mem (S := Submodule ℚ _) (a.alpha_mul_u_in_grading_zero c) ((G D ℚ 0).smul_mem _ w_is_grade_zero)) ?_)
    · simpa [mulVec_sub, mulVec_smul, alpha_mul_w_zero e, a.inv] using this
    rintro p (q | q) <;> rw [ad_subtractive_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, smul_mulVec, show ad D.L ℚ D.w *ᵥ p = _ from q]
    · have i : _ ∈ G D ℚ 1 := sub_mem (ad_preserves_grading (j := 0) (k := 1) (a.alpha_mul_u_in_grading_zero c) q) ((G D ℚ 1).smul_mem (iterated_power_tower_bounded_height_finiteness D ℚ (β *ᵥ c)) q)
      rw [Nat.cast_one, one_smul]
      refine e.inj.2.1 _ ((submatrix_is_type_A e x i).trans ?_) (alpha_vanishes_on_higher_filtration e i)
      rw [matrix_map_rat_cast_rat, ← volume_bound_measure e x h₀ _ (e_operators_on_grade_one q).1, o]
      simpa using (smul_compat_integral_fixed_point_symplectic x 0 0 0 0 0).symm
    · rw [ad_x_mul_vec_G2_eigenvalue (perturbation_weight h) _ q, smul_smul, mul_comm, Nat.cast_ofNat, sub_self]
  · rw [commutator_x, hm, ← submatrix_2]
    simp [ad, Pi.single_apply]
  · have p : ∀ {k} (c : vec_2 k ℝ) (M : Fin k → matrix_quadratic_form_bounds.matrix_over g ℚ), (∑ i, c i • map_int_poly_to_rat ℝ (M i)).map φ = ∑ i, (φ ∘ c) i • M i := fun c M =>
      (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun i _ => map_smul_rational_matrix_special_eigenspace_transform φ _ _)
    refine .trans ?_ (real_linear_map_moment_identity (e := e) x m φ).symm
    rw [Matrix.map_add _ φ.map_add, Finset.smul_sum]
    simp only [smul_smul]
    refine (congrArg₂ _ (p ((2 : ℝ) • B.D.y₀) _) (p _ _)).trans ?_
    rw [submatrix_2, submatrix_2, ← o, ← gram_matrix_analysis_matrix_tools e m, map_mulVec_rational_matrix, ← map_add, sub_mulVec, mulVec_mulVec, add_sub_cancel, (restrict_first_coords e x _).1]
end diophantine_approximation_bounds_7.E
