import Proofs.centralizer_embedding
import Proofs.growth_bound_predicates_2
import Proofs.valuation_integrality_bounds_2
import Proofs.metric_decomp_properties
import Proofs.centralizer_involution
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative)
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {e : sq_matrix D.n ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
section
variable (a : matrix_mv_polynomial_entries D e) (S : Sc D₀ D (e * map_to_real_x ι) e s)
include S
include a
end
theorem bounded_power_divisibility (num : metric_dominations_property) (exists_commute : field_adjoin_bound_condition_matrix_determinant_diophantine_approximation) (s₀ : irreducibility_and_nonzero D₀) {y : vec_2 D₀.n ℝ} (hy : y ∈ D₀.X) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds D₀).tower_le_prod ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.lift_family_to y).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n))) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ D ι X, irreducibility_and_nonzero D →
    D.n ≤ n → theta_functoriality D₀ D ι X X → section_data D ((X + 2) ^ c) (integrality_conditions_main ι y) := by
  obtain ⟨c, exists_commute⟩ := exists_commute n
  obtain ⟨_, -, num⟩ := num n
  obtain ⟨K, k⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.dependence_transfer.uniform_bound_exists_valuation_integrality_bounds_3 D₀ y
  refine ⟨2 + c + n * K, fun D ι X s₁ l b => ?_⟩
  have m := b.2.2.2.1 y hy
  obtain ⟨-, S, e, sz⟩ := exists_commute D X l s₁ b.2.2.2.2.1
  obtain ⟨q, q0, q_bracket_bound, hq⟩ := exists_rational_scalar_multiple_centralizer_extension b.1
  refine ⟨m, fun a a0 => ?_⟩
  obtain ⟨ω, w, i, h⟩ : ∃ ω ∈ S, ∃ i, cast_vec_int_to_rat a ⬝ᵥ transpose_relation D.L ℚ *ᵥ frobenius_lift_framework.map_int_to_rat ω *ᵥ ι *ᵥ cast_vec_int_to_rat (Pi.single i 1) ≠ 0 := by
    by_contra! z
    have : ∀ v, (cast_vec_int_to_rat a ᵥ* transpose_relation D.L ℚ) ⬝ᵥ v = 0 := gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (cast_vec_int_to_rat a ᵥ* transpose_relation D.L ℚ))) fun ω w x => by
      change (cast_vec_int_to_rat a ᵥ* transpose_relation D.L ℚ) ⬝ᵥ _ = 0
      replace w := e.ge w
      induction w using Submodule.span_induction with
      | mem ω w =>
        obtain ⟨ω, w, rfl⟩ := w
        rw [← dotProduct_mulVec, pi_eq_sum_univ' x]
        simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul]
        exact Finset.sum_eq_zero fun i _ => by
          rw [show Pi.single i (1 : ℚ) = cast_vec_int_to_rat (Pi.single i 1) from funext fun j => by simp [cast_vec_int_to_rat, Pi.single_apply], z ω w i, smul_zero]
      | zero => simp
      | add _ _ u v p r => rw [add_mulVec, dotProduct_add, p, r, add_zero]
      | smul _ _ u p => rw [smul_mulVec, dotProduct_smul, p, smul_zero]
    have := eq_zero_of_vecMul_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero _ this)
    exact a0 (funext fun i => Int.cast_eq_zero.1 (congrFun this i))
  obtain ⟨v, boolean_component_weight⟩ := hq (Pi.single i 1)
  have z : a ⬝ᵥ transpose_relation D.L ℤ *ᵥ ω *ᵥ v ≠ 0 := fun z => mul_ne_zero (Nat.cast_ne_zero.2 q0.ne' : (q : ℚ) ≠ 0) h (by
    rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, ← mulVec_smul, ← boolean_component_weight]
    simpa [cast_vec_int_to_rat, frobenius_lift_framework.map_int_to_rat, real_inner_product_compatibility, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) z)
  have matrix_right_inverse := ((num D l _ m _ m).2.2.2.2.2.2.2 (int_to_rat_coe (cast_vec_int_to_rat a)) (ω.map Int.cast *ᵥ int_to_rat_coe (cast_vec_int_to_rat v))).2
  rw [show int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ transpose_relation D.L ℝ *ᵥ ω.map Int.cast *ᵥ int_to_rat_coe (cast_vec_int_to_rat v) = (a ⬝ᵥ transpose_relation D.L ℤ *ᵥ ω *ᵥ v : ℤ) by
    simp [int_to_rat_coe, cast_vec_int_to_rat, transpose_relation, mulVec, dotProduct]] at matrix_right_inverse
  have matrix_left_inverse : evaluation_norm_bound D (integrality_conditions_main ι y) (int_to_rat_coe (cast_vec_int_to_rat v)) ≤ (X + 2) ^ 2 * (X + 2) ^ (n * K) := by
    have t := bilinear_form_scaling_relation s₀ s₁ b y (int_to_rat_coe (cast_vec_int_to_rat (Pi.single i 1)))
    have n0 : (1 : ℝ) ≤ D₀.n := Nat.one_le_cast.2 (p_is_nonunit s₀)
    have p0 := nonneg_centralizer_extension m (map_to_real_x ι *ᵥ int_to_rat_coe (cast_vec_int_to_rat (Pi.single i 1)))
    have t2 : evaluation_norm_bound D (integrality_conditions_main ι y) (map_to_real_x ι *ᵥ int_to_rat_coe (cast_vec_int_to_rat (Pi.single i 1))) ≤ (n * K : ℕ) := (le_mul_of_one_le_left p0 n0).trans (t.trans_le (by
      push_cast; exact mul_le_mul (Nat.cast_le.2 l) (k i) (nonneg_centralizer_extension hy _) n.cast_nonneg))
    rw [boolean_component_weight, scalar_smul_map_commutes, ← coe_matrix_vecMul_commute, evaluation_norm_bound, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← pow_two]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left (by omega) 2) (t2.trans (by exact_mod_cast power_ge_self _ _)) p0 (by positivity)
  refine (show (1 : ℝ) ≤ _ by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs z)).trans (matrix_right_inverse.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((sz ω w _ m _).trans ((mul_le_mul_of_nonneg_left matrix_left_inverse (by positivity)).trans_eq ?_)) (nonneg_centralizer_extension m _)
  push_cast; ring
theorem opaque_proposition_centralizer_extension (num : metric_dominations_property) (exists_commute : field_adjoin_bound_condition_matrix_determinant_diophantine_approximation) : def_descent_approximation_framework_2 := by
  intro D₀ y₀ t₀ C n
  have s₀ := C.exists_decomposition.1
  obtain ⟨c₁, h1⟩ := bounded_power_divisibility num exists_commute s₀ C.exists_decomposition.2.2.2 n
  choose c h_eq_10 hc using fun i => (centralizer_extension s₀ (C.inv i).2.2.1).ex
  obtain ⟨c₂, l₂⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.polynomial_closure D₀ y₀ t₀) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 3) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun c₂ : ℕ => ∀ i, c i ≤ c₂ := .intro (Finset.univ.sup c)
    (b := ⟨fun R s => Finset.sup_le fun i _ => (h_eq_10 i).le R ⟨s.1.1, s.2.2 i⟩⟩) fun i => Finset.le_sup (Finset.mem_univ i)
  clear h_eq_10
  refine ⟨c₁ + c₂ + 3, (), trivial, fun D ι X t s₁ l b E => ?_⟩
  obtain ⟨r, e, s, p, e1, -, S, k⟩ := main_application_U s₀ s₁ b
  have h := hom_equivariance_of_ad (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have sc_inv_lam_pow_c : ∀ i, map_to_real_x (t i) * map_to_real_x ι = map_to_real_x ι * map_to_real_x (t₀ i) := fun i => by rw [← rat_det_mul, (E i).1, rat_det_mul]
  have st : ∀ i j, s j * map_to_real_x (t i) = map_to_real_x (t₀ i) * s j := fun i j =>
    cross_relation_s_t_equals_t0_s (p j) (S j) (sc_inv_lam_pow_c i) (fun _ => commute_lift_to_algebra_map (E i).2) fun _ => commute_lift_to_algebra_map (C.inv i).2.2.1
  have fx : ∀ i v, integrality_conditions_main (t₀ i) v = v → integrality_conditions_main (t i) (integrality_conditions_main ι v) = integrality_conditions_main ι v := fun i v f =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (sc_inv_lam_pow_c i)).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f)))
  refine ⟨?_, monotone_T_centralizer_extension_2 (h1 D ι X s₁ l b) (Nat.pow_le_pow_right (by omega) (by omega)), ?_, fun i => ?_⟩
  · obtain ⟨omega_singleton, w₀, q⟩ := C.exists_decomposition.2.1
    obtain ⟨ω, w, z⟩ := exists_omega_conjugation s₀ b w₀
    refine ⟨ω, w, fun a o => q a (mulVec_injective (funext fun v => ?_))⟩
    have : Function.Injective ι.mulVecLin := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by
      have := ι.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = D₀.n from b.2.1] at this
      omega))
    refine this ?_
    simp only [mulVecLin_apply, mulVec_mulVec, z, o, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  · rintro _ ⟨u, rfl⟩ f
    rw [← one_mulVec (mulVecLin _ u), ← e1, sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← (S j).embed_to_r_vector, ← mulVec_mulVec, C.tr (s j *ᵥ _) ⟨s j *ᵥ u, ?_⟩ fun i => ?_, mulVec_zero]
    · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ u) (ad_holds (p j) (S j) b y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
    · rw [← mulVec_neg, ← f i]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ _) (st i j)).symm.trans (mulVec_mulVec _ _ _).symm)
  have cm : ∀ {A B : sq_matrix D.n ℚ}, (∀ ω ∈ commutant_of_lie_element D, ω * A = A * ω) → (∀ ω ∈ commutant_of_lie_element D, ω * B = B * ω) → ∀ ω ∈ commutant_of_lie_element D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have t2 : t i * t i = 1 := is_lift_unique b (cm (E i).2 (E i).2) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, (E i).1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).2.1, Matrix.mul_one, Matrix.one_mul])
  have hm : parabolic_automorphism_structure D.L (t i) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t i) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ)
      (LinearMap.mulRight ℚ (t i) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ (t i).mulVecLin)) fun ω w x => by
    change t i * ad D.L ℚ _ = ad D.L ℚ (t i *ᵥ _) * t i
    rw [mulVec_mulVec _ (t i), ← (E i).2 ω w, ← mulVec_mulVec, (e_is w).ad, (e_is w).ad, ← mul_assoc, ← (E i).2 ω w, mul_assoc, mul_assoc]
    refine congrArg _ (is_lift_unique b (cm (E i).2 fun _ w => w _) (cm (fun _ w => w _) (E i).2) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).1.2.2.1, Matrix.mul_assoc, (E i).1,
      mulVec_mulVec, (E i).1, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have m := b.2.2.2.1 y₀ C.exists_decomposition.2.2.2
  have f_i_nonzero := fx i y₀ (C.inv i).2.2.2
  have I : Is D.L D.L (map_to_real_x (t i)) (map_to_real_x (t i)) := ⟨by rw [← rat_det_mul, t2, coe_matrix_one], fun x => by
      induction (mem_real_span_top : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, hm, rat_det_mul]
      | zero => simp [ad_zero_simultaneous_diagonalization_lie]
      | add x z _ _ a b => rw [mulVec_add, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  have io : D.matroid_isomorphism D (t i) := ⟨lift_mul_invariance.2 (IsUnit.of_mul_eq_one _ t2), rfl, hm, fun x o =>
    I.affine_set (a := integrality_conditions_main ι y₀) ((congrArg (· ∈ D.X) f_i_nonzero).mpr m) (X_mem_domain_of_L m) ((on_X_is_X m).ge o)⟩
  refine ⟨io, t2, f_i_nonzero, ?_, ?_⟩
  · obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := C.nd i
    obtain ⟨r₀, f, q, f1, -⟩ := decomposition_of_identity D₀
    obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
      (by rwa [← Finset.mul_sum, f1, mul_one])
    obtain ⟨a, u⟩ := (q j).2.2.2 P (span_elements_satisfy_property p1)
    have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
      (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, two_pow_le_ack_three])
    obtain ⟨⟨j', g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (p_is_nonunit s₁).ne'))).1
    have general_approximation_existence := embed_to_r_vector (S j')
    refine ⟨e j', D_in_span_of_generators (p j').1, (p j').2.2.1, (p j').2.1, fun W w => (Submodule.eq_bot_iff _).2 fun x o => ?_⟩
    have := pow_four_le_two_pow (W.map (s j').mulVecLin) (by
      rintro _ ⟨x, o, rfl⟩
      obtain ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := w x o
      rw [mulVecLin_apply]
      refine ⟨by rw [mulVec_mulVec, ← general_approximation_existence, g, ← Matrix.mul_assoc, u'], ?_, ?_⟩
      · rw [ad_trace_bilinear_form, ← w_of_EE_identity, ← (S j').embed_to_r_vector, ← mulVec_mulVec, (S j').ad, ← Matrix.mul_assoc, trace_mul_comm] at w_of_WEx_identity
        have A := (S j').pm.1.ad (s j' *ᵥ x)
        rw [mulVec_mulVec, general_approximation_existence] at A
        exact (ad_trace_bilinear_form _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using w_of_WEx_identity))
      · rintro _ ⟨v, rfl⟩ integrated_slice_measure
        refine ⟨_, W_cubed_zero (integrality_conditions_main ι _) ⟨map_to_real_x ι *ᵥ v, ?_⟩ (fx i _ integrated_slice_measure), ?_⟩
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (h y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (ad_holds (p j') (S j') b _)).trans (mulVec_mulVec _ _ _).symm))
    rw [← (w x o).1, ← (S j').embed_to_r_vector, ← mulVec_mulVec, show s j' *ᵥ x = 0 from this.le ⟨x, o, rfl⟩, mulVec_zero]
  rintro B l' ⟨α, ⟨a1, -, a2⟩, a3⟩
  obtain rfl : l' = α * t i * α⁻¹ := by rw [← a3, mul_assoc, mul_inv_cancel_2 a1, mul_one]
  obtain ⟨t', q_bracket_bound, pm_identity, ev_negation_identity⟩ := hc i D ι X X b
  obtain rfl := is_lift_unique b pm_identity (E i).2 (q_bracket_bound.trans (E i).1.symm)
  refine ⟨unit_mul_closed (unit_mul_closed a1 io) (inv_unit_closed a1), by rw [← mul_assoc, ← mul_assoc, a3, mul_assoc α, t2, mul_one, mul_inv_cancel_2 a1],
    denominator_bound_monotone (den_cocycle_identity (den_cocycle_identity a2 ev_negation_identity) (inv_bound_composition a1 b.2.2.2.2.1 a2)) ?_⟩
  have : c i ≤ c₁ + c₂ := (l₂ i).trans le_add_self
  rw [show ∀ S k : ℕ, S ^ (k + 3) = S * S ^ k * (S * S) from fun S k => by ring]
  gcongr <;> omega
end almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
