import Proofs.homogeneous_poly_vandermonde_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.T
open height_chain_conjectures.K
open E291425 (dual_algebraic_closure_Q)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finsupp_zmod_p K N)}

variable [NumberField K] {σ : K →+* dual_algebraic_closure_Q} {U V : ℝ}
theorem height_bound_under_map_coefficient_height_bounds {f : homogeneous_injective_system K N e} (e1 : 1 ≤ e) (h : f.rational_point_structure X Y) (g : field_data (2 * (height_chain_conjectures.X.lower_half_digit N e + e)) X) (a : main_arithmetic_geometry_results U X)
    (b : main_arithmetic_geometry_results U Y) {z : finsupp_zmod_p dual_algebraic_closure_Q N} (z0 : z ≠ 0) : e * kigami_limit_function z ≤ kigami_limit_function ((f.map σ).H_det_one z) + const_nat_is_pred N (height_chain_conjectures.X.lower_half_digit N e + e) * (U + 1) := by
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := lift_finite_family_to_number_field σ z
  rw [show (f.map (j.comp s)).H_det_one (j ∘ z) = j ∘ (f.map s).H_det_one z from funext fun i =>
    (congrArg _ (map_map s j _).symm).trans (eval_map_ring_hom_height_chain_conjectures _ _ _), height_chain_conjectures.X.height_of_composed_vector, height_chain_conjectures.X.height_of_composed_vector]
  exact reverse_height_bound (fun i => by
      obtain ⟨A, -, w⟩ := height_chain_conjectures.X.growack_properties_imply_nullstellensatz_bound (f.map s) e1 (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s) ((gen_map_ring_hom s).2 g) (a.map s) (b.map s)
    fun w => z0 (by rw [w]; exact funext fun _ => map_zero j)
theorem auxiliary_polynomial_existence_coefficient_height_bounds (C : sieve_parameter_conditions σ m) {X : Set (finsupp_zmod_p K 1)} (det_nonzero_adjoin : field_data (2 * m) X) (a : main_arithmetic_geometry_results V X) (g : GL (Fin 3) dual_algebraic_closure_Q) (upper_sub : 0 ≤ U)
    (b : ∀ t ∈ X, kigami_limit_function (g.1 *ᵥ C.scaled_y0 (σ ∘ t)) ≤ U) : ∃ (c : extended_index_type_sieve_bilinear_intersection_axioms m → dual_algebraic_closure_Q) (r : dual_algebraic_closure_Q), r ≠ 0 ∧
      (∀ t, (fun i => eval t (main_result_134 c i)) = r • g.1 *ᵥ C.scaled_y0 t) ∧
      kigami_limit_function c ≤ 3 * (m + 1) ^ 2 * (U + m * V) + (3 * (m + 1) ^ 2) ^ 2 := by
  obtain ⟨L, _, _, j, s, G, rfl, hG⟩ := lift_finite_family_to_number_field σ fun p : _ × _ => g.1 p.1 p.2
  choose c hc using fun i => homogeneous_decomposition_exists_height_chain_conjectures (IsHomogeneous.sum Finset.univ _ _ fun l _ => ((C.hom.1 l).map s).C_mul (G (i, l)))
  have e : ∀ t i, eval t (main_result_134 (j ∘ Function.uncurry c) i) = (g.1 *ᵥ C.scaled_y0 t) i := fun t i => by
    rw [← map_homogeneous_poly_from_coeffs, show main_result_134 (Function.uncurry c) i = _ from hc i]
    simp only [map_sum, map_mul, map_C, eval_C, eval₂_map, show ∀ p, j (G p) = _ from congrFun hG, eval_map]
    rfl
  have ev : ∀ (c : extended_index_type_sieve_bilinear_intersection_axioms m → L) (t : finsupp_zmod_p K 1) i, eval (j.comp s ∘ t) (main_result_134 (j ∘ c) i) =
      j (∑ μ, c (i, μ) * eval (s ∘ t) (extended_model L 1 m μ)) := fun c t i => by
    rw [← map_homogeneous_poly_from_coeffs]; exact (eval_map_ring_hom_height_chain_conjectures j _ (s ∘ t)).trans (by simp [main_result_134, smul_eval])
  have ne : ∀ t, t ≠ 0 → g.1 *ᵥ C.scaled_y0 t ≠ 0 := fun t h => homogeneous_injective_system.gl_to_linear_map_apply g _ ▸ (homogeneous_injective_system.linear_map_preserves_reduction g).eval_map_nonzero fun z =>
    h (C.lie_module_property t (congrFun z))
  obtain ⟨v, v1, v2, v3⟩ := small (fun p : X × Fin 3 × Fin 3 => approximation_from_matrix_structure_homogeneous_approximation_4 (fun i => ∑ μ, c i μ * eval (s ∘ p.1.1) (extended_model L 1 m μ))
    (fun μ => eval (s ∘ p.1.1) (extended_model L 1 m μ)) p.2.1 p.2.2) (J := U + m * V) (by have := a.nonneg_s det_nonzero_adjoin; positivity)
    (fun p => (antisymmetric_pair_height_bound _ _ _ _).trans (add_le_add ((height_chain_conjectures.X.height_of_composed_vector j _).symm.trans_le ((congrArg kigami_limit_function (funext fun i =>
      (ev (Function.uncurry c) _ i).symm.trans (e _ i))).trans_le (b _ p.1.2))) ((monomial_height_bound_height_chain_conjectures _ (a.map s _ ⟨_, p.1.2, rfl⟩).1).trans
      (mul_le_mul_of_nonneg_left (a.map s _ ⟨_, p.1.2, rfl⟩).2 m.cast_nonneg))))
    (LinearMap.pi fun i => Fintype.linearCombination L (extended_model L 1 m) ∘ₗ LinearMap.funLeft L L (Prod.mk i))
    ⟨Function.uncurry c, fun z => ne 1 one_ne_zero (funext fun i => by
      rw [← e, ← map_homogeneous_poly_from_coeffs, show main_result_134 (Function.uncurry c) i = 0 from congrFun z i, map_zero, map_zero]; rfl),
      fun p => (antisymmetric_pair_dot_product _ _ _ _ _).trans (sub_eq_zero.2 (mul_comm _ _))⟩
  have u := fun i => ((homogeneous_injective_system.linear_map_preserves_reduction g⁻¹).hom i).aeval _ (homogeneous_poly_from_coeffs_is_homogeneous (j ∘ v))
  rw [mul_one] at u
  have w : ∀ t i, eval t (bind₁ (main_result_134 (j ∘ v)) ((homogeneous_injective_system.linear_map_preserves_reduction g⁻¹).F i)) = (g⁻¹.1 *ᵥ fun i => eval t (main_result_134 (j ∘ v) i)) i :=
    fun t i => (eval_bind_one_eq_ev_compose _ _ _).trans (congrFun (homogeneous_injective_system.gl_to_linear_map_apply _ _) i)
  obtain ⟨r, hr⟩ := proportional_homogeneous_polynomials C u fun i l => sub_eq_zero.1 (spanning_set_iff_vanishing.1 ((gen_map_ring_hom (j.comp s)).2 det_nonzero_adjoin) _ _
    ((((C.hom.1 i).map _).mul (u l)).sub (((C.hom.1 l).map _).mul (u i))) (two_mul m).ge (by
      rintro _ ⟨t, x, rfl⟩
      obtain ⟨n, hn⟩ := Function.ne_iff.1 (homogeneous_injective_system.gl_to_linear_map_apply g _ ▸ (homogeneous_injective_system.linear_map_preserves_reduction g).eval_map_nonzero (composed_vector_nonzero C (a t x).1))
      have : (fun i => eval (j.comp s ∘ t) (main_result_134 (j ∘ v) i)) = (eval (j.comp s ∘ t) (main_result_134 (j ∘ v) n) /
          (g.1 *ᵥ C.scaled_y0 (j.comp s ∘ t)) n) • g.1 *ᵥ C.scaled_y0 (j.comp s ∘ t) := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn, ← e, ← e, ev, ev, ev, ev, ← map_mul, ← map_mul]
        exact congrArg j ((mul_comm _ _).trans ((sub_eq_zero.1 ((antisymmetric_pair_dot_product _ _ _ _ _).symm.trans (v2 (⟨t, x⟩, n, i)))).trans
          (mul_comm _ _)))
      simp only [map_sub, map_mul, aeval_eq_bind₁, w, this, mulVec_smul, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map,
        Pi.smul_apply, smul_eq_mul, sieve_parameter_conditions.scaled_y0]
      ring))
  have k : ∀ t, (fun i => eval t (main_result_134 (j ∘ v) i)) = r • g.1 *ᵥ C.scaled_y0 t := fun t => by
    rw [← mulVec_smul, show r • C.scaled_y0 t = _ from funext fun i => ((w t i).symm.trans ((congrArg _ (hr i)).trans (by
      rw [map_mul, eval_C, eval_map]; rfl))).symm, mulVec_mulVec, g.mul_inv, one_mulVec]
  refine ⟨j ∘ v, r, fun z => v1 (funext fun i => map_injective j j.injective ((map_homogeneous_poly_from_coeffs j v i).trans
    (MvPolynomial.funext fun t => by simpa [z] using congrFun (k t) i))), k, (height_chain_conjectures.X.height_of_composed_vector j v).trans_le ?_⟩
  simpa [log_house] using v3
omit [NumberField K] in
theorem associated_implies_divisibility {m' : ℕ} (C : sieve_parameter_conditions σ m) (C' : sieve_parameter_conditions σ m') (h : Associated (map σ C.q) (map σ C'.q)) : C.q ∣ C'.q := by
  obtain ⟨u, h⟩ := h
  obtain ⟨r, -, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  obtain ⟨μ, n⟩ := ne_zero_iff.1 C.prime.ne_zero
  refine ⟨MvPolynomial.C (C'.q.coeff μ / C.q.coeff μ), map_injective σ σ.injective ?_⟩
  rw [map_mul, map_C, map_div₀, ← coeff_map, ← coeff_map, ← h, e, mul_comm _ (MvPolynomial.C r), coeff_C_mul,
    mul_div_cancel_right₀ _ n, mul_comm]
theorem step_scalar_relation {δ b D n J : ℕ} {f : rigid_polynomial_system K δ} (C : tower_data_height_chain_conjectures f σ b D n J) {j : ℕ} (h : j < J) (t : finsupp_zmod_p dual_algebraic_closure_Q 1) :
    ∃ c : dual_algebraic_closure_Q, (C.C (j + 1)).scaled_y0 (((C.φ j).map σ).H_det_one t) = c • f.up σ ((C.C j).scaled_y0 t) :=
  let ⟨c, e⟩ := (C.step j h).2.2.2
  ⟨σ c, funext fun i => by
    have := congrArg (eval₂Hom σ t) (e i)
    simp only [map_mul, eval₂Hom_bind₁, eval₂Hom_C, coe_eval₂Hom] at this
    exact Eq.trans (congrArg (eval₂ σ · _) (funext fun l => eval_map _ _ _)) this⟩

end height_chain_conjectures.T
