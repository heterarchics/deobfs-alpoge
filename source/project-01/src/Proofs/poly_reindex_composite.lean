import Proofs.galois_descent_vanishing_transfer
import Proofs.linear_derivation_polynomial

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.weighted_summable_submodule
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial Filter Topology

theorem product_card_bound_analytic_combinatorics {σ ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : ∀ i, T_structure (f i) D B) :
    T_structure (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T_structure.one_2
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, pow_succ']
    exact (h a).mul ih

def mv_poly_int_to_complex_reindex (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Option (Fin n)) ℂ :=
  (MvPolynomial.map (Int.castRingHom ℂ)).comp (rename (finSuccEquiv n)).toRingHom
theorem mv_poly_int_to_complex_injective (n : ℕ) : Function.Injective (mv_poly_int_to_complex_reindex n) :=
  (map_injective _ Int.cast_injective).comp (rename_injective _ (finSuccEquiv n).injective)
theorem mv_poly_eval_compat {n : ℕ} (t : Fin (n + 1) → ℂ) : (eval (card_fin_func_bound t)).comp (mv_poly_int_to_complex_reindex n) = eval_ring_hom_transcendence_valuation_bounds_3 t :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mv_poly_int_to_complex_reindex, card_fin_func_bound]

theorem homogeneous_ideal_generation (main_composite_result_height_bounds : linear_recurrence_and_polynomial_bounds.matrix_bound_from_data) (h3 : linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (field_sum_sq_bound : linear_recurrence_and_polynomial_bounds.fixed_field_degree_bound) : transcendence_basis_polynomial_construction := by
  intro n q
  refine ⟨q + 4, ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have case_bound : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, eval_ring_hom_transcendence_valuation_bounds_3 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have extend_scalars_submodule_theta_series_lie_algebra : ∀ k, (N k * T 0 ^ e k : L) ∈ kernel_sub T := fun k => mul_mem (natCast_mem _ _) (pow_mem (mem_adjoin_range_T T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, linear_recurrence_and_polynomial_bounds.degree_2 T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold linear_recurrence_and_polynomial_bounds.degree_2
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := kernel_sub T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (kernel_sub T) {b k}).algebraMap_mem ⟨_, extend_scalars_submodule_theta_series_lie_algebra k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd perm_cond_apply _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ delta_ne_zero h_coefficient_2 h_delta_3 w_poly_exists using fun k => (field_sum_sq_bound _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, h_wronskian_commute, left_kernel_of_one_minus_eps⟩ := (main_composite_result_height_bounds _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => delta_ne_zero k)
  have eisenstein_lambert_series : J ≠ 0 := fun h => left_kernel_of_one_minus_eps (h ▸ dvd_zero _)
  have h_dvd_prod : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => h_wronskian_commute ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have a_prime_decomposition : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, mv_poly_int_to_complex_reindex n (s k) ∣ mv_poly_int_to_complex_reindex n (X 0) ^ e k := fun k => by
    have : IsUnit (mv_poly_int_to_complex_reindex n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have sigma_tendsto_at_top : ∀ k i, i ≤ Y + 1 → mv_poly_int_to_complex_reindex n (s k) ^ i * mv_poly_int_to_complex_reindex n (Δ k) ∣ mv_poly_int_to_complex_reindex n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (h_dvd_prod k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := a_prime_decomposition k
    omega
  have fs : ∀ k, mv_poly_int_to_complex_reindex n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (mv_poly_int_to_complex_injective n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let alg_hom_to_integral_closure : MvPolynomial (Fin (n + 1)) ℤ →+* integral_closure_with_rationals T := (eval_ring_hom_transcendence_valuation_bounds_3 T).codRestrict _ (aeval_in_over_ring _ (mem_adjoin_of_mem_transcendence_valuation_bounds T))
  have ev : ∀ k (x : integral_closure_with_rationals T), ((((p k).map alg_hom_to_integral_closure).eval x : integral_closure_with_rationals T) : L) = Polynomial.aeval (x : L) (minpoly (kernel_sub T) (u k)) ∧
      (((Polynomial.derivative ((p k).map alg_hom_to_integral_closure)).eval x : integral_closure_with_rationals T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (kernel_sub T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← perm_cond_apply,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ alg_hom_to_integral_closure (integral_closure_with_rationals T).subtype x, Polynomial.hom_eval₂ _ alg_hom_to_integral_closure (integral_closure_with_rationals T).subtype x⟩
  have root_of_mapped_polynomial : ∀ k, ((p k).map alg_hom_to_integral_closure).eval ⟨u k, (h k).2.1.val_in_ring_of_int⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (mv_poly_int_to_complex_reindex n)).comp (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X),
    mv_poly_int_to_complex_reindex n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (mv_poly_int_to_complex_injective n)).2 (mul_ne_zero (X_ne_zero _) eisenstein_lambert_series)),
    fun k => ?_, fun k => ?_⟩, left_kernel_of_one_minus_eps, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (sigma_tendsto_at_top k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := w_poly_exists k (p k) (perm_cond_apply k)
    obtain ⟨c, hc⟩ := sigma_tendsto_at_top k 1 (by omega)
    have := congrArg (fun r => (r.map (mv_poly_int_to_complex_reindex n)).comp (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * (A.map (mv_poly_int_to_complex_reindex n)).comp (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (mv_poly_int_to_complex_reindex n)).comp (Polynomial.C (mv_poly_int_to_complex_reindex n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have box_power : ∀ k, T_structure (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : linear_recurrence_and_polynomial_bounds.degree_2 T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (h_coefficient_2 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have box_scalar_multiple : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (main_composite_result_height_bounds _ J _ _ 0).2.1 a₀ (h_wronskian_commute ▸ (product_card_bound_analytic_combinatorics Finset.univ box_power).mono box_scalar_multiple ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two box_scalar_multiple
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp alg_hom_to_integral_closure = eval_ring_hom_transcendence_valuation_bounds_3 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [adjoin_aeval_eq, aeval_X, val_apply_coe φ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (root_of_mapped_polynomial k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← val_apply_coe φ (h k).2.1.val_in_ring_of_int, ← hy, map_zero] at e2
    have phi_preserves_sum_condition : eval (card_fin_func_bound fun i => val φ (T i)) (mv_poly_int_to_complex_reindex n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (mv_poly_eval_compat _) _).trans (case_bound _ k)
    simp only [good_uniformization_hypotheses.eval_mod_p, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, mv_poly_eval_compat, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, phi_preserves_sum_condition]
    rwa [Polynomial.eval_map]
  · have bound_q_P : g (u k) ∈ integral_closure_with_rationals T := ringHom_maps_adjoin_set (g : L →+* L) (alg_equiv_fixes_T g) (h k).2.1.val_in_ring_of_int
    have unit_determinant_in_group : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, alg_equiv_fixes_T]; ring
    have g_at_base : g (u k) - u k ≠ 0 := by
      rw [unit_determinant_in_group, ← case_bound]; exact mul_ne_zero (sub_ne_zero.2 hg) ((algebraic_independence_implies_property hT.1).map_ne_zero_2 (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map alg_hom_to_integral_closure).binomExpansion ⟨u k, (h k).2.1.val_in_ring_of_int⟩ (⟨_, bound_q_P⟩ - ⟨u k, (h k).2.1.val_in_ring_of_int⟩)
    rw [add_sub_cancel, root_of_mapped_polynomial] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have rel_iff_char_equiv : linear_recurrence_and_polynomial_bounds.triple_span_set T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ g_at_base (by unfold linear_recurrence_and_polynomial_bounds.triple_span_set; linear_combination -hc')
    obtain ⟨b', hb', b_prime_decomposition⟩ := h_delta_3 k
    obtain ⟨r, hr⟩ := h_dvd_prod k
    have bounded_rational_projection_from_linear_map := congrArg (eval_ring_hom_transcendence_valuation_bounds_3 T) hr
    simp only [map_mul, map_pow, adjoin_aeval_eq, aeval_X] at bounded_rational_projection_from_linear_map
    refine ⟨-(eval_ring_hom_transcendence_valuation_bounds_3 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aeval_in_over_ring _ (mem_adjoin_of_mem_transcendence_valuation_bounds T) _) c.2) hb'.val_in_ring_of_int),
      a₀ + 1, ?_⟩
    rw [rel_iff_char_equiv, unit_determinant_in_group] at b_prime_decomposition
    simp only [map_mul, map_pow, case_bound]
    simp only [adjoin_aeval_eq, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * b_prime_decomposition - (T 0 * aeval T J ^ a₀) * bounded_rational_projection_from_linear_map

end matrix_quadratic_form_bounds.number_theoretic_transfer.weighted_summable_submodule
