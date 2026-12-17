import Proofs.poly_norm_ideal_bound
import Proofs.homogeneous_approximation
import Proofs.poly_bind_homogeneity
set_option autoImplicit false

namespace parametrization_bound_main_framework.G
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds transcendence_bounded_freeness.embedding_data_multivariate_system_framework Matrix
open transcendence_bounded_freeness.weighted_family (linear_combination_polynomials linear_combination_preserves_homogeneity eval_commutes_with_dual_map)
attribute [local irreducible] iterated_power_tower_bounded_height_finiteness
variable {M κ δ k G : ℕ} {D : diagonal_structure M κ δ}
def poly_roots_set (x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M) : Prop := ∀ j, ∃ q : ℚ, x j = q

theorem linear_map_preserves_reduction (ok : D.density_condition_good_points_density k G) (max_valuation : D.matrix_weighted_bound_property) {a b : Fin (M + 1) → tangent_space_structure M dual_algebraic_closure_Q} (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (a_anticommutes_with_b : ∀ j, bind₁ b (a j) = X j) (b_prime_anticommutes_with_a : ∀ j, bind₁ a (b j) = X j) (addition_is_invariant : ∀ x, poly_roots_set x → poly_roots_set (term_app a x)) (bool_flag_fin4 : ∀ x, poly_roots_set x → poly_roots_set (term_app b x)) :
    ∃ D' : diagonal_structure M κ δ, D'.density_condition_good_points_density k G ∧ D'.matrix_weighted_bound_property ∧ ∀ y ∈ D'.P 1, term_app a y ∈ D.P 1 := by
  obtain ⟨F, hF⟩ : ∃ F : Fin (M + 1) → tangent_space_structure M dual_algebraic_closure_Q, ∀ j, F j = bind₁ a (bind₁ D.F (b j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = D.I.comap (bind₁ b) := ⟨_, rfl⟩
  have mem_span_singleton_iff_dvd : ∀ P, P ∈ I ↔ bind₁ b P ∈ D.I := fun P => by rw [hI, Ideal.mem_comap]
  have lift_upper_half_plane : ∀ (L : Type) [Field L] [Algebra dual_algebraic_closure_Q L] (y : Fin (M + 1) → L), term_app a (primrec_fst_of_tuple F y) = primrec_fst_of_tuple D.F (term_app a y) := fun L _ _ y => by
    rw [show primrec_fst_of_tuple F y = term_app b (primrec_fst_of_tuple D.F (term_app a y)) from funext fun j => by
      rw [primrec_fst_of_tuple, hF, ← aeval_bind_composition, ← aeval_bind_composition]; rfl, eval_bind_inverse a_anticommutes_with_b]
  have eval_at_point_derivation_wronskian_galois_invariance : ∀ y : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, I ≤ witt_ideal dual_algebraic_closure_Q y ↔ D.I ≤ witt_ideal dual_algebraic_closure_Q (term_app a y) := fun y => ⟨fun h P p => (aeval_bind_composition a y P).trans (h ((mem_span_singleton_iff_dvd _).2 (by
    rwa [bind_bind_inverse a_anticommutes_with_b]))), fun h P p => (congrArg (aeval · P) (eval_bind_inverse b_prime_anticommutes_with_a y)).symm.trans ((aeval_bind_composition b _ P).trans (h ((mem_span_singleton_iff_dvd P).1 p)))⟩
  have e0 : ∀ y : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, term_app a y = 0 → y = 0 := fun y h => by rw [← eval_bind_inverse b_prime_anticommutes_with_a y, h, vec_mat_zero hb]
  have := D.prime
  let D' : diagonal_structure M κ δ := ⟨D.two, D.pos, I, hI ▸ Ideal.IsPrime.comap _, fun P p m => by
      rw [mem_span_singleton_iff_dvd, ← homogeneous_component_commutes_bind hb]; exact D.hom _ ((mem_span_singleton_iff_dvd P).1 p) m,
    ((Ideal.quotientEquivAlgOfEq dual_algebraic_closure_Q (Ideal.ext fun P => (mem_span_singleton_iff_dvd P).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ dual_algebraic_closure_Q D.I).comp (bind₁ b))
        ((Ideal.Quotient.mkₐ_surjective dual_algebraic_closure_Q D.I).comp fun P => ⟨_, bind_bind_inverse a_anticommutes_with_b P⟩))).trdeg_eq.trans D.dim,
    F, fun j => by
      have := (hb j).aeval D.F D.map_field_element
      rw [mul_one] at this
      rw [hF]
      exact bind_preserves_homogeneity_birational_change ha this, fun P p => by
      rw [mem_span_singleton_iff_dvd, bind₁_bind₁, show (fun j => bind₁ b (F j)) = fun j => bind₁ D.F (b j) from funext fun j => by rw [hF, bind_bind_inverse a_anticommutes_with_b],
        ← bind₁_bind₁]
      exact D.maps _ ((mem_span_singleton_iff_dvd P).1 p),
    fun y h z => e0 y (D.nd _ ((eval_at_point_derivation_wronskian_galois_invariance y).1 h) (by rw [← lift_upper_half_plane, z, vec_mat_zero ha]))⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, weighted_sum_sieve_parameters_and_approximation (term_app a v) ≤ weighted_sum_sieve_parameters_and_approximation v + C := homogeneous_poly_norm_bound_variety_ideal_tools a ha
  obtain ⟨C', hC'⟩ : ∃ C : ℝ, ∀ v : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, weighted_sum_sieve_parameters_and_approximation (term_app b v) ≤ weighted_sum_sieve_parameters_and_approximation v + C := homogeneous_poly_norm_bound_variety_ideal_tools b hb
  have eisenstein_e2 : ∀ l y, y ∈ D'.P l ↔ term_app a y ∈ D.P l := fun l y => ⟨fun h => ⟨mt (e0 y) h.1, (eval_at_point_derivation_wronskian_galois_invariance y).1 h.2.1, addition_is_invariant y h.2.2.1,
      h.2.2.2.map (Z := fun v w => term_app a v = w) (C := C) (fun v w e => (lift_upper_half_plane _ v).trans (congrArg _ e)) (fun v w e => by rw [← e]; exact hC v) rfl⟩,
    fun h => ⟨fun z => h.1 (by rw [z, vec_mat_zero ha]), (eval_at_point_derivation_wronskian_galois_invariance y).2 h.2.1, (congrArg poly_roots_set (eval_bind_inverse b_prime_anticommutes_with_a y)).mp (bool_flag_fin4 _ h.2.2.1),
      h.2.2.2.map (Z := fun w v => term_app a v = w) (C := C') (fun w v e => (lift_upper_half_plane _ v).trans (congrArg _ e))
        (fun w v e => by rw [← eval_bind_inverse b_prime_anticommutes_with_a v, e]; exact hC' w) rfl⟩⟩
  refine ⟨D', ⟨ok.le, fun y h => (eval_at_point_derivation_wronskian_galois_invariance y).2 (ok.cut _ fun P p d => ?_), fun y h => (ok.stab_u _ ((eisenstein_e2 _ y).1 h)).imp fun c u => (eisenstein_e2 _ _).2 (by
      rwa [vec_mat_smul_left ha, pow_one, show D'.F = F from rfl, lift_upper_half_plane]), fun H ⟨u, e, l, v⟩ => ?_⟩, ⟨fun P p l => ?_, fun L _ _ x φ V e t hφ v w => ?_⟩,
    fun y => (eisenstein_e2 1 y).1⟩
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun m u => (aeval_bind_composition a y _).trans (h _ ((mem_span_singleton_iff_dvd _).2 (by rw [bind_bind_inverse a_anticommutes_with_b]; exact D.hom P p m))
      ((bind_preserves_homogeneity_birational_change ha (homogeneousComponent_isHomogeneous m P)).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 u).trans d)))
  · obtain ⟨x, p, q⟩ := ok.dense (bind₁ b H) ⟨mt (mem_span_singleton_iff_dvd H).2 u, e, l, bind_preserves_homogeneity_birational_change hb v⟩
    exact ⟨term_app b x, (eisenstein_e2 _ _).2 (by rwa [eval_bind_inverse a_anticommutes_with_b]), (aeval_bind_composition b x H).trans_ne q⟩
  · rw [← bind_bind_inverse b_prime_anticommutes_with_a P, max_valuation.1 _ ((mem_span_singleton_iff_dvd P).1 p) (bind_preserves_homogeneity_birational_change hb l), map_zero]
  have s : ∀ j, x j ∈ Submodule.span dual_algebraic_closure_Q (Set.range (term_app a x)) := fun j => congrFun (eval_bind_inverse b_prime_anticommutes_with_a x) j ▸ aeval_homogeneous_in_span (hb j) (term_app a x)
  refine (max_valuation.2 L (term_app a x) φ V (Ideal.ext fun P => (Eq.congr_left (aeval_bind_composition a x P)).trans ((Ideal.ext_iff.1 e _).trans ((mem_span_singleton_iff_dvd _).trans (by
      rw [bind_bind_inverse a_anticommutes_with_b])))) (eq_top_iff.2 (t.ge.trans (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun j =>
    (Submodule.span_le (p := Subalgebra.toSubmodule (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (term_app a x))).toSubalgebra)).2
      (IntermediateField.subset_adjoin _ _) (s j))))) ?_ (fun c u O o => (v c u O o).trans (Finset.sup_le fun j _ => valuation_span_bound_instance o (s j))) w).trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => aeval_homogeneous_in_span (ha j) x))
  rw [← lift_upper_half_plane, ← show φ ∘ x = primrec_fst_of_tuple F x from hφ]
  exact funext fun j => by rw [Function.comp_apply, term_app, comp_aeval_apply]; rfl

theorem ratio_in_field (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ) (x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M) (h : poly_roots_set x) : poly_roots_set (A.map (algebraMap ℚ dual_algebraic_closure_Q) *ᵥ x) := fun j => by
  choose q hq using h
  exact ⟨(A *ᵥ q) j, by rw [show x = algebraMap ℚ dual_algebraic_closure_Q ∘ q from funext hq, ← RingHom.map_mulVec]; rfl⟩

theorem non_degeneracy_transfer_matrix_transcendence (det : hypothesis_a) : diagram_det_extension_property := fun M κ δ D k G ok g U max_valuation ideal_restriction g_at_base subfield_containment_prop low => by
  have := ok.le
  have := D.two
  have li : ∀ c : Fin (M + 1) → dual_algebraic_closure_Q, ∑ l, C (c l) * X l ∈ D.I → c = 0 := fun c h => funext fun i => by
    simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) (max_valuation.1 _ h (.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _))
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := compatible_ring_hom_pair.extend_derivations_to_adjoin (isHomogeneous_X dual_algebraic_closure_Q) li ok.dense (g := 0) (H := 1) ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, le_rfl,
    isHomogeneous_one _ _⟩ (by omega)
  simp only [eval_X] at y2
  obtain ⟨B, hB⟩ : ∃ B, B = (of y)ᵀ.adjugate := ⟨_, rfl⟩
  have e_base_sequence : B.det ≠ 0 := by rw [hB, det_adjugate, det_transpose]; exact pow_ne_zero _ y2
  obtain ⟨z, term_one_x, total_scale⟩ := ok.dense _ (compatible_ring_hom_pair.monotone_in_first_arg_homogeneous_approximation_4 (compatible_ring_hom_pair.finite_product_homogeneous_approximation_4 (g := 1) (H := fun i => ∑ l, C (B i l) * X l) fun i =>
    ⟨fun q => e_base_sequence (det_eq_zero_of_row_eq_zero i (congrFun (li _ q))), 1, le_rfl, .sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _⟩)
      (by rw [Fintype.card_fin]; omega))
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at total_scale
  replace total_scale : ∀ i, (B *ᵥ z) i ≠ 0 := total_scale
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℚ, A.map (algebraMap ℚ dual_algebraic_closure_Q) = diagonal (fun i => ((B *ᵥ z) i)⁻¹) * B := by
    choose q hq using fun i => (parameter_y_at_least_one i).1.2.2.1
    have e : B = (of q)ᵀ.adjugate.map (algebraMap ℚ dual_algebraic_closure_Q) := by
      rw [hB, show (of y)ᵀ = (algebraMap ℚ dual_algebraic_closure_Q).mapMatrix (of q)ᵀ from Matrix.ext fun i j => hq j i, ← RingHom.map_adjugate]; rfl
    choose r hr using ratio_in_field (of q)ᵀ.adjugate z term_one_x.2.2.1
    exact ⟨of fun i j => (r i)⁻¹ * (of q)ᵀ.adjugate i j, Matrix.ext fun i j => by rw [diagonal_mul, e, hr]; simp⟩
  have e_two_arg_function : IsUnit A.det := Ne.isUnit ((map_ne_zero (algebraMap ℚ dual_algebraic_closure_Q)).1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (total_scale i)) e_base_sequence))
  have ev : ∀ (N : Matrix (Fin (M + 1)) _ dual_algebraic_closure_Q) (x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M), term_app (fun i => linear_combination_polynomials (N i) X) x = N *ᵥ x := fun N x => funext fun i => eval_commutes_with_dual_map _ _
  have term_inv : ∀ N N' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ, N * N' = 1 → ∀ j, bind₁ (fun i => linear_combination_polynomials (N'.map (algebraMap ℚ dual_algebraic_closure_Q) i) X)
      (linear_combination_polynomials (N.map (algebraMap ℚ dual_algebraic_closure_Q) j) X) = X j := fun N N' e j => MvPolynomial.funext fun x => by
    rw [GoodValuationFamily.eval_bind1_sum_elim, eval_commutes_with_dual_map, eval_X, show GoodValuationFamily.term_app (fun i => linear_combination_polynomials (N'.map (algebraMap ℚ dual_algebraic_closure_Q) i) X) x = N'.map (algebraMap ℚ dual_algebraic_closure_Q) *ᵥ x from
      funext fun i => eval_commutes_with_dual_map _ _]
    exact (congrFun (mulVec_mulVec x _ _) j).trans (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec])
  obtain ⟨D', o, m, p⟩ := linear_map_preserves_reduction ok max_valuation (fun j => linear_combination_preserves_homogeneity _ (isHomogeneous_X dual_algebraic_closure_Q)) (fun j => linear_combination_preserves_homogeneity _ (isHomogeneous_X dual_algebraic_closure_Q))
    (term_inv _ _ (nonsing_inv_mul A e_two_arg_function)) (term_inv _ _ (mul_nonsing_inv A e_two_arg_function)) (fun x h => by rw [ev]; exact ratio_in_field _ x h) fun x h => by rw [ev]; exact ratio_in_field _ x h
  refine ⟨D', o, m, fun v h => ?_⟩
  obtain ⟨x, hx, e⟩ : ∃ x ∈ D.P 1, ∀ i, v i = ((B *ᵥ z) i)⁻¹ * (B *ᵥ x) i := ⟨_, p v h, fun i => by
    refine Eq.trans ?_ (mulVec_diagonal (fun i => ((B *ᵥ z) i)⁻¹) _ i)
    rw [mulVec_mulVec, ← hA, ev, mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv A e_two_arg_function,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]⟩
  obtain ⟨j, v0⟩ := Function.ne_iff.1 h.1
  replace v0 : v j ≠ 0 := v0
  have upper_sub := zero_le_one.trans subfield_containment_prop
  have adjugate_times_eval : ∀ w i, (of fun l => if l = i then w else y l).det = (B *ᵥ w) i := fun w i => by
    rw [hB, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
    exact congrArg Matrix.det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [updateRow_apply, e])
  have c : ((M + 1) * (2 * (M + 1) * (1 + (M + 1))) : ℕ) ≤ T 4 k := T_inequality_via_sum_indices 3 0 ((Le.le_of_le_R (T_lower_bound_via_x 0)).mul
    ((Le.mul Le.le_of_le_default (Le.le_of_le_R (T_lower_bound_via_x 0))).mul (Le.le_of_le_R (T_lower_bound_via_x 0))))
  rw [one_mulVec, ← height_smul_invariant_reduction_valuation_roth v (inv_ne_zero v0)]
  refine ((composition_height_bound_birational_change (Fin.cons 1 ((v j)⁻¹ • v) : Fin (M + 2) → dual_algebraic_closure_Q) Fin.succ).trans ((compatible_ring_hom_pair.cons_le_sum_pairs _).trans (Finset.sum_le_card_nsmul _ _
    (2 * (M + 1 : ℕ) * (U + (1 : ℕ) * (M + 1 : ℕ))) fun i _ => ?_))).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by linarith)))
  swap
  · rw [Finset.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 subfield_containment_prop) (show (0 : ℝ) ≤ (M + 1) * (M + 1) * (M + 1) by positivity)]
  by_cases i0 : v i = 0
  · refine le_trans ?_ (show (0 : ℝ) ≤ _ by positivity)
    have := height_pow_reduction_valuation_roth ![1, (0 : dual_algebraic_closure_Q)] 2
    rw [show (fun i => ![1, (0 : dual_algebraic_closure_Q)] i ^ 2) = ![1, 0] from funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)] at this
    rw [Pi.smul_apply, i0, smul_zero]
    push_cast at this
    linarith
  have x0 : ∀ i, v i ≠ 0 → (B *ᵥ x) i ≠ 0 := fun i a => right_ne_zero_of_mul ((e i).symm.trans_ne a)
  let ν : Fin 2 × Fin (M + 1) → affine_space_over_algebraic_closure_polynomial_degree_height_tower M := fun u => if u = (0, j) then x else if u = (1, i) then z else y u.2
  have n : ∀ k, ν (0, k) = (if k = j then x else y k) ∧ ν (1, k) = (if k = i then z else y k) ∧
      ν (Equiv.swap (0, j) (1, i) (0, k)) = (if k = j then z else y k) ∧ ν (Equiv.swap (0, j) (1, i) (1, k)) = if k = i then x else y k :=
    fun k => ⟨by simp [ν], by simp [ν], by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have t := det _ 1 (g.submatrix (Equiv.funUnique _ _) (Equiv.funUnique _ _)) (fun _ => ν) (fun _ => Equiv.swap (0, j) (1, i)) U
    (by rwa [det_submatrix_equiv_self]) (fun l => by
      simp only [Fin.forall_fin_two, n, adjugate_times_eval]
      exact ⟨⟨x0 j v0, total_scale j⟩, total_scale i, x0 i i0⟩) (by linarith) fun u => by
      rw [submatrix_mulVec_equiv]
      refine (composition_height_bound_birational_change _ _).trans (le_trans (le_of_eq ?_) (low (ν (u 0)) ?_))
      · exact congrArg (fun w => weighted_sum_sieve_parameters_and_approximation (g *ᵥ w)) (funext fun l => Fin.prod_univ_one _)
      · simp only [ν]
        split_ifs
        exacts [hx, D.P_monotone_decreasing (by omega) term_one_x, D.P_monotone_decreasing (by omega) (parameter_y_at_least_one _).1]
  simp only [Fin.prod_univ_two, n, adjugate_times_eval, Fin.sum_univ_one] at t
  refine le_trans (le_of_eq ?_) t
  rw [← height_smul_invariant_reduction_valuation_roth _ (mul_ne_zero (x0 j v0) (total_scale i))]
  refine congrArg weighted_sum_sieve_parameters_and_approximation (funext (Fin.forall_fin_two.2 ⟨mul_one _, ?_⟩))
  show (B *ᵥ x) j * (B *ᵥ z) i * ((v j)⁻¹ * v i) = (B *ᵥ z) j * (B *ᵥ x) i
  rw [e i, e j, mul_inv, inv_inv, mul_mul_mul_comm, mul_left_comm ((B *ᵥ x) j), mul_inv_cancel₀ (x0 j v0), mul_one,
    mul_inv_cancel_left₀ (total_scale i)]

end parametrization_bound_main_framework.G
