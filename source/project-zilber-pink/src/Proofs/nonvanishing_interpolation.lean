import Proofs.linear_form_interpolation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.K
open Matrix MvPolynomial W W.weighted_homogeneous_constructions A Filter Topology

variable {D : data_bundle_almost_complex_lattice_automorphic} {M w r Δ Y : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {y : vec_2 D.n ℝ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ}
  {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : vec_2 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem ext_galois_basis (E : embedding_data_automorphic_transfer_framework D M w z Δ) (k : ℕ) : ∃ ρ ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ derivation_as_end D, ∃ x : vec_2 D.n ℝ → Fin ρ → ℂ,
    (∀ i, D.symplectic_change_of_basis M k (x · i)) ∧ ∀ f, D.symplectic_change_of_basis M k f → ∃ a : Fin ρ → ℂ, ∀ y ∈ D.X, f y = ∑ i, a i * x y i := by
  obtain ⟨ρ, h, I, ⟨J, left_kernel_of_one_minus_eps⟩, h1⟩ := bounded_independent_columns_decomposition (fun (y : D.X) (f : {f // D.symplectic_change_of_basis M k f}) => f.1 y) _
    fun n J => E.dim M k n _ E.pos.2.1 fun i => (J i).2
  exact ⟨ρ, h, fun y i => (J i).1 y, fun i => (J i).2, fun f hf => (h1 J left_kernel_of_one_minus_eps ⟨f, hf⟩).imp fun a ha y hy => ha ⟨y, hy⟩⟩
variable (c : local_chart_structure_nonvanishing_interpolation D β cd) (E : embedding_data_automorphic_transfer_framework D M w z Δ)
include c E
theorem local_chart_structure_nonvanishing_interpolation.lift_preserves_property_probabilistic_independence_bounds [Fintype σ] (bs : divisibility_base_property) (bounded_of_succ : generic_point_dense_in_prime_variety_smoothness_elimination_density_2) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (sd : dense_nondegenerate_coefficients_smoothness_elimination_density_2) (S : automorphic_data_structure_automorphic_equivariance_bounds M w z wt u ι) (hd : filtered_ring_structure_witt_verschiebung_filtration D.X wt u (derivation_as_end D) Y)
    (w_is_grade_zero : ∀ o, 0 < wt o) {lam : ℂ} (p_adic_prime_nonzero : lam ≠ 0) (G : (Fin (derivation_as_end D + 1) → Fin r → ℂ) → MvPolynomial σ ℂ)
    (hG : ∀ A, IsWeightedHomogeneous wt (G A) (w * (derivation_as_end D + 1) + 1) ∧ ∀ y ∈ D.X, eval (u y) (G A) = lam * taylor_determinant D β (sc_from_ack_two z A) y ^ w)
    (N : ℕ) (hN : ∑ o, Y * (derivation_as_end D + 1) ^ derivation_as_end D * (Y * (derivation_as_end D + 1) ^ derivation_as_end D * (w * (derivation_as_end D + 1) + 1)) * wt o < N)
    (hm : w * (derivation_as_end D + 1) + 1 ≤ N) (hy : y ∈ D.X) : ∃ q : MvPolynomial (Fin (derivation_as_end D + 1) × Fin r) ℂ, q ≠ 0 ∧
      q.totalDegree ≤ Y * (N + 1) ^ derivation_as_end D * (w * (derivation_as_end D + 1) + 2) ∧ ∀ A : Fin (derivation_as_end D + 1) → Fin r → ℂ, eval A.uncurry q ≠ 0 →
        ∀ v ∈ polynomial_closure D.X wt u, (∀ j, ∑ i, A j i * v (ι i) = sc_from_ack_two z A y j) → eval v (G A) = 0 → ∀ i, v (ι i) = 0 := by
  obtain ⟨A, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := c.exists_matrix_with_nonvanishing_diagonal E pr sd hy
  have h0 := subalgebra_containment E E.pos.2.1 S a1
  let g : (Fin (derivation_as_end D + 1) × Fin r → ℂ) → Option (Fin (derivation_as_end D + 1)) → MvPolynomial σ ℂ := fun a o => o.elim (G a.curry) fun j =>
    C (sc_from_ack_two z a.curry y 0) * height_inv_real_le_two ι (a.curry j) - C (sc_from_ack_two z a.curry y j) * height_inv_real_le_two ι (a.curry 0)
  have hg : ∀ a o, IsWeightedHomogeneous wt (g a o) (option_degree_weight (w * (derivation_as_end D + 1) + 1) o) := fun a o => by
    cases o
    exacts [(hG _).1, ((S.height_inv_real_le_two _).C_mul _).sub ((S.height_inv_real_le_two _).C_mul _)]
  have hk : ∀ o : Option (Fin (derivation_as_end D + 1)), option_degree_weight (w * (derivation_as_end D + 1) + 1) o ≤ N := fun o => by
    cases o
    exacts [hm, le_trans (Nat.le_add_left _ _) hm]
  have log_house := fun (j : Fin (derivation_as_end D + 1)) (x : Fin r → ℂ) => linear_form_is_homogeneous_nonvanishing_interpolation (Prod.mk j) x
  obtain ⟨n, n1, H, h1, h2, -, h3⟩ := c.base_case_zero_index E S hd h0 (hG A).1
  have hp : eval (fun o : Option _ => o.elim 0 (Fin.cons 1 0 : Fin (derivation_as_end D + 1) → ℂ)) H ≠ 0 := fun hp => by
    obtain ⟨v, v1, v2, v3⟩ := h3 _ hp
    obtain ⟨x, hx, l, rfl⟩ := c.eval_at_o bs bounded_of_succ E S (S.height_inv_real_le_two (A 0)) (by simpa only [eval_comp_matrix_hom, S.eq] using a3) v1
      (by rw [eval_comp_matrix_hom, v3]; exact one_ne_zero)
    have bound_g_by_beta_J : ∀ j, l * sc_from_ack_two z A x j = (Fin.cons 1 0 : Fin (derivation_as_end D + 1) → ℂ) j := fun j => by
      simpa only [S.one, S.eq, pow_one, Finset.mul_sum, mul_left_comm l, Option.elim_some] using v3 j
    have height_one_spectrum_at_five := mul_ne_zero_iff.1 ((bound_g_by_beta_J 0).trans_ne one_ne_zero)
    refine mul_ne_zero (pow_ne_zero _ height_one_spectrum_at_five.1) ?_ ((scaled_power_adjoin_integral.scaling (RingHom.id ℂ) (hG A).1 l (u x)).symm.trans v2)
    exact ((hG A).2 x hx).trans_ne (mul_ne_zero p_adic_prime_nonzero (pow_ne_zero _ (a_le_t_minus_invR_times_J_with_Q x hx (fun j =>
      (mul_eq_zero.1 (bound_g_by_beta_J j.succ)).resolve_left height_one_spectrum_at_five.1) height_one_spectrum_at_five.2)))
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := cocycle_ray_open hd g _ hg (w * (derivation_as_end D + 1) + 2) (fun x hx o => by
    cases o with
    | none =>
      refine ⟨C lam * (∑ J : Fin (derivation_as_end D + 1) → Fin r, C (taylor_determinant D β (fun x => z x ∘ J) x) * ∏ j, X (j, J j)) ^ w,
        (((IsHomogeneous.sum _ _ (∑ _j : Fin (derivation_as_end D + 1), 1) fun J _ => (IsHomogeneous.prod _ _ _ fun j _ =>
          isHomogeneous_X ℂ _).C_mul _).pow w).C_mul _).totalDegree_le.trans (by simp [mul_comm]), fun a => ?_⟩
      rw [show eval (u x) (g a none) = _ from (hG _).2 x hx, c.determinant_expansion_of_linear_combination (fun i => (E.theta_specialization i).1.1) _ hx]
      simp [mul_comm]
    | some j => exact ⟨_, (((log_house 0 (z y)).mul (log_house j (z x))).sub ((log_house j (z y)).mul (log_house 0 (z x)))).totalDegree_le.trans (by omega),
        fun a => by simp [g, eval_comp_matrix_hom, S.eq, mul_comm]⟩) N hk A.uncurry (adic_cover_finite_subcover _ _ N (fun o => by
    obtain ⟨n', shift_two, H', h4, h5, -⟩ := c.base_case_zero_index E S hd h0 (isWeightedHomogeneous_X ℂ wt o)
    have := multiplicative_map_preserves_nilpotent (Ideal.span (Set.range fun p => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X wt u (g A.uncurry p))) h1 (alg_hom_aeval_option_commute _ ((h2 H).2 dvd_rfl))
      (Ideal.subset_span ⟨none, rfl⟩) (fun j => Ideal.subset_span ⟨some j.succ, by
        show approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X wt u (C (sc_from_ack_two z A y 0) * height_inv_real_le_two ι (A j.succ) - C (sc_from_ack_two z A y j.succ) * height_inv_real_le_two ι (A 0)) = _
        rw [a2]; simp⟩) hp
      (h4.nat_poly_bound_growth_bound_predicates (w_is_grade_zero o) _ _ (alg_hom_aeval_option_commute _ ((h5 H').2 dvd_rfl)))
    rw [← pow_mul] at this
    exact Ideal.pow_mem_of_pow_mem _ this (Nat.mul_le_mul shift_two (Nat.mul_le_mul_right _ n1))) hN)
  refine ⟨q, fun e => q_bracket_bound (by rw [e, map_zero]), pm_identity, fun B hB v v1 v2 v3 i => ?_⟩
  have h4 : IsWeightedHomogeneous wt (X (ι i) ^ N : MvPolynomial σ ℂ) N := by simpa using (S.x i).pow N
  obtain ⟨a, bound_iterated, k_leq_R_bound⟩ := comp (hg _) h4 hk (ev_negation_identity _ hB _ h4)
  have h5 := weighted_homogeneous_vanishes_on_zero_set (h4.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun p _ => Nat.sub_add_cancel (hk p) ▸
    (bound_iterated p).mul (hg B.uncurry p))) (fun x hx => by rw [map_sub, k_leq_R_bound x hx]; simp) v1
  rw [map_sub, map_sum, Finset.sum_eq_zero fun p _ => ?_, sub_zero, map_pow, eval_X] at h5
  · exact eq_zero_of_pow_eq_zero h5
  · rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    cases p
    · exact v3
    · show eval v (C _ * height_inv_real_le_two ι (B _) - C _ * height_inv_real_le_two ι (B 0)) = 0
      rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_comp_matrix_hom, eval_comp_matrix_hom, v2, v2]
      exact sub_eq_zero.2 (mul_comm _ _)
theorem local_chart_structure_nonvanishing_interpolation.section_value_nonzero {A : Fin (derivation_as_end D + 1) → Fin r → ℂ} (h : symmetric_matrix_def z A) (hy : y ∈ D.X) : sc_from_ack_two z A y ≠ 0 := by
  refine fun e => zeta_one_nonzero E hy (funext fun i => ?_)
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.base_case_zero_index E (frobenius_lift_one E) (degree_2 E E.pos.2.1 E.pos.2.2.2.1 (frobenius_lift_one E).theta_specialization le_rfl)
    (subalgebra_containment E E.pos.2.1 (frobenius_lift_one E) h) ((frobenius_lift_one E).x i)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h1.nat_poly_bound_growth_bound_predicates one_pos _ _ ((h2 _ H h1.hom).2 dvd_rfl y hy))
  rw [e, eval_X] at ha
  exact eq_zero_of_pow_eq_zero (ha.symm.trans (by simp))
def coercion_difference {R : Type} [Semiring R] (e : ℕ) (Y : R) : R :=
  Y * ((Y + Y * Y) * (Y * (e + 1) ^ e * (Y * (e + 1) ^ e * Y)) + Y + 1) ^ e * (Y + 1)
set_option maxHeartbeats 800000 in
theorem local_chart_structure_nonvanishing_interpolation.of_entries (bs : divisibility_base_property) (bounded_of_succ : generic_point_dense_in_prime_variety_smoothness_elimination_density_2) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (sd : dense_nondegenerate_coefficients_smoothness_elimination_density_2) {lam : ℂ} (p_adic_prime_nonzero : lam ≠ 0) (one_le_y_x : Δ * M ^ D.n ^ 2 * w ^ derivation_as_end D ≤ Y)
    (y2 : w * (derivation_as_end D + 1) + 1 ≤ Y) (h_zero_set_cover : r ≤ Y) (def_delta_weighted_term : Δ * M ^ D.n ^ 2 * (w * (w * (derivation_as_end D + 1) + 1) + 1) ^ derivation_as_end D ≤ Y)
    (Ξ : Finset (vec_2 D.n ℝ)) (h_stabilizer_15 : ↑Ξ ⊆ D.X) : ∃ A : Fin (derivation_as_end D + 1) → Fin r → ℕ, (∀ j i, A j i ≤ (Ξ.card + 1) * coercion_difference (derivation_as_end D) Y) ∧
      symmetric_matrix_def z (fun j i => A j i) ∧ ∃ n ≤ Y * (derivation_as_end D + 1) ^ derivation_as_end D, ∃ H, monic_weighted_homogeneous_structure (w * (derivation_as_end D + 1) + 1) n H ∧
      (∀ j F, IsWeightedHomogeneous (option_degree_weight (w * (derivation_as_end D + 1) + 1)) F j → ((∀ y ∈ D.X, eval (fun o : Option _ =>
        o.elim (lam * taylor_determinant D β (sc_from_ack_two z fun j i => A j i) y ^ w) (sc_from_ack_two z (fun j i => A j i) y)) F = 0) ↔ H ∣ F)) ∧
      ∀ y ∈ Ξ, eval (fun o : Option _ => o.elim 0 (sc_from_ack_two z (fun j i => A j i) y)) H ≠ 0 := by
  obtain ⟨ρ, r1, x, x1, c0_prime_bound⟩ := ext_galois_basis E (w * (w * (derivation_as_end D + 1) + 1))
  have S : automorphic_data_structure_automorphic_equivariance_bounds M w z (Sum.elim 1 fun _ => w * (derivation_as_end D + 1) + 1) (fun y => Sum.elim (z y) (x y)) .inl :=
    ⟨fun o => by cases o; exacts [(frobenius_lift_one E).theta_specialization _, x1 _], fun _ => rfl, fun _ _ => rfl⟩
  have hd := degree_2 E E.pos.2.1 E.pos.2.2.2.1 S.theta_specialization one_le_y_x
  choose a ha using fun A => c0_prime_bound _ (bounded_fn_smul lam (power_of_bounded_function_q_submodule_and_formal_series (composed_map_symplectic_at_scaled_weight pr E c.bs A) w))
  have hG : ∀ A, IsWeightedHomogeneous (Sum.elim 1 fun _ => w * (derivation_as_end D + 1) + 1) (height_inv_real_le_two (Sum.inr : _ → Fin r ⊕ _) (a A))
      (w * (derivation_as_end D + 1) + 1) ∧ ∀ y ∈ D.X, eval (Sum.elim (z y) (x y)) (height_inv_real_le_two .inr (a A)) = lam * taylor_determinant D β (sc_from_ack_two z A) y ^ w := fun A =>
    ⟨IsWeightedHomogeneous.sum _ _ _ fun i _ => (isWeightedHomogeneous_X ℂ _ (Sum.inr i)).C_mul _,
      fun y hy => (eval_comp_matrix_hom _ _).trans (ha A y hy).symm⟩
  generalize hn : Y * (derivation_as_end D + 1) ^ derivation_as_end D = n₀
  have e1 : coercion_difference (derivation_as_end D) Y = Y * ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y + 1) ^ derivation_as_end D * (Y + 1) := by rw [← hn]; rfl
  have covering_property_fast_growing_bounds_algebraic : 0 < Y := by omega
  choose! q q0 q_bracket_bound pm_identity using fun y hy => c.lift_preserves_property_probabilistic_independence_bounds E bs bounded_of_succ pr sd S hd (fun o => by cases o <;> simp) p_adic_prime_nonzero _ hG
    ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y) (by
      rw [← Finset.mul_sum, hn, mul_comm]
      refine lt_add_of_le_of_pos (Nat.mul_le_mul ?_ (by gcongr)) covering_property_fast_growing_bounds_algebraic
      simpa using add_le_add h_zero_set_cover (Nat.mul_le_mul (r1.trans def_delta_weighted_term) y2)) (by omega) (y := y) hy
  obtain ⟨A₀, h0⟩ := c.interpolation_exists E
  obtain ⟨p, p0, p1, p2⟩ := c.nonvanishing_polynomial_existence_nonvanishing_interpolation E one_le_y_x h0
  obtain ⟨A, a1, a2⟩ := scaled_product_sum _ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y hy => q0 y (h_stabilizer_15 hy))
    fun e : p = 0 => p0 (by rw [e, map_zero]))
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at a2
  have proper_subgroup_existence := p2 (fun j i => A (j, i)) a2.2
  obtain ⟨n, n1, H, h1, -, h2, h3⟩ := c.base_case_zero_index E S hd (subalgebra_containment E E.pos.2.1 S proper_subgroup_existence) (hG fun j i => A (j, i)).1
  refine ⟨A.curry, fun j i => (a1 _).trans ((totalDegree_mul _ _).trans ?_), proper_subgroup_existence, n, hn ▸ n1, H, h1, fun j F hF =>
    Iff.trans (forall₂_congr fun y hy => by rw [(hG _).2 y hy]; rfl) (h2 j F hF), fun y hy h => ?_⟩
  · rw [add_mul, one_mul, e1]
    refine add_le_add ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun y hy => (q_bracket_bound y (h_stabilizer_15 hy)).trans
      (Nat.mul_le_mul_left _ (by omega)))) (p1.trans ?_)
    rw [hn]
    have := Nat.mul_le_mul (h_zero_set_cover.trans (Nat.le_add_right Y (Y * Y)))
      ((Nat.le_mul_self n₀).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ covering_property_fast_growing_bounds_algebraic)))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
  · obtain ⟨v, v1, v2, v3⟩ := h3 _ h
    have hy' : y ∈ D.X := h_stabilizer_15 (Finset.mem_coe.2 hy)
    have bound_g_by_beta_J : ∀ j, ∑ i, (A (j, i) : ℂ) * v (Sum.inl i) = sc_from_ack_two z (fun j i => (A (j, i) : ℂ)) y j := v3
    have h4 := pm_identity y hy' (fun j i => (A (j, i) : ℂ)) (a2.1 y hy) v v1 bound_g_by_beta_J v2
    have h5 := c.section_value_nonzero E proper_subgroup_existence hy'
    exact h5 (funext fun j => (bound_g_by_beta_J j).symm.trans (Finset.sum_eq_zero fun i _ => by rw [h4 i, mul_zero]))
def le_two_pow_T (e : ℕ) (Y L B : ℝ) : ℝ := (Y + 1) * block_matrix_assembly e (Y * (e + 1) ^ e) Y (Y * ((e + 1) * (L + 2 * coercion_difference e Y * Y) + B)) +
  (L + 2 * coercion_difference e Y * Y) + Y * (e + 1) ^ e * Y
theorem local_chart_structure_nonvanishing_interpolation.p_adic_lift_bound (bs : divisibility_base_property) (bounded_of_succ : generic_point_dense_in_prime_variety_smoothness_elimination_density_2) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (sd : dense_nondegenerate_coefficients_smoothness_elimination_density_2) (block_to_move_alt : function_growth_property) {lam : ℂ} {Q : ℕ} {B : ℝ} (e_base_sequence : 0 ≤ B)
    (hL : transfer_structure_linear_algebra_transfer D M w z β lam Q B) (one_le_y_x : Δ * M ^ D.n ^ 2 * w ^ derivation_as_end D ≤ Y) (y2 : w * (derivation_as_end D + 1) + 1 ≤ Y) (h_zero_set_cover : r ≤ Y)
    (def_delta_weighted_term : Δ * M ^ D.n ^ 2 * (w * (w * (derivation_as_end D + 1) + 1) + 1) ^ derivation_as_end D ≤ Y) (hQ : Y * (Y * (derivation_as_end D + 1) ^ derivation_as_end D * Y) ≤ Q)
    (Ξ : Finset (vec_2 D.n ℝ)) (h_stabilizer_15 : ↑Ξ ⊆ D.X) {B' : ℝ} (hB : le_two_pow_T (derivation_as_end D) Y (Real.log (1 + Ξ.card)) B ≤ B') :
    ∃ s 𝔇, refined_local_solution_data D z Ξ B' s 𝔇 ∧ (∃ h, special_element_condition_special_element_closure_congruence D β M w s 𝔇 h) ∧ ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B' d ∧
      structure_ambient_group_axioms D.X B' (w * (derivation_as_end D + 1) + 1) (fun y => d * (lam * taylor_determinant D β s y ^ w)) s := by
  classical
  obtain ⟨-, p_adic_prime_nonzero, S, s1, s2⟩ := hL
  obtain ⟨A, a1, proper_subgroup_existence, n, n1, H, h1, h2, h3⟩ := c.of_entries E bs bounded_of_succ pr sd p_adic_prime_nonzero one_le_y_x y2 h_zero_set_cover def_delta_weighted_term (insert D.y₀ Ξ)
    (by rw [Finset.coe_insert]; exact Set.insert_subset matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V h_stabilizer_15)
  have w_is_grade_zero := E.pos.2.2.2.1
  have lift_map_x : w ≤ Y := (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_of_succ_le y2)
  have eigenvalue_condition_pullback : (1 : ℝ) ≤ Y := by exact_mod_cast w_is_grade_zero.trans_le lift_map_x
  have h_zero_smul : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  rw [le_two_pow_T, show coercion_difference (derivation_as_end D) (Y : ℝ) = (coercion_difference (derivation_as_end D) Y : ℕ) by simp [coercion_difference], show (Y : ℝ) * (derivation_as_end D + 1) ^ derivation_as_end D =
    (Y * (derivation_as_end D + 1) ^ derivation_as_end D : ℕ) by simp] at hB
  generalize coercion_difference (derivation_as_end D) Y = δ at a1 hB
  generalize hB1 : Real.log (1 + Ξ.card) + 2 * δ * Y = B₁ at hB
  have bound_iterated : 0 ≤ B₁ := by rw [← hB1]; positivity
  have a2 : ∀ j, ∑ i, |((A j i : ℤ) : ℝ)| ≤ Real.exp B₁ := fun j => by
    have : ∑ i, A j i ≤ (1 + Ξ.card) * (2 * δ * Y) :=
      calc _ ≤ r * (2 * (1 + Ξ.card) * δ) := (Finset.sum_le_card_nsmul _ _ (2 * (1 + Ξ.card) * δ) fun i _ => (a1 j i).trans
            (Nat.mul_le_mul_right _             (by have := Finset.card_insert_le D.y₀ Ξ; omega))).trans (by simp)
        _ ≤ Y * (2 * (1 + Ξ.card) * δ) := Nat.mul_le_mul_right _ h_zero_set_cover
        _ = _ := by ring
    rw [← hB1, Real.exp_add, Real.exp_log (by positivity)]
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact le_trans (by exact_mod_cast this) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (2 * δ * Y))) (by positivity))
  generalize etale_lifting_3 : (Y : ℝ) * ((derivation_as_end D + 1) * B₁ + B) = B₂ at hB
  have k_leq_R_bound : B₁ + B ≤ B₂ := by
    have : 0 ≤ derivation_as_end D * B₁ := by positivity
    rw [← etale_lifting_3]
    exact le_trans (by linarith) (le_mul_of_one_le_left (by positivity) eigenvalue_condition_pullback)
  set s := sc_from_ack_two z fun j i => (A j i : ℂ) with hs
  have fs : ∀ j, D.symplectic_change_of_basis M w (s · j) := linear_map_component_symplectic_property E _
  have twist_map : D.symplectic_change_of_basis M (w * (derivation_as_end D + 1) + 1) (taylor_determinant D β s) := composed_map_symplectic_at_scaled_weight pr E c.bs _
  have constraint_function := bounded_fn_smul lam (power_of_bounded_function_q_submodule_and_formal_series twist_map w)
  have submatrix_2 : ∀ k a, D.symplectic_change_of_basis M (w * k) a → (∀ y ∈ S, ∀ l, (∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (l * z y i)) → (∀ J, bounded_integral_element_conjecture_hypothesis_coercions B (l ^ (w * (derivation_as_end D + 1) + 1) *
      (lam * taylor_determinant D β (fun x => z x ∘ J) y ^ w))) → bounded_integral_element_conjecture_hypothesis_coercions B₂ (l ^ k * a y)) → theta_function_properties_trace_identities_and_valuation_bounds D.X (option_degree_weight k) (fun y o => o.elim (a y) (s y)) (derivation_as_end D) Y
        (Y * (derivation_as_end D + 1) ^ derivation_as_end D * Y) B₂ := fun k a ha h => by
    refine c.submatrix_2 E E.pos.2.1 w_is_grade_zero (fun o => ?_) s1 ((Nat.mul_le_mul_right _ lift_map_x).trans hQ) (fun y hy => ?_) one_le_y_x
    · cases o
      exacts [ha, (mul_one w).symm ▸ fs _]
    · obtain ⟨l, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := s2 y hy
      refine ⟨l, l1, fun o => ?_⟩
      cases o with
      | none => exact h y hy l choice_q_H_pi_bound m_divisible_by_three
      | some j =>
        have := matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.linear_combination_of_evaluations Finset.univ (fun i => (A j i : ℤ)) _ (fun i _ => choice_q_H_pi_bound i) (a2 j)) k_leq_R_bound
        simpa [hs, Finset.mul_sum, mul_left_comm] using this
  obtain ⟨d, d0, d1, d2, d3⟩ := main_result_23 (submatrix_2 _ _ constraint_function fun y hy l _ m_divisible_by_three => by
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ (w * (derivation_as_end D + 1) + 1) * lam) w_is_grade_zero
    have := matrix_determinant_and_nullspace.pow (matrix_determinant_and_nullspace.linear_combination_of_evaluations (B' := (derivation_as_end D + 1 : ℕ) * B₁) Finset.univ (fun J : Fin (derivation_as_end D + 1) → Fin r => ∏ j, (A j (J j) : ℤ))
      (fun J => ζ * taylor_determinant D β (fun x => z x ∘ J) y) (fun J _ => root_bound w_is_grade_zero e_base_sequence (by rw [mul_pow, hζ, mul_assoc]; exact m_divisible_by_three J)) (by
        simp only [Int.cast_prod, Finset.abs_prod]
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun j i => |((A j i : ℤ) : ℝ)|, Real.exp_nat_mul]
        exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => a2 j).trans (by simp))) w
    rw [← mul_assoc, ← hζ, ← mul_pow, hs, c.determinant_expansion_of_linear_combination (fun i => (E.theta_specialization i).1.1) _ (s1.1 hy), Finset.mul_sum]
    refine matrix_determinant_and_nullspace.mono (by simpa [mul_left_comm] using this) ?_
    rw [← etale_lifting_3]
    gcongr) (by linarith) h1 n1 y2 le_rfl h2
  have hz : ∀ i, ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions (block_matrix_assembly (derivation_as_end D) (Y * (derivation_as_end D + 1) ^ derivation_as_end D : ℕ) Y B₂) d ∧
      structure_ambient_group_axioms D.X (block_matrix_assembly (derivation_as_end D) (Y * (derivation_as_end D + 1) ^ derivation_as_end D : ℕ) Y B₂) 1 (fun y => d * z y i) s := fun i => by
    obtain ⟨n', shift_two, H', h4, -, h5, -⟩ := c.base_case_zero_index E (frobenius_lift_one E) (degree_2 E E.pos.2.1 w_is_grade_zero (frobenius_lift_one E).theta_specialization one_le_y_x) (subalgebra_containment E E.pos.2.1 (frobenius_lift_one E) proper_subgroup_existence)
      ((frobenius_lift_one E).x i)
    simp only [eval_X] at h5
    obtain ⟨d, a, b, e, -⟩ := main_result_23 (submatrix_2 1 _ ((frobenius_lift_one E).theta_specialization i) fun y _ l choice_q_H_pi_bound _ => matrix_determinant_and_nullspace.mono (by simpa using choice_q_H_pi_bound i) (by linarith))
      (by linarith) h4 shift_two (w_is_grade_zero.trans_le lift_map_x) le_rfl h5
    exact ⟨d, a, b, e⟩
  choose t t0 t1 t2 using hz
  have shift_two : ((n * (w * (derivation_as_end D + 1) + 1) : ℕ) : ℝ) ≤ (Y * (derivation_as_end D + 1) ^ derivation_as_end D : ℕ) * Y := by exact_mod_cast Nat.mul_le_mul n1 y2
  have card_le_two_pow_T : 0 ≤ block_matrix_assembly (derivation_as_end D) (Y * (derivation_as_end D + 1) ^ derivation_as_end D : ℕ) Y B₂ := by
    have : 0 ≤ B₂ := by linarith
    rw [block_matrix_assembly]; positivity
  generalize block_matrix_assembly (derivation_as_end D) (Y * (derivation_as_end D + 1) ^ derivation_as_end D : ℕ) Y B₂ = B₄ at hB d1 d2 d3 t1 t2 card_le_two_pow_T
  have degree_triple := (Nat.cast_nonneg _).trans shift_two
  have le_two_pow_T : 0 ≤ Y * B₄ := by positivity
  have sum_bounded_by_next_growth : ∀ U : Finset (Fin r), bounded_integral_element_conjecture_hypothesis_coercions (Y * B₄) (∏ i ∈ U, t i) := fun U => matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.height_prod_le U t _ fun i _ => t1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (U.card_le_univ.trans (by simpa using h_zero_set_cover))) card_le_two_pow_T)
  have opaque_implication_3 : ∀ i, structure_ambient_group_axioms D.X B' 1 (fun y => (∏ i, t i) * z y i) s := fun i => by
    simp only [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact dim_monotone_in_subspace (scaling_preserves_vanishing_bound (t2 i) (sum_bounded_by_next_growth _)) (by linarith)
  have implies_four_properties := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => t0 i
  have ev : ∀ x, eval x (C d * (optionEquivLeft ℂ _ H).coeff 0) ≠ 0 ↔ eval (fun o : Option _ => o.elim 0 x) H ≠ 0 := fun x => by
    rw [map_mul, eval_C, eval_optionEquivLeft_coeff_zero, mul_ne_zero_iff_left d0]
  have hh := (h1.co 0).C_mul d
  have height_of_evaluation := hh.totalDegree fun e => (ev _).2 (h3 _ (Finset.mem_insert_self _ _)) (by rw [e, map_zero])
  have h4 := (h2 _ H h1.hom).2 dvd_rfl
  refine ⟨s, C d * (optionEquivLeft ℂ _ H).coeff 0, ⟨⟨fun j i => A j i, fun j i => (Finset.single_le_sum (f := fun i =>
    |((A j i : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ((a2 j).trans (Real.exp_le_exp.2 (by linarith))),
    fun y => funext fun j => Finset.sum_congr rfl fun i _ => congrArg (· * _) (Int.cast_natCast _).symm⟩, ⟨_, implies_four_properties, matrix_determinant_and_nullspace.mono (sum_bounded_by_next_growth _) (by linarith), opaque_implication_3⟩,
    by rw [height_of_evaluation]; exact shift_two.trans (by linarith), height_of_evaluation.symm ▸ hh, fun μ => ?_, fun y hy => (ev _).2 (h3 y (Finset.mem_insert_of_mem hy)),
    ?_⟩, ?_, d, d0, matrix_determinant_and_nullspace.mono d1 (by linarith), dim_monotone_in_subspace d2 (by linarith)⟩
  · rw [coeff_C_mul, optionEquivLeft_coeff_coeff]
    exact matrix_determinant_and_nullspace.mono (d3 _) (by linarith)
  · simp only [ev]
    refine c.diophantine_union block_to_move_alt E fs (by omega) constraint_function (c.asymptotic_decay_of_linear_combination E _ lam) (fun y _ h => by simp [h, w_is_grade_zero.ne']) H (fun y hy l => ?_)
      (C := Real.exp B' / ‖∏ i, t i‖) (by positivity) fun y hy => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    · refine Eq.trans (congrArg (fun x => eval x H) (funext fun o => ?_))
        ((scaled_power_adjoin_integral.scaling (RingHom.id ℂ) h1.hom l _).trans (mul_eq_zero_of_right _ (h4 y hy)))
      cases o <;> simp
    · obtain ⟨P, -, -, p1, p2⟩ := opaque_implication_3 i
      rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 implies_four_properties), ← norm_mul, ← pow_one ‖s y‖]
      exact p2 (RingEquiv.refl ℂ) _ _ (p1 y hy)
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w_is_grade_zero.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.pos.ne'
    refine ⟨_, c.bs, ⟨_, bounded_fn_mul (bounded_fn_smul (-d * lam) (power_of_bounded_function_q_submodule_and_formal_series twist_map w)) (bounded_fn_sum (k := (w + 1) * (n * ((w + 1) * (derivation_as_end D + 1) + 1)))
      (Finset.range (n + 1))
      (F := fun i y => eval (s y) ((optionEquivLeft ℂ _ H).coeff (i + 1)) * (lam * taylor_determinant D β s y ^ (w + 1)) ^ i) fun i hi => ?_),
      ?_⟩, fun y hy => ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      convert bounded_fn_mul (bounded_fn_weighted_homogeneous_eval (wt := 1) (fun j => (mul_one (w + 1)).symm ▸ fs j) (h1.co (i + 1))) (power_of_bounded_function_q_submodule_and_formal_series constraint_function i) using 1
      rw [show i + j + 1 - (i + 1) = j by omega]
      ring
    · rw [height_of_evaluation, Nat.sub_zero]
      ring
    · have h5 := (opt (s y) _ H).trans (h4 y hy)
      rw [Polynomial.eval₂_eq_sum_range, h1.deg, Finset.sum_range_succ', pow_zero, mul_one] at h5
      rw [map_mul, eval_C, show eval (s y) _ = _ from eq_neg_of_add_eq_zero_right h5]
      simp only [pow_succ (lam * _), ← mul_assoc, ← Finset.sum_mul]
      show _ * -((∑ i ∈ _, eval (s y) _ * _) * _ * _) = _
      ring

def tail_2 {R : Type} [Semiring R] (n : ℕ) (x : R) : R := x * x ^ n ^ 2 * (x * (x * (n + 1) + 1) + 1) ^ n + (x * (n + 1) + 1)
omit c in
theorem imaginary_matrix_entry_bound {n : ℕ} (hn : D.n ≤ n) (hM : M ≤ Δ) : derivation_as_end D ≤ n ∧ Δ * M ^ D.n ^ 2 * w ^ derivation_as_end D ≤ tail_2 n Δ ∧ w * (derivation_as_end D + 1) + 1 ≤ tail_2 n Δ ∧
    r ≤ tail_2 n Δ ∧ Δ * M ^ D.n ^ 2 * (w * (w * (derivation_as_end D + 1) + 1) + 1) ^ derivation_as_end D ≤ tail_2 n Δ := by
  have h1 : derivation_as_end D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_width _).trans hn)
  obtain ⟨-, M0, -, w_is_grade_zero, h2⟩ := E.pos
  have h3 : w ≤ Δ := by omega
  have h4 : Δ * M ^ D.n ^ 2 * (w * (w * (derivation_as_end D + 1) + 1) + 1) ^ derivation_as_end D ≤ tail_2 n Δ := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hn _))))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (by simp only [Nat.cast_id]; gcongr) _))) (Nat.le_add_right _ _)
  have h5 : Δ * (n + 1) + 1 ≤ tail_2 n Δ := Nat.le_add_left _ _
  have reduction_coordinate_height_dichotomy : Δ ≤ Δ * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨h1, le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)) _)) h4,
    le_trans (by gcongr) h5, by omega, h4⟩
omit c E in
theorem p_adic_lift_bound : goal_e := by
  intro bs lie_main_result pr bounded_of_succ block_to_move_alt sd n
  obtain ⟨k, hk⟩ := equiv_extension_preserves_injectivity (P := fun e c => (∀ x : ℝ, x ≥ 0 → |tail_2 n x * (tail_2 n x * (e + 1) ^ e * tail_2 n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |le_two_pow_T e (tail_2 n x) x x| ≤ (x + 2) ^ c) (fun e => by
    refine Eventually.and (show transcendental_witness _ from ?_) (show transcendental_witness _ from ?_) <;> simp only [le_two_pow_T, block_matrix_assembly, coercion_difference, tail_2] <;>
      with_reducible_and_instances repeat' first | exact transcendental_witness.identity_is_polynomial_growth | exact transcendental_witness.const _ | apply transcendental_witness.add | apply transcendental_witness.mul | apply transcendental_witness.pow) n
  refine ⟨k, fun D r M w z Δ hn hM E β lam B e_base_sequence hL Ξ h_stabilizer_15 => ?_⟩
  obtain ⟨cd, c⟩ := ex lie_main_result hL.1
  obtain ⟨y0_in_domain_X, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := imaginary_matrix_entry_bound E hn hM
  have e1 : ((tail_2 n Δ : ℕ) : ℝ) = tail_2 n (Δ : ℝ) := by simp [tail_2]
  have h_zero_smul : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have zero_pos_def : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.p_adic_lift_bound E bs bounded_of_succ pr sd block_to_move_alt e_base_sequence hL one_le_y_x y2 h_zero_set_cover def_delta_weighted_term ?_ Ξ h_stabilizer_15 (le_trans ?_ ((le_abs_self _).trans ((hk _ y0_in_domain_X).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ y0_in_domain_X).1 _ zero_pos_def)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : tail_2 n (Δ : ℝ) ≤ tail_2 n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [tail_2]
      gcongr <;> linarith
    have h2 : 0 ≤ tail_2 n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize tail_2 n (Δ : ℝ) = a, tail_2 n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [le_two_pow_T, block_matrix_assembly, coercion_difference]
    gcongr <;> linarith

end almost_complex_lattice_automorphic.smoothness_elimination_density.K
