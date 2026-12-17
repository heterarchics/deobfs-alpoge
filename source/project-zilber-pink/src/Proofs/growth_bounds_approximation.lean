import Proofs.eigenvalue_decomposition_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.growth_bounds_and_global_properties
open Matrix Complex Metric MeasureTheory almost_complex_lattice_automorphic almost_complex_lattice_automorphic.local_approximation_and_group_action Filter
open W (height_growth_structure symplectic_structure compatible_subring_structure p_adic_norm_formula)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound coercion_difference real_part_of_2i_mu lie_algebra_padic_definitions domain_regular_axiom gl_n_over_l type_one_condition measure_existence bracket_structure haar_measure_properties)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up image_density_property uniformly_expressible_family integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (bool_flag_fin4 localized_domain_carrier_is_X)
open descent_approximation_framework.Std (bilinear_form_invariance_under_scaling automorphic_data_structure_standard_approximation_transfer finset_inr_univ multiplicative_property_preserved)
open Real (exp_pos exp_le_exp)

theorem le_exp_growth_bounds_and_global_properties (x : ℝ) : x ≤ x.exp := by linarith [Real.add_one_le_exp x]
theorem power_le_exp_large {x : ℝ} (h : 2 ^ 49 ≤ x) : x ^ 16 ≤ x.exp := le_trans (by
  rw [le_div_iff₀ (by positivity), pow_succ x 16]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) h) (by positivity))
    (Real.pow_div_factorial_le_exp x (by linarith) 17)
theorem threshold_growth_bounds {R : ℕ} (h : 8192 ≤ R) : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R ∧ 2 ^ 49 ≤ X 2 R ∧ R ≤ X 2 R := by
  have r : (8192 : ℝ) ≤ R := by exact_mod_cast h
  have a := Real.pow_div_factorial_le_exp (R : ℝ) (by linarith) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at a
  have b : (R + 5 : ℝ) * R ≤ Real.exp R := by nlinarith [mul_le_mul_of_nonneg_right r (sq_nonneg (R : ℝ))]
  have c : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R := (pow_le_pow_left₀ (by positivity) (le_trans (by nlinarith) b) _).trans (by
    rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by exact_mod_cast b))
  exact ⟨c, le_trans ((pow_le_pow_left₀ two_pos.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))) c,
    (le_exp_growth_bounds_and_global_properties _).trans (le_exp_growth_bounds_and_global_properties _)⟩
theorem rational_num_bound {C B : ℝ} {e n k : ℕ} (h : 2 ^ 49 ≤ C) (he : e ≤ C) (hn : n ≤ C) (hk : C.exp.exp.exp ≤ k)
    (hB : B = C * (3 * C * C.exp) * (C ^ 4 * 2)) : ∃ σ δ τ V : ℝ, 0 < σ ∧ δ = C ^ 8 * σ * B ∧ C ^ 9 * δ < 1 ∧ 0 < τ ∧ B * τ ≤ σ ^ 2 ∧
      (C * (C * (B + 2 * C)) ^ 2).exp ≤ V ∧ k * τ ^ 2 = 1 ∧ C.exp * (2 * V * C * δ) + (1 + 3 ^ (e * 2 + 1)) *
        ((8 + 8 * (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1)) * (2 * (C ^ 9 * δ))) * V ≤ 1 / 12 := by
  have C1 : 64 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have a : ∀ i ≤ 15, 64 * C ^ i ≤ C.exp := fun i l => (mul_le_mul_of_nonneg_right C1 (by positivity)).trans
    (((pow_succ' C i).ge.trans (pow_le_pow_right₀ (by linarith) (by omega))).trans (power_le_exp_large h))
  have a0 := a 0 (by omega)
  have a1 := a 1 (by omega)
  have b := power_le_exp_large (h.trans (le_exp_growth_bounds_and_global_properties C))
  have h_log_cubed_2 : C.exp ^ (n ^ 2 + 1) ≤ C.exp.exp := by
    rw [← Real.exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    linarith [a 3 (by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.cast_nonneg hn 2) C0.le]
  have n0_times_c0_cubed_bound : 3 ^ (e * 2 + 1) ≤ C.exp.exp := (pow_le_pow_left₀ three_pos.le (show 3 ≤ Real.exp 2 by
    linarith [Real.add_one_le_exp 2]) _).trans (by rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith))
  generalize C.exp = E at *
  have A_succ2_E1 : 64 ≤ E := by linarith
  have mu_prime_at_base : 0 < E := by linarith
  have g_inverse_lipschitz := exp_le_exp.2 (le_self_pow₀ (show 1 ≤ E by linarith) three_ne_zero)
  have hN := ((pow_le_pow_left₀ (by positivity) (show 4 * (n + 1) * C ^ 9 ≤ E by
    linarith [a 9 (by omega), a 10 (by omega), mul_le_mul_of_nonneg_right hn (pow_pos C0 9).le]) _).trans h_log_cubed_2).trans g_inverse_lipschitz
  have triangular_action_conditions : 0 ≤ (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) := by positivity
  have hV : (C * (C * (B + 2 * C)) ^ 2).exp ≤ (E ^ 3).exp := exp_le_exp.2 (le_trans (b := C * (C * (8 * (C ^ 6 * E))) ^ 2) (by
    gcongr
    · rw [hB]; positivity
    · linarith [mul_le_mul (le_self_pow₀ (show 1 ≤ C by linarith) (show 6 ≠ 0 by omega)) (show 1 ≤ E by linarith) zero_le_one (by positivity)])
      (by linarith [mul_le_mul_of_nonneg_right (a 15 le_rfl) (sq_nonneg E)]))
  have eventually_relation_at_top : (E ^ 3).exp ^ 34 ≤ k := le_trans (by
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.2 (le_trans ((mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)).trans ((pow_succ' E 3).ge.trans
      (pow_le_pow_right₀ (by linarith) (by omega)))) b)) hk
  have e_base_sequence : 0 < B := by rw [hB]; positivity
  have h_bound_76 : B ≤ (E ^ 3).exp := le_trans (b := E ^ 2) (by linarith [mul_le_mul_of_nonneg_right (a 6 (by omega)) mu_prime_at_base.le])
    (((pow_le_pow_right₀ (by linarith) (by omega)).trans b).trans g_inverse_lipschitz)
  have bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound := (le_exp_growth_bounds_and_global_properties E).trans g_inverse_lipschitz
  replace n0_times_c0_cubed_bound := n0_times_c0_cubed_bound.trans g_inverse_lipschitz
  replace a : ∀ i ≤ 15, C ^ i ≤ (E ^ 3).exp := fun i l => by linarith [a i l, pow_pos C0 i]
  clear h_log_cubed_2 g_inverse_lipschitz hk b hB
  generalize (E ^ 3).exp = V, (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) = N at *
  have zero_counting_strip : 4 ≤ V := by linarith
  have kernel_vanishes_on_range_complement : 0 < V := by linarith
  have kappa_injective : (0 : ℝ) < k := (pow_pos kernel_vanishes_on_range_complement _).trans_le eventually_relation_at_top
  obtain ⟨σ, s0, s1⟩ : ∃ σ > 0, V ^ 10 * σ = 1 * V ^ 2 := ⟨(V ^ 8)⁻¹, by positivity, by field_simp⟩
  replace s1 : V ^ 8 * σ = 1 := mul_right_cancel₀ (pow_pos kernel_vanishes_on_range_complement 2).ne' (by linarith)
  obtain ⟨τ, t0, t1⟩ : ∃ τ > 0, (k : ℝ) * τ ^ 2 = 1 :=
    ⟨(√k)⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt kappa_injective.le, mul_inv_cancel₀ kappa_injective.ne']⟩
  have t2 : V ^ 17 * τ ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [mul_le_mul_of_nonneg_right eventually_relation_at_top (sq_nonneg τ)]) zero_le_one).2
  have d1 : C ^ 8 * σ * B ≤ V * σ * V := by gcongr; exact a 8 (by omega)
  have d0 : 0 < C ^ 8 * σ * B := by positivity
  refine ⟨σ, _, τ, V, s0, rfl, ?_, t0, le_of_mul_le_mul_left (a := V ^ 16) ?_ (by positivity), hV, t1, ?_⟩
  · linarith [mul_le_mul (a 9 (by omega)) d1 d0.le kernel_vanishes_on_range_complement.le, nat_poly_bound_growth_bound_predicates zero_counting_strip s0.le (show 3 < 8 by omega)]
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_bound_76 t0.le) (pow_pos kernel_vanishes_on_range_complement 16).le, congrArg (· ^ 2) s1]
  refine le_trans (b := V * (2 * V * V * (V * σ * V)) + (V + V) * ((8 * V + 8 * V) * (2 * (V * (V * σ * V)))) * V) (by
    have := a 9 (by omega)
    gcongr <;> linarith) ?_
  linarith [nat_poly_bound_growth_bound_predicates zero_counting_strip s0.le (show 5 < 6 by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (A_succ2_E1.trans bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound) 2)
    (show 0 ≤ V ^ 6 * σ by positivity)]

variable {D : data_bundle_almost_complex_lattice_automorphic} {gp : gl_n_over_l} {c k R : ℕ} {η : ℝ} {t : Fin 2 → sq_matrix D.n ℝ}
theorem membership_implies_global_property (cn : image_density_property) (tr : lie_algebra_padic_definitions) (gp : gl_n_over_l) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (H : finset_inr_univ c η (bool_flag_fin4 hy) y t) : finset_inr_univ c η D y t :=
    fun k derivation_vanishes_on_k0 Γ Ω ι _ s l f w => by
  have teichmuller_lift_zero_teichmuller_lift_aggregation := localized_domain_carrier_is_X hy
  have gb_result : height_growth_structure (bool_flag_fin4 hy) = height_growth_structure D := by unfold height_growth_structure uniformly_expressible_family; rw [teichmuller_lift_zero_teichmuller_lift_aggregation]; rfl
  have lift_upper_half_plane : symplectic_structure (bool_flag_fin4 hy) = symplectic_structure D := by unfold symplectic_structure; rw [teichmuller_lift_zero_teichmuller_lift_aggregation]
  have inverse_twelve_k_sq : compatible_subring_structure (bool_flag_fin4 hy) = compatible_subring_structure D := by unfold compatible_subring_structure; rw [teichmuller_lift_zero_teichmuller_lift_aggregation]; rfl
  obtain ⟨-, -, -, irreducible_triple_structure, j, delta_x_expansion_sum, delta_eq_difference, h_main_implication, diophantine_approximation_and_covering⟩ := tr (bool_flag_fin4 hy) D (1 : sq_matrix D.n ℝ)
    ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by simp, (one_mulVec y).symm ▸ hy⟩
  simp only [one_mulVec, teichmuller_lift_zero_teichmuller_lift_aggregation] at irreducible_triple_structure h_main_implication diophantine_approximation_and_covering
  have ring_int_embedding : ∀ x ∈ D.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn (bool_flag_fin4 hy)).2.2.2.2
    exact (b x (teichmuller_lift_zero_teichmuller_lift_aggregation.ge m)).1.ne (by rw [← (h_main_implication x m).1, z]; simp)
  have fiber_norm_scaling : ∀ (F F₁ : vec_2 D.n ℝ → ℂ), ∀ x ∈ D.X, F x = F₁ x * j x ^ k → p_adic_norm_formula D k F x = p_adic_norm_formula (bool_flag_fin4 hy) k F₁ x := fun F F₁ x m e => by
    rw [p_adic_norm_formula, p_adic_norm_formula, e, ← (h_main_implication x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have d_dx2 : ∀ a, ∀ x ∈ D.X, f a x = f a x * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ring_int_embedding x m), one_pow, mul_one]
  have uniform_expr_family := fun γ m => ((gp D).2.2.1 _ (w.grp γ m).1).1
  have pair_element : ∀ γ ∈ Γ, ∀ x ∈ D.X, D.twisted_determinant (integer_cast_bound_at_level D γ) x * j x = j (multiplicative_action_instance γ x) * (bool_flag_fin4 hy).twisted_determinant (integer_cast_bound_at_level D γ) x := fun γ m =>
    (diophantine_approximation_and_covering (L.gl_int_to_matrix_R ℝ γ) (L.gl_int_to_matrix_R ℝ γ) ((mul_one _).trans (one_mul _).symm)).2.2 (uniform_expr_family γ m)
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := H k derivation_vanishes_on_k0 Γ Ω ι s l (fun a x => f a x * (j x)⁻¹ ^ k) ⟨by rw [lift_upper_half_plane, gb_result]; exact w.cls, by rw [gb_result]; exact w.den,
    by rw [lift_upper_half_plane, gb_result, inverse_twelve_k_sq]; exact fun h m o a p x q r => (w.fixed_point_approximation_with_spectral_bound h m o a p x q r).imp fun _ b => ⟨b.1, congrArg (· * _) b.2.1, b.2.2⟩,
    by rw [gb_result, teichmuller_lift_zero_teichmuller_lift_aggregation]; exact w.grp, by rw [inverse_twelve_k_sq]; exact w.fin, by
      rw [lift_upper_half_plane]
      refine fun γ a => ⟨(w.eqv γ a).1, (w.eqv γ a).2.1, fun x m => mul_right_cancel₀ (pow_ne_zero k (ring_int_embedding (multiplicative_action_instance γ.1 x)
        ((uniform_expr_family _ γ.2).2 x m.1))) ((d_dx2 _ _ ((uniform_expr_family _ γ.2).2 x m.1)).symm.trans (((w.eqv γ a).2.2 x m).trans ?_))⟩
      rw [mul_right_comm, ← mul_pow, mul_comm _ (j _), show integer_cast_bound_at_level (bool_flag_fin4 hy) γ.1 = integer_cast_bound_at_level D γ.1 from rfl, ← pair_element _ γ.2 x m.1, mul_pow, mul_assoc,
        mul_comm (j x ^ k), ← d_dx2 a x m.1],
    by rw [lift_upper_half_plane]; exact fun a => ⟨multiplicative_property_preserved ((irreducible_triple_structure _).1 (w.extract_witness_from_existential_bounded_field_degree_framework a).1) delta_eq_difference.1 k, fun x m => (fiber_norm_scaling _ _ x m.1 (d_dx2 a x m.1)).ge.trans ((w.extract_witness_from_existential_bounded_field_degree_framework a).2 x m)⟩⟩
  rw [teichmuller_lift_zero_teichmuller_lift_aggregation] at double_submodule_via_product
  rw [lift_upper_half_plane, inverse_twelve_k_sq] at triple_product_of_t_minus_one_is_zero
  refine ⟨fun x => u x * j x ^ k, (irreducible_triple_structure _).2 (multiplicative_property_preserved u1 delta_x_expansion_sum.1 k), fun x m => ⟨(fiber_norm_scaling _ _ x m rfl).trans_le (double_submodule_via_product x m).1, fun γ n => ?_⟩,
    fun a x m o => (fiber_norm_scaling _ _ x m.1 ?_).trans_le (triple_product_of_t_minus_one_is_zero a x m o)⟩
  · beta_reduce
    rw [(double_submodule_via_product x m).2 γ n, mul_right_comm, ← mul_pow, mul_comm _ (j _), show integer_cast_bound_at_level (bool_flag_fin4 hy) γ = integer_cast_bound_at_level D γ from rfl, ← pair_element γ n x m]
    ring
  · simp only [Pi.sub_apply, sub_mul, ← d_dx2 a x m.1]

variable {e : ℕ} {d : Fin 2 → ℕ} {S : multiplicative_submultiplicative (nonsingular_submonoid gp D) D.X e d} {μ : vec_2 D.n ℂ →L[ℂ] (Fin e → ℂ)} {τ : ℝ} (hy : S.y = y0_in_domain_X D)
  (hq : ∀ x z, S.q x z = √(coercion_difference D x z)) (t2 : k * τ ^ 2 = 1)
include hy hq t2
theorem seminorm_group_action_bound {ν : Seminorm ℝ (vec_2 D.n ℝ)} (hν : ∀ v, ν v ^ 2 = evaluation_norm_bound D D.y₀ v) (h : type_one_condition D t)
    (hN : ∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) (hΛ : ∀ i x, x ∈ S.Λ i ↔ x.1 ∈ symplectic_structure D (t i))
    (hl : ∀ f, D.smooth_decay_condition f → S.equivariant_differentiability fun x => f x) {r : ℝ} (height_zero_real : 0 ≤ r) (r1 : 2 * r ≤ 1) (r2 : (4 * r) ^ 2 ≤ η) (c1 : (1 : ℝ) ≤ c)
    {Γ : Subgroup (gl_int D.n)} {Ω} {ι : Type} [MulAction Γ ι] {s l} {f : ι → _} (w : automorphic_data_structure_standard_approximation_transfer c η D D.y₀ t k Γ Ω s l f) :
    S.analytic_continuation_data {x | x.1 ∈ Ω} r (τ ^ 2) s (fun a => {x | x.1 ∈ symplectic_structure D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) fun a x => f a x := by
  have tail_2 : ∀ g : nonsingular_submonoid gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have n0 := apply_nonneg ν
  refine ⟨fun a g hg x => (of_lb_and g hg x).trans (hΛ _ _).symm,
    fun a x hx => let ⟨h, m, e, c⟩ := w.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((tail_2 _).trans e), c⟩, fun g hh i => ?_,
    fun g hh a b property_B_monotone_in_R block_extract_lower_right u hu v boolean_component_weight fa fb x hx q => ?_, fun a => hl _ (w.extract_witness_from_existential_bounded_field_degree_framework a).1⟩
  · obtain ⟨a, rfl, α, m, abs_le_one_cases, main_result_step_three⟩ := w.den g.1 g.2 (tail_2 g ▸ hh) i
    obtain ⟨u, rfl⟩ : ∃ u : nonsingular_submonoid gp D, α = g.1 * u.1 := ⟨g⁻¹ * ⟨α, m⟩, congrArg Subtype.val (mul_inv_cancel_left g ⟨α, m⟩).symm⟩
    refine ⟨a, rfl, u, (hN _ _).2 fun v => (abs_le_of_sq_le_sq' ?_ (mul_nonneg (sq_nonneg τ) (n0 v))).2, abs_le_one_cases⟩
    have := mul_le_mul_of_nonneg_left (main_result_step_three v) (sq_nonneg (τ ^ 2))
    rw [← mul_sub_one, ← mulVec_mulVec, bilinear_form_invariance_under_scaling (submonoid_element_is_nonsingular g).1, ← hν, ← hν] at this
    linarith [le_mul_of_one_le_left (sq_nonneg (ν ((u.1 - 1) *ᵥ v))) c1, congrArg (· ^ 2 * (c * ν ((u.1 - 1) *ᵥ v) ^ 2)) t2]
  have n : ∀ i a, s a = i → ∀ u ∈ S.N r, l a * (g * u).1 = (g * u).1 * t (s a) → ∀ v,
      evaluation_norm_bound D (g.1 *ᵥ D.y₀) ((l a * g.1 - g.1 * t i) *ᵥ v) ≤ η * evaluation_norm_bound D D.y₀ v := fun i a e u hu fa v => by
    subst e
    obtain ⟨z, rfl⟩ : ∃ z, v = u.1 *ᵥ z := ⟨u.1⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ (submonoid_element_is_nonsingular u).1.1, one_mulVec]⟩
    have is : ∀ v, ν (t (s a) *ᵥ v) = ν v := fun v => (sq_eq_sq₀ (n0 _) (n0 _)).1 (by
      rw [hν, hν, ← bilinear_form_invariance_under_scaling (h.1 (s a)).1.1 D.y₀ v, (h.1 _).2.2.1])
    have matrix_right_inverse := (hN _ _).1 hu z
    have matrix_left_inverse := (hN _ _).1 hu (t (s a) *ᵥ z)
    have unit_shift_lemma := map_sub_le_add ν ((u.1 - 1) *ᵥ t (s a) *ᵥ z) (t (s a) *ᵥ (u.1 - 1) *ᵥ z)
    have pair_four_eq_neg_2 := map_sub_le_add ν (u.1 *ᵥ z) ((u.1 - 1) *ᵥ z)
    rw [is] at matrix_left_inverse unit_shift_lemma
    rw [← sub_mulVec, sub_sub_cancel, one_mulVec] at pair_four_eq_neg_2
    rw [mulVec_mulVec, show (l a * g.1 - g.1 * t (s a)) * u.1 = g.1 * ((u.1 - 1) * t (s a) - t (s a) * (u.1 - 1)) by
      rw [Submonoid.coe_mul] at fa; rw [sub_mul, mul_assoc, fa]; noncomm_ring, ← mulVec_mulVec, bilinear_form_invariance_under_scaling (submonoid_element_is_nonsingular g).1, sub_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hν, ← hν]
    have K_difference_in_span : ν z ≤ 2 * ν (u.1 *ᵥ z) := by linarith [mul_le_mul_of_nonneg_right r1 (n0 z)]
    exact (pow_le_pow_left₀ (n0 _) (show _ ≤ 4 * r * ν (u.1 *ᵥ z) by linarith [mul_le_mul_of_nonneg_left K_difference_in_span height_zero_real]) 2).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))
  rw [hq, tail_2] at q
  obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := w.fixed_point_approximation_with_spectral_bound g.1 g.2 (tail_2 g ▸ hh) ![a, b] (Fin.forall_fin_two.2 ⟨⟨property_B_monotone_in_R, n 0 a property_B_monotone_in_R u hu fa⟩, block_extract_lower_right, n 1 b block_extract_lower_right v boolean_component_weight fb⟩)
    x.1 (Fin.forall_fin_two.2 hx) ⟨x.2, (Real.sqrt_le_iff.1 (q.trans (by linarith))).2⟩
  rw [one_div, inv_eq_of_mul_eq_one_right t2] at four_vector_interleave
  exact ⟨⟨z, power_p_minus_one_in_closure⟩, ⟨integer_matrix_one 0, integer_matrix_one 1⟩, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, four_vector_interleave⟩, total_scale⟩
theorem existence_of_commuting_projection (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (ha : measure_existence) (ke : bounded_kernel_degree_bound) (implies_E : is_constructible_curve R D.n) (hk : X 2 R ≤ k)
    (hA : ∀ x, S.A x = μ (D.co D.y₀ x)) (J : S.derivation_basis_structure (fun g x => real_part_of_2i_mu D g x) fun x => inner_product_of_Z_up D x) (t0 : 0 < τ) {B : ℝ} (germ_valuation_axioms : 1 ≤ B)
    (t1 : S.c * (B * τ) ≤ 1) {Φ : bracket_structure D.n → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ U, D.smooth_decay_condition U ∧ ∀ h : nonsingular_submonoid gp D,
      ‖U (h • S.y).1 / real_part_of_2i_mu D h S.y ^ k‖ ≤ X 2 R ∧ ((∀ g, Φ (h * g).1 = Φ g.1) → ∀ x : D.X, U (h • x).1 = real_part_of_2i_mu D h x ^ k * U x) ∧
      ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * (S.c * (B * τ)))) → (∀ g : nonsingular_submonoid gp D, S.q S.y (g • S.y) < B * τ →
        ‖Φ (h * g).1 * real_part_of_2i_mu D g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖U (h • S.y).1 / real_part_of_2i_mu D h S.y ^ k - ψ 0‖ ≤ δ + X 2 R / B ^ 2 * (1 + ‖ψ 0‖) := by
  obtain ⟨ch, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := ke D ν R hν implies_E k hk
  replace pair_four_eq_neg_2 := pair_four_eq_neg_2 _ (one_le_pow₀ germ_valuation_axioms (n := 2))
  let _ : MeasurableSpace (nonsingular_submonoid gp D) := borel _
  have : BorelSpace (nonsingular_submonoid gp D) := ⟨rfl⟩
  obtain ⟨ν, _, em, rfl⟩ := exists_left_invariant_measure_pushforward (gp := gp) hν
  have c0 := S.c_i_nonzero
  have e_base_sequence := one_pos.trans_le germ_valuation_axioms
  have one_le_y_x : S.y.1 = D.y₀ := congrArg _ hy
  clear hν
  rw [em.integrable_map_iff] at matrix_right_inverse
  simp only [em.setIntegral_map, em.integral_map] at matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2
  rw [← one_le_y_x] at matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2
  obtain ⟨u, u1, double_submodule_via_product⟩ := J.proj (approx_star cn trace_norm_lt_one_implies_x_small J one_le_y_x) (three_p_pow_j_pos em) (combined_param hA) (commutator_maps_B_to_L cn hq) (compose_power_map trace_norm_lt_one_implies_x_small hA one_le_y_x) (k := k) (μ := ν)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) (by positivity) t1
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos e_base_sequence t0) matrix_right_inverse matrix_left_inverse unit_shift_lemma (le_trans (setIntegral_mono_set matrix_right_inverse.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((real_inner_product_compatibility t2 t0 e_base_sequence).2 o)))) pair_four_eq_neg_2) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff ch).2 fun v boolean_component_weight => ?_, by simp only [ex]; exact double_submodule_via_product⟩
  obtain ⟨r, height_zero_real, r1, K, K1, K2, base_case_prop⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.Z_satisfies_relation ch boolean_component_weight
  obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(coercion_difference D S.y x)) ((continuous_sub_right _).dotProduct
    (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
  have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
    by_cases ha : a ∈ ball v r
    exacts [⟨⟨_, K1 (base_case_prop ha)⟩, fun _ => rfl⟩, ⟨y0_in_domain_X D, fun n => (ha n).elim⟩]
  choose p hp using this
  exact ((u1 _ p v r T height_zero_real (fun g => (((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff ch).1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
    congrArg (real_part_of_2i_mu D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, base_case_prop ha, rfl⟩).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds v height_zero_real) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt

omit hy hq t2
theorem ad_mul_stays_in_subspace (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (tr : lie_algebra_padic_definitions) (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (gp : gl_n_over_l) (ha : measure_existence) (ap : heat_kernel_expansion) (hn : bounded_conjugate_existence) (ke : bounded_kernel_degree_bound) (h : type_one_condition D t)
    (implies_E : is_constructible_curve R D.n) (am : matrix_entrywise_analytic_analytic_matrix_implicit_function R (1 + t 0 + (1 + t 1))) (hη : 1 ≤ R * η) (hc : X 6 R ≤ c) : finset_inr_univ c η D D.y₀ t :=
    fun k derivation_vanishes_on_k0 Γ Ω ι _ s l f w => by
  obtain ⟨ν, hν, -⟩ := separation_and_homogeneous_bound_structure.seminorm_from_posdef_form (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 (y0_in_domain_X D).2).2
  obtain ⟨n1, shift_two, degree_triple⟩ := threshold_growth_bounds implies_E.1
  obtain ⟨e, d, S, μ, hy, hC, hq, hN, hΛ, hA, hl, J, Q⟩ := seminorm_structure_existence tr trace_norm_lt_one_implies_x_small gp cn hn h implies_E am n1 hν
  replace hc : (X 2 R).exp.exp.exp ≤ c := (le_exp_growth_bounds_and_global_properties _).trans hc
  have hk := hc.trans (Nat.cast_le.2 derivation_vanishes_on_k0)
  have P := fun τ t2 => existence_of_commuting_projection (τ := τ) hy hq t2 cn matrix_entry_bound_conjTranspose trace_norm_lt_one_implies_x_small ha ke implies_E ((((le_exp_growth_bounds_and_global_properties _).trans (le_exp_growth_bounds_and_global_properties _)).trans (le_exp_growth_bounds_and_global_properties _)).trans hk) hA J
  rw [← hC] at shift_two degree_triple hc hk Q P
  have c0 := S.c_i_nonzero
  have c1 := S.c1
  have mu_prime_at_base := exp_pos S.c
  have A_succ2_E1 : 16 * S.c ≤ S.c.exp := le_trans (by nlinarith) ((pow_le_pow_right₀ c1 (show 2 ≤ 16 by omega)).trans (power_le_exp_large shift_two))
  have E2 : S.c * (2 * S.c.exp) ≤ c := le_trans (by nlinarith) ((((pow_le_pow_right₀ (by linarith) (show 2 ≤ 16 by omega)).trans
    (power_le_exp_large (shift_two.trans (le_exp_growth_bounds_and_global_properties _)))).trans (le_exp_growth_bounds_and_global_properties _)).trans hc)
  obtain ⟨σ, δ, τ, V, s0, hδ, s1, t0, t1, hV, matrix_right_inverse, hε⟩ := rational_num_bound shift_two Q.e_map_i_idempotent ((Nat.cast_le.2 implies_E.2.1).trans degree_triple) hk rfl
  have bad_reduction_condition : S.c.exp ≤ 3 * S.c * S.c.exp := le_mul_of_one_le_left mu_prime_at_base.le (by linarith)
  obtain ⟨-, -, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, -⟩ := Q.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (le_trans (by linarith) bad_reduction_condition) rfl s0 hδ s1 t0 t1
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) a3
  have sum_bounded_by_next_growth : 3 * S.c * S.c.exp * τ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right a2 t0.le, nat_poly_bound_growth_bound_predicates Q.main_result_step_three s0.le (show 0 < 17 by omega)]
  have eta_pos : 0 < η := lt_of_not_ge fun o => by linarith [mul_nonneg (R.cast_nonneg (α := ℝ)) (neg_nonneg.2 o)]
  have H := Q.fin ap (le_trans (by linarith) bad_reduction_condition) rfl s0 hδ s1 t0 t1 (seminorm_group_action_bound hy hq matrix_right_inverse hν h hN hΛ hl (inv_pos.2 c0).le
    ((div_le_one c0).2 (by linarith)) (by
      rw [← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right degree_triple eta_pos.le, mul_pos c0 eta_pos]) (by nlinarith) w) J hV hε matrix_right_inverse fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((w.extract_witness_from_existential_bounded_field_degree_framework a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.w_is_grade_zero x).1.le k)] at this
  clear hε hV a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A s1 t1 hδ hk hc n1 Q
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have e_base_sequence : 0 < ‖B‖ := by linarith
  have germ_valuation_axioms := norm_pos_iff.1 e_base_sequence
  obtain ⟨Φ, m1, double_poly_map, eval_theta⟩ := jac_times_prod hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, cone_u_mem⟩, double_submodule_via_product⟩ := P τ matrix_right_inverse t0 (B := S.c.exp) (by linarith) (by linarith [mul_pos c0 (mul_pos mu_prime_at_base t0)]) m1 double_poly_map
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (cone_u_mem y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m sym_implies => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    refine (J.p_adic_norm_formula g _ k).trans_le (le_trans ?_ E2)
    rw [mul_div_right_comm, norm_mul, hB]
    exact mul_le_mul_of_nonneg_right (double_submodule_via_product g).1 (by positivity)
  · let γ' : nonsingular_submonoid gp D := ⟨L.gl_int_to_matrix_R ℝ γ, (w.grp γ n).1⟩
    have key : ∀ a (g : nonsingular_submonoid gp D) (x : D.X), (((γ' * g) • x).1 ∈ symplectic_structure D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ symplectic_structure D (l a)) ∧
        ((g • x).1 ∈ symplectic_structure D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / real_part_of_2i_mu D (γ' * g).1 x ^ k =
          f a (g • x).1 / real_part_of_2i_mu D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := w.eqv ⟨γ, n⟩ a
      rw [mul_smul, show real_part_of_2i_mu D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨of_lb_and γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.spectrum_ncard γ' (g • x))))⟩
    have := (double_submodule_via_product γ').2.1 (fun g => (eval_theta (γ' * g)).trans ((eval_theta g).trans (congrArg ite_choice ?_)).symm) ⟨y, m⟩
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
  obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
  obtain ⟨φ, p1, p2⟩ := H g fun x hx => sym_implies x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
  have block_extract_lower_right : ball 0 (3 * (S.c * (S.c.exp * τ))) ⊆ S.A '' {z | S.q S.y z < 3 * S.c * S.c.exp * τ} := fun a o =>
    have o' : a ∈ ball 0 1 := ball_subset_ball (by linarith) o
    ⟨_, (S.chart_distance_bound o').trans_lt ((mem_ball_zero_iff.1 o).trans_eq (by ring)), (S.h_mult_submult a o').1⟩
  have bound_iterated := (double_submodule_via_product g).2.2 (fun a => φ a / B) (2 * (1 / 12 / ‖B‖)) (((p1.mono block_extract_lower_right).mul_const B⁻¹).congr fun _ _ =>
      div_eq_mul_inv _ _) fun g' h' => by
    obtain ⟨⟨a, x, q_bracket_bound, pm_identity⟩, ev_negation_identity⟩ := p2 g' (h'.trans_le (mul_le_mul_of_nonneg_right bad_reduction_condition t0.le))
    rw [eval_theta (g * g')]
    refine single_mul_eq_submatrix ⟨_, a, x, q_bracket_bound, pm_identity, rfl⟩ (pow_ne_zero k (J.spectrum_ncard g' S.y)) ?_
    rintro _ ⟨a, x, q_bracket_bound, pm_identity, rfl⟩
    obtain ⟨four_arg_typed_product, field_extension_rational_function_closure⟩ := ev_negation_identity a x q_bracket_bound pm_identity
    refine ⟨by rw [norm_div, div_le_iff₀ e_base_sequence]; linarith, ?_⟩
    rw [div_mul_eq_mul_div, ← sub_div, norm_div]
    exact div_le_div_of_nonneg_right field_extension_rational_function_closure e_base_sequence.le
  have k_leq_R_bound := ((p2 1 (by rw [one_smul, S.imag_det_def]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.imag_det_def]; positivity)).2
  have card_le_two_pow_T := (J.p_adic_norm_formula g (f a (g • S.y).1) k).symm.trans_le ((w.extract_witness_from_existential_bounded_field_degree_framework a).2 _ m)
  refine (J.p_adic_norm_formula g _ k).trans_le ?_
  rw [show real_part_of_2i_mu D (1 : nonsingular_submonoid gp D).1 S.y = 1 from J.one_2 _, one_pow, mul_one, mul_one, one_smul, S.coordinate_map_sends_base_to_zero] at k_leq_R_bound
  simp only [Pi.sub_apply]
  beta_reduce at bound_iterated
  generalize φ 0 = P, real_part_of_2i_mu D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at bound_iterated k_leq_R_bound card_le_two_pow_T ⊢
  have block_matrix_assembly : ‖P / B‖ ≤ 1 := by
    rw [norm_div, div_le_one e_base_sequence]
    linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
  have poly_struct_invariance : S.c / S.c.exp ^ 2 ≤ 1 / 8 / ‖B‖ := by
    rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right A_succ2_E1 mu_prime_at_base.le]
  have le_two_pow_T : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := bound_iterated.trans ((add_le_add le_rfl (mul_le_mul poly_struct_invariance
    (add_le_add le_rfl block_matrix_assembly) (by positivity) (by positivity))).trans (le_of_eq (by ring)))
  rw [le_div_iff₀ e_base_sequence, ← norm_mul, sub_mul, div_mul_cancel₀ _ germ_valuation_axioms, div_mul_eq_mul_div] at le_two_pow_T
  rw [sub_div]
  linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
theorem construct_submodule_family : main_theorem_implication_chain_growth_bounds_and_global_properties := fun cn matrix_entry_bound_conjTranspose tr trace_norm_lt_one_implies_x_small gp ha ap hn ke D y t η R c implies_E i h am hη hc =>
  have e := localized_domain_carrier_is_X (i 0).2.2.2
  membership_implies_global_property cn tr gp (i 0).2.2.2 (ad_mul_stays_in_subspace (D := bool_flag_fin4 (i 0).2.2.2) cn matrix_entry_bound_conjTranspose tr trace_norm_lt_one_implies_x_small gp ha ap hn ke ⟨fun j => ⟨⟨(i j).1.1, fun x m =>
    e.ge ((i j).1.2 x (e.le m))⟩, (i j).2.1, (i j).2.2.1, e.ge (i j).2.2.2⟩, h⟩ implies_E am hη hc)
end fast_growing_bounds_algebraic.growth_bounds_and_global_properties
