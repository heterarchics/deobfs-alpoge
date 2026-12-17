import Proofs.matrix_action_entry_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem floor_log_theta_inverse_over_f {ι α : Type} [Fintype ι] [Nonempty α] (P : ℕ) (Φ : (ι → ℤ) → α → Prop)
    (h : ∀ d p q, Φ d p → Φ d q → p = q) : ∃ S : Finset α, S.card ≤ (2 * P + 1) ^ Fintype.card ι ∧
      ∀ d p, (∀ i, |(d i : ℝ)| ≤ P) → Φ d p → p ∈ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-P : ℤ) P).image fun d => Classical.epsilon (Φ d),
    Finset.card_image_le.trans (le_of_eq ?_), fun d p h1 h2 => Finset.mem_image.2 ⟨d,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 i)),
      h d _ _ (Classical.epsilon_spec ⟨p, h2⟩) h2⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem exists_commute (h1 : inverse_sq_list) (h3 : pade_approximation_main) (h4 : analytic_coordinate_subalgebra) (d1 : standard_and_rational_evaluation) (total_scale : bilinear_form_shift_operator.flattening_exists) (existence_bound_lie_auxiliary : polynomial_bound_lie_element) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → hermite_reduction_conditions c τ → compatible_tau_lie 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), compatible_tau_lie 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, anti_commutes_with_J Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ real_span_lie 𝔷) ∧ valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, H⟩ := existence_bound_lie_auxiliary g c hc
  obtain ⟨b, Z⟩ := total_scale (fin_g_coproduct g)
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, cancellation_mod_three, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, fun 𝔫 τ X x hx r n d => ?_⟩
  obtain ⟨𝔷, integer_matrix_one, power_p_minus_one_in_closure⟩ := cancellation_mod_three (approx_star 𝔫)
  have n' : compatible_tau_lie (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (real_span_inf h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (toR_mem_span_toR hA.1), (power_p_minus_one_in_closure _).2 fun B hB => by
      have k := (power_p_minus_one_in_closure _).1 (toR_mem_span_toR hA.2)
      linear_combination (norm := noncomm_ring) cast_to_complex τ * k B hB - k B hB * cast_to_complex τ -
        commutes_with_span k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, bound_iterated, k_leq_R_bound⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * omega_is_good _ + omega_is_good _ * A = 0
      rw [← zero_sub, int_to_rat_sub, intEmbed_symplectic_form, show omega_is_good (0 : matrix_over g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, anti_commutes_with_J]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (integer_matrix_one A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have c0_prime_bound : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((integer_matrix_one B).1 hB.2 A hA).symm, fun Y one_le_y_x y2 => (real_span_inf h4 _ _).ge
    ⟨(s2 Y).2 one_le_y_x, (power_p_minus_one_in_closure Y).2 y2⟩, bound_iterated, k_leq_R_bound.trans (up c0_prime_bound (by positivity) (up c0_prime_bound (by positivity)
      (up c0_prime_bound (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem projection_reduces_quadratic_form (h3 : pade_approximation_main) (h5 : gram_matrix_determinant) {𝔩 coset_elem : Lie g} {τ τ' N v} (h : compatible_tau_lie 𝔩 τ) (h' : compatible_tau_lie coset_elem τ')
    (p : projection_structure_step_filtration_projection 𝔩 N v) (p' : projection_structure_step_filtration_projection coset_elem N v) : 𝔩 ≤ coset_elem := fun A hA => (((h3 g).2.2 coset_elem).2.1 A).1
  (((real_span_lie coset_elem).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne')).1
    (((h5 g 𝔩 τ h).2.2.2.2.2 N v p).2.1 _ (toR_mem_span_toR hA) ▸ ((h5 g coset_elem τ' h').2.2.2.2.2 N v p').1 _))

theorem rational_to_real_lie_span_mapping {γ : multiplicative_submultiplicative g} {𝔩 coset_elem : Lie g} (h : compatible_data (omega_is_good γ.1) 𝔩 coset_elem) {Y} (hY : Y ∈ real_span_lie 𝔩) :
    int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * Y * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 ∈ real_span_lie coset_elem :=
  real_span_le_iff (P := (real_span_lie coset_elem).comap (LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)))
    (fun A hA => by
      have := toR_mem_span_toR ((h A).1 hA)
      rwa [← norm_inv_unit, toR_preserves_matrix_mul, toR_preserves_matrix_mul, toR_jacobian_eq, toR_jacobian_eq] at this) hY

theorem conjugation_preserves_property_lie_lattice_entry_bounds (h2 : symplectic_action_axiom) {γ : multiplicative_submultiplicative g} {𝔩 coset_elem : Lie g} (h : compatible_data (omega_is_good γ.1) 𝔩 coset_elem) {t τ} (hτ : τ ∈ symm_implies g)
    (p : root_data_structure 𝔩 t τ) : root_data_structure coset_elem (γ.1 * t * γ⁻¹.1) (multiplicative_action_instance γ.1 τ) := by
  have i_two_ge_one : omega_is_good γ⁻¹.1 * omega_is_good γ.1 = 1 := by rw [← int_to_rat_mul, approx_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2]
  have inv_gamma_mul_eq_one := mul_eq_one_comm.1 i_two_ge_one
  have iterate_three_eq_compose := inverse_representative_determinant_product γ
  simp only [compatible_data, ← norm_inv_unit] at h
  rw [root_data_structure, int_to_rat_mul, int_to_rat_mul, equivariance_of_embedding h2 γ hτ]
  refine ⟨(h _).1 p.1, fun A' hA e => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, A' = omega_is_good γ.1 * A * omega_is_good γ⁻¹.1 := ⟨omega_is_good γ⁻¹.1 * A' * omega_is_good γ.1, by
    rw [mul_assoc, mul_assoc, inv_gamma_mul_eq_one, mul_one, ← mul_assoc, inv_gamma_mul_eq_one, one_mul]⟩
  have := p.2 A ((h A).2 hA) (by
    simpa only [← mul_assoc, i_two_ge_one, one_mul, show ∀ x, x * omega_is_good γ⁻¹.1 * omega_is_good γ.1 = x from fun x => by
      rw [mul_assoc, i_two_ge_one, mul_one]] using congrArg (fun x => omega_is_good γ⁻¹.1 * x * omega_is_good γ.1) e)
  rw [toR_preserves_matrix_mul, toR_preserves_matrix_mul, toR_jacobian_eq, toR_jacobian_eq]
  linear_combination (norm := noncomm_ring) int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * (this + cast_to_complex τ * iterate_three_eq_compose * toR A - toR A * iterate_three_eq_compose * cast_to_complex τ) *
    int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1

theorem identity_lift_in_equivalence_class (h1 : inverse_sq_list) (h5 : gram_matrix_determinant) (eval_sum_result : field_descent_valuation) {𝔫 𝔷 : Lie g} {τ D v} (h : stewart_theorem_identity 𝔫 τ) (hz : compatible_tau_lie 𝔷 τ)
    (hc : ∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A)
    (hm : ∀ Y, anti_commutes_with_J Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ real_span_lie 𝔷) (p : projection_structure_step_filtration_projection 𝔷 D v) :
    (D : ℝ) • cast_to_complex τ - primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) (cast_to_complex τ) ∈ real_span_lie 𝔫 := by
  obtain ⟨A, a1, a2⟩ := (h5 g 𝔫 τ h.1).2.2.2.2.1
  obtain ⟨-, q0, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, -⟩ : (∀ Y, primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y ∈ real_span_lie 𝔷) ∧ (∀ Y ∈ real_span_lie 𝔷, primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y * Z).trace = (Y * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Z).trace) ∧ _ := q D v p
  have m := hm (cast_to_complex τ - A) (by
    have s1 : _ = _ := ((h1 g).1 τ h.1.1).2.1
    have s2 : _ = _ := h_element_is_nilpotent h.1.2.1 a1
    rw [anti_commutes_with_J, transpose_sub]
    linear_combination (norm := noncomm_ring) s1 - s2) fun B hB => (a2 _ (toR_mem_span_toR hB)).1
  have k : ∀ Z ∈ real_span_lie 𝔷, (A * Z).trace = 0 := fun Z one_point_weighted_sum_probabilistic_independence_bounds => trace_zero_in_span_toR (fun B hB => by
    rw [trace_mul_comm]
    refine trace_zero_in_span_toR (fun C hC => ?_) a1
    rw [← toR_preserves_matrix_mul, toR_preserves_trace, Rat.cast_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ B))).2 ?_
      (((eval_sum_result g 𝔫 τ).2 h).2.1 C hC)
    rintro _ ⟨a, ha, b, -, rfl⟩
    change (B * (a * b - b * a)).trace = 0
    rw [← trace_jacobi_identity, hc a ha B hB, sub_self, zero_mul, trace_zero]) one_point_weighted_sum_probabilistic_independence_bounds
  have := q0 _ (sub_mem (q_bracket_bound (cast_to_complex τ)) (Submodule.smul_mem _ (D : ℝ) m)) fun Z one_point_weighted_sum_probabilistic_independence_bounds => by
    rw [sub_mul, trace_sub, ev_negation_identity, pm_identity Z one_point_weighted_sum_probabilistic_independence_bounds, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, trace_sub,
      trace_smul _ (A * Z), k Z one_point_weighted_sum_probabilistic_independence_bounds, smul_zero, sub_zero, sub_self]
  rw [sub_eq_zero.1 this, ← smul_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ a1

theorem sum_bounded_by_next_growth (h1 : inverse_sq_list) (h2 : symplectic_action_axiom) (h3 : pade_approximation_main) (h4 : analytic_coordinate_subalgebra) (h5 : gram_matrix_determinant) (h_sub_ne_zero : galois_gl_finite_fiber) (eval_sum_result : field_descent_valuation) (h12 : axiom_equivariance)
    (existence_bound_nat_param : group_element_matrix_bound) (iterated_ack_right_bound : ring_hom_row_transfer) (monomial_inverse_map : def_integral_approximation_bound) (d1 : standard_and_rational_evaluation) (total_scale : bilinear_form_shift_operator.flattening_exists) (existence_bound_lie_auxiliary : polynomial_bound_lie_element) (ta : countable_field_transcendence_bound) (tb : lie_element_determined_by_data) : irreducible_triple_structure :=
    fun g c hc => by
  obtain ⟨a, Ha⟩ := exists_commute (g := g) h1 h3 h4 d1 total_scale existence_bound_lie_auxiliary hc
  obtain ⟨C1, H1⟩ := ta g c hc
  obtain ⟨main_rank_bound, H2⟩ := monomial_inverse_map g c hc
  obtain ⟨c', hc', w⟩ := existence_bound_nat_param g c hc
  obtain ⟨ring_hom_commutes, ideal_generation_bounds⟩ := iterated_ack_right_bound (fin_g_coproduct g) c' hc'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max C1 main_rank_bound) (max ring_hom_commutes 1)) (one_lt_two (α := ℝ))
  simp only [max_lt_iff] at hk
  let ι := Option ((fin_g_coproduct g × fin_g_coproduct g) × fin_g_coproduct g × fin_g_coproduct g ⊕ (fin_g_coproduct g × fin_g_coproduct g) × fin_g_coproduct g × fin_g_coproduct g ⊕ fin_g_coproduct g × fin_g_coproduct g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, fun τ X Y r => ?_⟩
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation⟩ := floor_log_theta_inverse_over_f ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : triplet_structure g) =>
    ∃ 𝔩, compatible_tau_lie 𝔩 p ∧ projection_structure_step_filtration_projection 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      root_data_structure 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • cast_to_complex p - primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds (of fun i j => d (some (.inl (i, j))))) (cast_to_complex τ) ∈ real_span_lie 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ ⟨coset_elem, q_bracket_bound, pm_identity, ev_negation_identity, -, field_extension_rational_function_closure⟩
    obtain rfl := le_antisymm (projection_reduces_quadratic_form h3 h5 p1 q_bracket_bound p2 pm_identity) (projection_reduces_quadratic_form h3 h5 q_bracket_bound p1 pm_identity p2)
    refine tb g 𝔩 _ q p q_bracket_bound ⟨p1.1, ((real_span_lie 𝔩).smul_mem_iff pow_four_le_two_pow).1 ?_⟩ ev_negation_identity two_pow_le_ack_three
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ad_H_is_diagonalizable field_extension_rational_function_closure)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have schwarz_form_and_metric_smoothness : (0 : ℝ) ≤ X := X.cast_nonneg
  have covering_property_fast_growing_bounds_algebraic : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, integer_matrix_one, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound, value_preservation⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, predicate_from_base_condition⟩ := ((h5 g 𝔷 τ integer_matrix_one).2.2.2.1 D).1 convexity_bound
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, matrix_conjugate⟩ := a1 𝔫
  obtain ⟨-, a3, a_le_t_minus_invR_times_J_with_Q⟩ := a2 _ _ matrix_conjugate
  have n' := (a_le_t_minus_invR_times_J_with_Q τ' hw.1).1 ((h_sub_ne_zero g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', bound_iterated, k_leq_R_bound⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := conjugation_preserves_property_lie_lattice_entry_bounds h2 matrix_conjugate hw.1 p
  refine extended_structure_polynomial_ring_hom_triangulation (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, k_leq_R_bound⟩, p', by simpa using convexity_bound.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := value_preservation.trans (pow_le_pow_right₀ x1 a.le_succ)
    have g_inverse_lipschitz := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans g_inverse_lipschitz)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 integer_matrix_one power_p_minus_one_in_closure hw r' predicate_from_base_condition j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← action_tensor_product, ← lin_map_mul_composition, linear_map_on_single_entry] at this
    · exact fin (bound_iterated i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ schwarz_form_and_metric_smoothness (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := h_element_is_nilpotent n'.2.1 (toR_mem_span_toR p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [toR_jacobian_eq] at s s'
      have e : (int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * t * γ⁻¹.1))ᵀ * neg_j_times_tau (multiplicative_action_instance γ.1 τ') =
          -(neg_j_times_tau (multiplicative_action_instance γ.1 τ') * int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * t * γ⁻¹.1)) := by
        rw [neg_j_times_tau]
        linear_combination (norm := noncomm_ring) -(s * cast_to_complex (multiplicative_action_instance γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (ideal_generation_bounds _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans g_inverse_lipschitz))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (neg_j_times_tau _), nonsing_inv_mul_cancel_left _ _ u,
          ← determinant_mul_lie_lattice_entry_bounds, trace_neg, ← toR_jacobian_eq, toR_preserves_trace, int_to_rat_trace_commutes, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, approx_mul_inv, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, approx_mul_inv, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (neg_j_times_tau _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [determinant_mul_lie_lattice_entry_bounds, lin_map_mul_composition, show int_matrix_to_real_matrix_quadratic_form_bounds (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)
      (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, action_tensor_product, transpose_transpose,
      equivariance_of_embedding h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine rational_to_real_lie_span_mapping matrix_conjugate ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (identity_lift_in_equivalence_class h1 h5 eval_sum_result h integer_matrix_one power_p_minus_one_in_closure four_vector_interleave predicate_from_base_condition)

theorem bounded_exponent_existence (h4 : analytic_coordinate_subalgebra) (h_sub_ne_zero : galois_gl_finite_fiber) (hd_one_one : axiom_dimension_formula) (total_scale : bilinear_form_shift_operator.flattening_exists) (existence_bound_lie_auxiliary : polynomial_bound_lie_element) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, hermite_reduction_conditions c τ₁ → compatible_tau_lie 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → τ₁ ∈ shifted_set 𝔫 τ → valuation_divisibility_property_bounded_integer_matrix_constructions (approx_star 𝔫) X →
      bound_predicate τ₁ N₁ → ∃ N, bound_predicate τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, H⟩ := existence_bound_lie_auxiliary g c hc
  obtain ⟨b, Z⟩ := total_scale (fin_g_coproduct g)
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  have n1 := ((h_sub_ne_zero g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : good_sequence_properties 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [anti_commutes_with_J, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (cast_to_complex τ₁) (cast_to_complex τ) ▸ sub_mem
      (integral_form_monotone (coset_elem := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((real_span_inf h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (integral_form_monotone (coset_elem := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have schwarz_form_and_metric_smoothness : (0 : ℝ) ≤ X := X.cast_nonneg
  have triangular_action_conditions : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have c0_prime_bound : 2 ≤ x := by linarith
  have x1 := one_le_two.trans c0_prime_bound
  have single_element_monomial := fun a => pow_nonneg (zero_le_one.trans x1) a
  have monomial_to_poly : ∀ {U : Set (matrix_over g ℚ)} {y : ℝ} {e a a' : ℕ}, bilinear_form_shift_operator.choice_admissibility U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → bilinear_form_shift_operator.choice_admissibility U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => monomial_to_poly (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) schwarz_form_and_metric_smoothness
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := monomial_to_poly ((H 𝔨 τ₁ ((hd_one_one g τ₁).2.1 𝔨 a1).1).1 N₁ r d') triangular_action_conditions
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have cancellation_mod_three := monomial_to_poly ((Z _ (single_element_monomial _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (single_element_monomial _)
    (up c0_prime_bound (single_element_monomial _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have existence_bound_nat_param := monomial_to_poly ((Z _ (single_element_monomial _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert cancellation_mod_three using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (single_element_monomial _) (up c0_prime_bound (single_element_monomial _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := (H 𝔥 τ ((hd_one_one g τ).2.1 𝔥 ad).1).2 _ (single_element_monomial _)
    ((Z _ (single_element_monomial _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) existence_bound_nat_param).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, bound_iterated⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (cast_to_complex τ₁) (cast_to_complex τ) ▸ add_mem
      (integral_form_monotone hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ k_leq_R_bound.trans (up c0_prime_bound (single_element_monomial _) le_rfl κ)

theorem implies_conjunction_of_properties (gamma_existence_2 : self_referential_property) (h2 : symplectic_action_axiom) (h4 : analytic_coordinate_subalgebra) (h_sub_ne_zero : galois_gl_finite_fiber) (hd_one_one : axiom_dimension_formula) (h12 : axiom_equivariance) (total_scale : bilinear_form_shift_operator.flattening_exists) (analytic_zeta_polynomial_dependence_result : form_preservation_diophantine)
    (existence_bound_lie_auxiliary : polynomial_bound_lie_element) : polynomial_nor_bound := fun g => by
  obtain ⟨c, hc, R⟩ := gamma_existence_2 g
  obtain ⟨κ, H⟩ := bounded_exponent_existence (g := g) h4 h_sub_ne_zero hd_one_one total_scale existence_bound_lie_auxiliary hc
  refine ⟨κ, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, matrix_conjugate⟩ := a1 𝔫
  obtain ⟨-, a3, a_le_t_minus_invR_times_J_with_Q⟩ := a2 _ _ matrix_conjugate
  obtain ⟨ackermann_bound_by_A, -, -, iterate_ack_four_le_ack_six, -⟩ := a_le_t_minus_invR_times_J_with_Q τ n.1
  have u : IsUnit (omega_is_good γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, bound_iterated, k_leq_R_bound⟩ := H 𝔩 _ _ X N₁ r (ackermann_bound_by_A n) (fun A hA => by
    have e : omega_is_good γ.1 * ((omega_is_good γ.1)⁻¹ * (A * omega_is_good γ.1)) * (omega_is_good γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((matrix_conjugate _).2 (e.symm ▸ hA)))) (iterate_ack_four_le_ack_six.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((analytic_zeta_polynomial_dependence_result g γ τ₁).1 N₁ x)
  have := (analytic_zeta_polynomial_dependence_result g γ⁻¹ _).1 N bound_iterated
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← int_to_rat_mul, approx_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, k_leq_R_bound⟩

end matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
