import Proofs.matrix_action_entry_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem fiber_card {ι α : Type} [Fintype ι] [Nonempty α] (P : ℕ) (Φ : (ι → ℤ) → α → Prop)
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

theorem center_submodule (h1 : inverse_sq_list) (h3 : pade_approximation_main) (h4 : analytic_coordinate_subalgebra) (d1 : standard_and_rational_evaluation) (total_scale : bilinear_form_shift_operator.flattening_exists) (auxiliary_lie_divisor_coefficient_bound : polynomial_bound_lie_element) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → hermite_reduction_conditions c τ → compatible_tau_lie 𝔫 τ → is_dense_orbit_condition (succ_from_bound 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), compatible_tau_lie 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, subring_second_projection_condition Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ real_span_lie 𝔷) ∧ is_dense_orbit_condition (succ_from_bound 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, H⟩ := auxiliary_lie_divisor_coefficient_bound g c hc
  obtain ⟨b, Z⟩ := total_scale (fin_g_coproduct g)
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, main_theorem_chain_2_main_implication_chains, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, fun 𝔫 τ X x hx r n d => ?_⟩
  obtain ⟨𝔷, term_one_x, power_p_minus_one_in_closure⟩ := main_theorem_chain_2_main_implication_chains (succ_from_bound 𝔫)
  have n' : compatible_tau_lie (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (real_span_inf h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (toR_mem_span_toR hA.1), (power_p_minus_one_in_closure _).2 fun B hB => by
      have k := (power_p_minus_one_in_closure _).1 (toR_mem_span_toR hA.2)
      linear_combination (norm := noncomm_ring) cast_to_complex τ * k B hB - k B hB * cast_to_complex τ -
        commutes_with_span k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, box_power, box_scalar_multiple⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * int_to_rat_matrix _ + int_to_rat_matrix _ * A = 0
      rw [← zero_sub, int_to_rat_sub, intEmbed_symplectic_form, show int_to_rat_matrix (0 : real_matrix g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, subring_second_projection_condition]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (term_one_x A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have C0prime_lower_bound : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((term_one_x B).1 hB.2 A hA).symm, fun Y parameter_y_at_least_one y2 => (real_span_inf h4 _ _).ge
    ⟨(s2 Y).2 parameter_y_at_least_one, (power_p_minus_one_in_closure Y).2 y2⟩, box_power, box_scalar_multiple.trans (up C0prime_lower_bound (by positivity) (up C0prime_lower_bound (by positivity)
      (up C0prime_lower_bound (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem quadratic_form_bound_geodesic_convexity_bounds_2 (h3 : pade_approximation_main) (h5 : gram_matrix_determinant) {𝔩 coset_elem : Lie g} {τ τ' N v} (h : compatible_tau_lie 𝔩 τ) (h' : compatible_tau_lie coset_elem τ')
    (p : projection_structure_step_filtration_projection 𝔩 N v) (p' : projection_structure_step_filtration_projection coset_elem N v) : 𝔩 ≤ coset_elem := fun A hA => (((h3 g).2.2 coset_elem).2.1 A).1
  (((real_span_lie coset_elem).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne')).1
    (((h5 g 𝔩 τ h).2.2.2.2.2 N v p).2.1 _ (toR_mem_span_toR hA) ▸ ((h5 g coset_elem τ' h').2.2.2.2.2 N v p').1 _))

theorem rational_to_real_lie_span_mapping {γ : multiplicative_submultiplicative g} {𝔩 coset_elem : Lie g} (h : galois_descent_data_galois_descent_framework (int_to_rat_matrix γ.1) 𝔩 coset_elem) {Y} (hY : Y ∈ real_span_lie 𝔩) :
    int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * Y * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 ∈ real_span_lie coset_elem :=
  real_span_le_iff (P := (real_span_lie coset_elem).comap (LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)))
    (fun A hA => by
      have := toR_mem_span_toR ((h A).1 hA)
      rwa [← norm_inv_unit, toR_preserves_matrix_mul, toR_preserves_matrix_mul, toR_jacobian_eq, toR_jacobian_eq] at this) hY

theorem conjugation_preserves_property_lie_lattice_entry_bounds (h2 : inductive_hypothesis) {γ : multiplicative_submultiplicative g} {𝔩 coset_elem : Lie g} (h : galois_descent_data_galois_descent_framework (int_to_rat_matrix γ.1) 𝔩 coset_elem) {t τ} (hτ : τ ∈ symm_implies g)
    (p : root_data_structure 𝔩 t τ) : root_data_structure coset_elem (γ.1 * t * γ⁻¹.1) (H_det_one γ.1 τ) := by
  have choice_I2_lower_bound : int_to_rat_matrix γ⁻¹.1 * int_to_rat_matrix γ.1 = 1 := by rw [← int_to_rat_mul, approx_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2]
  have choice_alpha_exponential_bound := mul_eq_one_comm.1 choice_I2_lower_bound
  have choice_lower_bound := inverse_representative_determinant_product γ
  simp only [galois_descent_data_galois_descent_framework, ← norm_inv_unit] at h
  rw [root_data_structure, int_to_rat_mul, int_to_rat_mul, equivariance_of_embedding h2 γ hτ]
  refine ⟨(h _).1 p.1, fun A' hA e => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, A' = int_to_rat_matrix γ.1 * A * int_to_rat_matrix γ⁻¹.1 := ⟨int_to_rat_matrix γ⁻¹.1 * A' * int_to_rat_matrix γ.1, by
    rw [mul_assoc, mul_assoc, choice_alpha_exponential_bound, mul_one, ← mul_assoc, choice_alpha_exponential_bound, one_mul]⟩
  have := p.2 A ((h A).2 hA) (by
    simpa only [← mul_assoc, choice_I2_lower_bound, one_mul, show ∀ x, x * int_to_rat_matrix γ⁻¹.1 * int_to_rat_matrix γ.1 = x from fun x => by
      rw [mul_assoc, choice_I2_lower_bound, mul_one]] using congrArg (fun x => int_to_rat_matrix γ⁻¹.1 * x * int_to_rat_matrix γ.1) e)
  rw [toR_preserves_matrix_mul, toR_preserves_matrix_mul, toR_jacobian_eq, toR_jacobian_eq]
  linear_combination (norm := noncomm_ring) int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * (this + cast_to_complex τ * choice_lower_bound * toR A - toR A * choice_lower_bound * cast_to_complex τ) *
    int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1

theorem sqrt_2 (h1 : inverse_sq_list) (h5 : gram_matrix_determinant) (eval_sum_result : field_descent_valuation) {𝔫 𝔷 : Lie g} {τ D v} (h : stewart_theorem_identity 𝔫 τ) (hz : compatible_tau_lie 𝔷 τ)
    (hc : ∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A)
    (hm : ∀ Y, subring_second_projection_condition Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ real_span_lie 𝔷) (p : projection_structure_step_filtration_projection 𝔷 D v) :
    (D : ℝ) • cast_to_complex τ - primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) (cast_to_complex τ) ∈ real_span_lie 𝔫 := by
  obtain ⟨A, a1, a2⟩ := (h5 g 𝔫 τ h.1).2.2.2.2.1
  obtain ⟨-, q0, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, -⟩ : (∀ Y, primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y ∈ real_span_lie 𝔷) ∧ (∀ Y ∈ real_span_lie 𝔷, primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Y * Z).trace = (Y * primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds v) Z).trace) ∧ _ := q D v p
  have m := hm (cast_to_complex τ - A) (by
    have s1 : _ = _ := ((h1 g).1 τ h.1.1).2.1
    have s2 : _ = _ := property_implies_lie_lattice_entry_bounds h.1.2.1 a1
    rw [subring_second_projection_condition, transpose_sub]
    linear_combination (norm := noncomm_ring) s1 - s2) fun B hB => (a2 _ (toR_mem_span_toR hB)).1
  have k : ∀ Z ∈ real_span_lie 𝔷, (A * Z).trace = 0 := fun Z morphism_evaluation_at_points => trace_zero_in_span_toR (fun B hB => by
    rw [trace_mul_comm]
    refine trace_zero_in_span_toR (fun C hC => ?_) a1
    rw [← toR_preserves_matrix_mul, toR_preserves_trace, Rat.cast_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ B))).2 ?_
      (((eval_sum_result g 𝔫 τ).2 h).2.1 C hC)
    rintro _ ⟨a, ha, b, -, rfl⟩
    change (B * (a * b - b * a)).trace = 0
    rw [← trace_jacobi_identity, hc a ha B hB, sub_self, zero_mul, trace_zero]) morphism_evaluation_at_points
  have := q0 _ (sub_mem (field_extension_valuation_closure (cast_to_complex τ)) (Submodule.smul_mem _ (D : ℝ) m)) fun Z morphism_evaluation_at_points => by
    rw [sub_mul, trace_sub, ev_negation_identity, existence_of_t_and_pi Z morphism_evaluation_at_points, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, trace_sub,
      trace_smul _ (A * Z), k Z morphism_evaluation_at_points, smul_zero, sub_zero, sub_self]
  rw [sub_eq_zero.1 this, ← smul_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ a1

theorem bound_on_bind_one_pow_height_bound_parameters (h1 : inverse_sq_list) (h2 : inductive_hypothesis) (h3 : pade_approximation_main) (h4 : analytic_coordinate_subalgebra) (h5 : gram_matrix_determinant) (h_sub_ne_zero : galois_gl_finite_fiber) (eval_sum_result : field_descent_valuation) (h12 : axiom_equivariance)
    (main_theorem_chain_3_main_implication_chains : root_counting_bound) (hypotheses_implication_chain : ring_hom_row_transfer) (val_le_sup : def_integral_approximation_bound) (d1 : standard_and_rational_evaluation) (total_scale : bilinear_form_shift_operator.flattening_exists) (auxiliary_lie_divisor_coefficient_bound : polynomial_bound_lie_element) (ta : countable_field_transcendence_bound) (tb : lie_element_determined_by_data) : approximation_hypotheses_valuation_definitions :=
    fun g c hc => by
  obtain ⟨a, Ha⟩ := center_submodule (g := g) h1 h3 h4 d1 total_scale auxiliary_lie_divisor_coefficient_bound hc
  obtain ⟨C1, H1⟩ := ta g c hc
  obtain ⟨main_rank_bound, H2⟩ := val_le_sup g c hc
  obtain ⟨c', hc', w⟩ := main_theorem_chain_3_main_implication_chains g c hc
  obtain ⟨ring_hom_commutes, ideal_generation_bounds⟩ := hypotheses_implication_chain (fin_g_coproduct g) c' hc'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max C1 main_rank_bound) (max ring_hom_commutes 1)) (one_lt_two (α := ℝ))
  simp only [max_lt_iff] at hk
  let ι := Option ((fin_g_coproduct g × fin_g_coproduct g) × fin_g_coproduct g × fin_g_coproduct g ⊕ (fin_g_coproduct g × fin_g_coproduct g) × fin_g_coproduct g × fin_g_coproduct g ⊕ fin_g_coproduct g × fin_g_coproduct g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, fun τ X Y r => ?_⟩
  obtain ⟨S, S1, kth_power_subalgebra_galois_action⟩ := fiber_card ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : valuation_ring_structure g) =>
    ∃ 𝔩, compatible_tau_lie 𝔩 p ∧ projection_structure_step_filtration_projection 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      root_data_structure 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • cast_to_complex p - primrec_fst_of_tuple (int_matrix_to_real_matrix_quadratic_form_bounds (of fun i j => d (some (.inl (i, j))))) (cast_to_complex τ) ∈ real_span_lie 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, main_composite_result_height_bounds, primrec2_pair_fst, primrec2_const_second⟩ ⟨coset_elem, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, -, field_extension_rational_function_closure⟩
    obtain rfl := le_antisymm (quadratic_form_bound_geodesic_convexity_bounds_2 h3 h5 p1 field_extension_valuation_closure p2 existence_of_t_and_pi) (quadratic_form_bound_geodesic_convexity_bounds_2 h3 h5 field_extension_valuation_closure p1 existence_of_t_and_pi p2)
    refine tb g 𝔩 _ q p field_extension_valuation_closure ⟨p1.1, ((real_span_lie 𝔩).smul_mem_iff primrec2_pair_fst).1 ?_⟩ ev_negation_identity main_composite_result_height_bounds
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem primrec2_const_second field_extension_rational_function_closure)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have zero_not_in_domain_I : (0 : ℝ) ≤ X := X.cast_nonneg
  have covering_property_fast_growing_bounds_algebraic : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, term_one_x, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound_2, value_preservation_2⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, option_elim_selector⟩ := ((h5 g 𝔷 τ term_one_x).2.2.2.1 D).1 convexity_bound_2
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, conjugate_clm⟩ := a1 𝔫
  obtain ⟨-, a3, a_le_t_minus_invR_times_J_with_Q⟩ := a2 _ _ conjugate_clm
  have n' := (a_le_t_minus_invR_times_J_with_Q τ' hw.1).1 ((h_sub_ne_zero g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', box_power, box_scalar_multiple⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := conjugation_preserves_property_lie_lattice_entry_bounds h2 conjugate_clm hw.1 p
  refine kth_power_subalgebra_galois_action (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, box_scalar_multiple⟩, p', by simpa using convexity_bound_2.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := value_preservation_2.trans (pow_le_pow_right₀ x1 a.le_succ)
    have phi_preserves_sum_condition := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans phi_preserves_sum_condition)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 term_one_x power_p_minus_one_in_closure hw r' option_elim_selector j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← action_tensor_product, ← lin_map_mul_composition, linear_map_on_single_entry] at this
    · exact fin (box_power i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ zero_not_in_domain_I (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := property_implies_lie_lattice_entry_bounds n'.2.1 (toR_mem_span_toR p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [toR_jacobian_eq] at s s'
      have e : (int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * t * γ⁻¹.1))ᵀ * neg_j_times_tau (H_det_one γ.1 τ') =
          -(neg_j_times_tau (H_det_one γ.1 τ') * int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * t * γ⁻¹.1)) := by
        rw [neg_j_times_tau]
        linear_combination (norm := noncomm_ring) -(s * cast_to_complex (H_det_one γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (ideal_generation_bounds _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans phi_preserves_sum_condition))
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
    refine rational_to_real_lie_span_mapping conjugate_clm ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (sqrt_2 h1 h5 eval_sum_result h term_one_x power_p_minus_one_in_closure four_vector_interleave option_elim_selector)

theorem bounded_exponent_existence (h4 : analytic_coordinate_subalgebra) (h_sub_ne_zero : galois_gl_finite_fiber) (hd_one_one : axiom_dimension_formula) (total_scale : bilinear_form_shift_operator.flattening_exists) (auxiliary_lie_divisor_coefficient_bound : polynomial_bound_lie_element) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, hermite_reduction_conditions c τ₁ → compatible_tau_lie 𝔫 τ → 𝔫 ≤ minimal_sub_object τ → τ₁ ∈ shifted_set 𝔫 τ → is_dense_orbit_condition (succ_from_bound 𝔫) X →
      low_rank_decomposition_circuit_complexity_encoding_3 τ₁ N₁ → ∃ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, H⟩ := auxiliary_lie_divisor_coefficient_bound g c hc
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
    rw [subring_second_projection_condition, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (cast_to_complex τ₁) (cast_to_complex τ) ▸ sub_mem
      (carrier_monotone (coset_elem := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((real_span_inf h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (carrier_monotone (coset_elem := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have zero_not_in_domain_I : (0 : ℝ) ≤ X := X.cast_nonneg
  have theta_nonvanishing_bound : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have C0prime_lower_bound : 2 ≤ x := by linarith
  have x1 := one_le_two.trans C0prime_lower_bound
  have coeff_bounded_by_X_pow := fun a => pow_nonneg (zero_le_one.trans x1) a
  have equiv_fin_to_finsupp : ∀ {U : Set (real_matrix g ℚ)} {y : ℝ} {e a a' : ℕ}, bilinear_form_shift_operator.choice_admissibility U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → bilinear_form_shift_operator.choice_admissibility U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => equiv_fin_to_finsupp (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) zero_not_in_domain_I
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := equiv_fin_to_finsupp ((H 𝔨 τ₁ ((hd_one_one g τ₁).2.1 𝔨 a1).1).1 N₁ r d') theta_nonvanishing_bound
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have main_theorem_chain_2_main_implication_chains := equiv_fin_to_finsupp ((Z _ (coeff_bounded_by_X_pow _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (coeff_bounded_by_X_pow _)
    (up C0prime_lower_bound (coeff_bounded_by_X_pow _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have main_theorem_chain_3_main_implication_chains := equiv_fin_to_finsupp ((Z _ (coeff_bounded_by_X_pow _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert main_theorem_chain_2_main_implication_chains using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (coeff_bounded_by_X_pow _) (up C0prime_lower_bound (coeff_bounded_by_X_pow _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, box_power, box_scalar_multiple⟩ := (H 𝔥 τ ((hd_one_one g τ).2.1 𝔥 ad).1).2 _ (coeff_bounded_by_X_pow _)
    ((Z _ (coeff_bounded_by_X_pow _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) main_theorem_chain_3_main_implication_chains).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, box_power⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (cast_to_complex τ₁) (cast_to_complex τ) ▸ add_mem
      (carrier_monotone hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ box_scalar_multiple.trans (up C0prime_lower_bound (coeff_bounded_by_X_pow _) le_rfl κ)

theorem relation_implies_algebraicity_lie_lattice_entry_bounds (decode_index : torus_shift_covering) (h2 : inductive_hypothesis) (h4 : analytic_coordinate_subalgebra) (h_sub_ne_zero : galois_gl_finite_fiber) (hd_one_one : axiom_dimension_formula) (h12 : axiom_equivariance) (total_scale : bilinear_form_shift_operator.flattening_exists) (analytic_zeta_polynomial_dependence_result : form_preservation_diophantine)
    (auxiliary_lie_divisor_coefficient_bound : polynomial_bound_lie_element) : polynomial_nor_bound := fun g => by
  obtain ⟨c, hc, R⟩ := decode_index g
  obtain ⟨κ, H⟩ := bounded_exponent_existence (g := g) h4 h_sub_ne_zero hd_one_one total_scale auxiliary_lie_divisor_coefficient_bound hc
  refine ⟨κ, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, conjugate_clm⟩ := a1 𝔫
  obtain ⟨-, a3, a_le_t_minus_invR_times_J_with_Q⟩ := a2 _ _ conjugate_clm
  obtain ⟨iterated_double_bound_ackermann_five, -, -, iterate_ack_four_le_ack_six, -⟩ := a_le_t_minus_invR_times_J_with_Q τ n.1
  have u : IsUnit (int_to_rat_matrix γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, box_power, box_scalar_multiple⟩ := H 𝔩 _ _ X N₁ r (iterated_double_bound_ackermann_five n) (fun A hA => by
    have e : int_to_rat_matrix γ.1 * ((int_to_rat_matrix γ.1)⁻¹ * (A * int_to_rat_matrix γ.1)) * (int_to_rat_matrix γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((conjugate_clm _).2 (e.symm ▸ hA)))) (iterate_ack_four_le_ack_six.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((analytic_zeta_polynomial_dependence_result g γ τ₁).1 N₁ x)
  have := (analytic_zeta_polynomial_dependence_result g γ⁻¹ _).1 N box_power
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← int_to_rat_mul, approx_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, box_scalar_multiple⟩

end matrix_quadratic_form_bounds.matrix_bound_from_data.T
