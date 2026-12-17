import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Height Module Real bounded_height_framework.V.algebraic_independence_bounding reduction_axioms adelic_structure

private theorem growth_function_lower_bound_cone_fundamental_theory_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem factorial_le_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b.factorial ≤ G b :=
  (Nat.factorial_le_pow b).trans ((Nat.pow_le_pow_left (by omega) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)))

private theorem lift_bound {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (s : ℕ) : G^[k] s ≤ G' s :=
  (hL.1.1.monotone_iterate_of_le_map (by have := growth_function_lower_bound_cone_fundamental_theory_3 hL.1 s; omega) hk).trans (hL.2 s)

private theorem evaluation_divisibility_monotone {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem cone_vanishing_at_smaller_exponent {n : ℕ} {X : transcendence_cone_data n} {E : Type} [Field E] {z : ring_hom_data X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.good_hypothesis z e') : X.good_hypothesis z e :=
  fun f hf => hz f (evaluation_divisibility_monotone h hf)

private theorem cone_rank_monotone {n r : ℕ} {X : transcendence_cone_data n} {s s' : ℕ} {e : Fin r → X.K} (h : s ≤ s') (he : X.good_tuple_structure_truncated_gauge_approximation s e) :
    X.good_tuple_structure_truncated_gauge_approximation s' e :=
  ⟨he.1.trans h, fun i => evaluation_divisibility_monotone h (he.2 i)⟩

private theorem cone_over_monotone {n : ℕ} {X : transcendence_cone_data n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : ring_hom_data X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := hz
  exact ⟨hn.trans h, hτ, r, w, cone_rank_monotone h hw, hgen, hadj⟩

private theorem over_implies_tau_property {n : ℕ} {X : transcendence_cone_data n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : ring_hom_data X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : has_rational_expansion s' X.τ := by
  obtain ⟨hn, -, r, w, ⟨hr, hw⟩, hgen, -⟩ := hz
  exact ⟨X.basis.1, hn.trans h, r, hr.trans h, w, fun l => evaluation_divisibility_monotone h (hw l), hgen⟩

private theorem eps_monotone {n : ℕ} {X : transcendence_cone_data n} {E : Type} [Field E] [NumberField E]
    {P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop} {val : X.K → E} {w : valuation_subring_data_reduced_basis_valuation E} {s s' m : ℕ} {b : X.K}
    (h : s ≤ s') (hb : X.solution_point_data P val w s m b) : X.solution_point_data P val w s' m b := by
  obtain ⟨corollary_Q, hbs, r, t, ht, h_const_apply, hP⟩ := hb
  exact ⟨corollary_Q, evaluation_divisibility_monotone h hbs, r, t, cone_rank_monotone h ht, h_const_apply, hP⟩

private theorem monotone_in_s_cone_fundamental_theory_3 {n : ℕ} {X : transcendence_cone_data n} {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    {z : ring_hom_data X.K E} {v : FinitePlace E} {s s' m : ℕ} {b : X.K} (h : s ≤ s') (hb : X.regular_at_point z F v s m b) :
    X.regular_at_point z F v s' m b := by
  obtain ⟨Y, ι, r, w, b', hι, hw, hgen, h_c_prime_3, hb', hat⟩ := hb
  exact ⟨Y, ι, r, w, b', hι, cone_rank_monotone h hw, hgen, h_c_prime_3, hb', eps_monotone h hat⟩

private theorem implies_tau_bound (hM : cone_universality_property) {n : ℕ} {X : transcendence_cone_data n} {F E : Type} [Field F] [Field E]
    [NumberField E] [Algebra F E] {z : ring_hom_data X.K E} {v : FinitePlace E} {s m : ℕ} {b : X.K}
    (hb : X.regular_at_point z F v s m b) : bounded_dependence_with_constant s X.τ b := by
  obtain ⟨Y, ι, -, -, b', hι, -, -, -, rfl, hat⟩ := hb
  exact (((hM n X).1 Y ι hι).2.2.1 s b').2 hat.2.1

private theorem cone_pred_generator {n : ℕ} (X : transcendence_cone_data n) (l : Fin n) : bounded_dependence_with_constant 2 X.τ (X.τ l) := by
  have hX : ∀ i, bounded_height_number_field_structure 1 (MvPolynomial.X i : MvPolynomial (Option (Fin n)) ℤ) :=
    (bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1
  have hneg := (bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
  have hsum := (bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none)
    (-MvPolynomial.X (some l))).2.2.2.2.2.1 (hX none) hneg
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, by rw [sub_eq_add_neg]; exact hsum, by simp⟩
  exact sub_ne_zero.mpr ((MvPolynomial.X_injective (R := ℤ)).ne (by simp))

private theorem norm_preserves_one {E : Type} [Field E] [NumberField E] (w : valuation_subring_data_reduced_basis_valuation E) : w.norm 1 = 1 := by
  cases w <;> simp [valuation_subring_data_reduced_basis_valuation.norm]

private theorem nonneg_cone_fundamental_theory (hP : main_hypotheses_bundle_main_approximation_theorem) {n : ℕ} {X : transcendence_cone_data n} {E : Type} [Field E] [NumberField E]
    (z : ring_hom_data X.K E) : 0 ≤ X.log_height_with_one z := by
  have hx1 : (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  unfold transcendence_cone_data.log_height_with_one
  rw [(hP E).2.2.2.2 (Fin (n + 1)) _ hx1]
  refine finsum_nonneg fun w => Real.log_nonneg ?_
  have h0 : w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) 0) = 1 := by simp [norm_preserves_one]
  exact h0 ▸ le_ciSup (f := fun i => w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) i))
    (Set.finite_range _).bddAbove 0

private theorem norm_power_weighted_bound {n : ℕ} {X : transcendence_cone_data n} {E : Type} [Field E] [NumberField E] {z : ring_hom_data X.K E} {w : valuation_subring_data_reduced_basis_valuation E}
    {m : ℕ} {b : X.K} {c : ℝ} (hc0 : 0 ≤ c) (hb : log (w.norm (z.val b)) ≤ c)
    (hτ : ∀ l, log (w.norm (z.val (X.τ l))) ≤ c) : 0 ≤ X.norm_bound_term z w m b ∧ X.norm_bound_term z w m b ≤ (1 + 2 * m * n) * c := by
  have hpos : ∀ x : ℝ, log x ≤ c → log⁺ x ≤ c := fun x hx => by
    rw [Real.posLog_def]
    exact max_le hc0 hx
  have h2 : ∑ l, log⁺ (w.norm (z.val (X.τ l))) ≤ n * c := by
    calc _ ≤ ∑ _l : Fin n, c := Finset.sum_le_sum fun l _ => hpos _ (hτ l)
      _ = n * c := by simp
  have h3 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (X.τ l))) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have h1 := hpos _ hb
  have hm : (0 : ℝ) ≤ 2 * m := by positivity
  unfold transcendence_cone_data.norm_bound_term
  constructor
  · have := mul_nonneg hm h3
    linarith [Real.posLog_nonneg (x := w.norm (z.val b))]
  · have := mul_le_mul_of_nonneg_left h2 hm
    linarith

private theorem scalar_mul_support_finite {α : Type} {f : α → ℝ} (r : ℝ) (h : f.support.Finite) :
    (fun a => r * f a).support.Finite :=
  h.subset fun a ha h0 => ha (by simp only [h0, mul_zero])

private theorem sum_elim_right_finite {α β : Type} {c : β → ℝ} (hc : c.support.Finite) :
    ∑ᶠ w : α ⊕ β, Sum.elim (fun _ => (0 : ℝ)) c w = ∑ᶠ v, c v := by
  rw [finsum_eq_sum c hc, finsum_eq_sum_of_support_subset _ (s := hc.toFinset.map Function.Embedding.inr) ?_]
  · rw [Finset.sum_map]
    rfl
  · rintro (a | v) h
    · simp at h
    · simpa using h

theorem cone_lift_preserves_combined_property_cone_fundamental_theory_3 : cone_lift_preserves_combined_property_cone_fundamental_theory_2 := by
  intro hP hM hB G G' hL theta_in_nonunits h_analytic_6 all_evals_vanish main_implication_20 s
  have hG := hL.1
  set s₁ := s + 2 with hs₁
  set s₂ := 2 * (1 + 2 * (s * s)) * G s₁ with hs₂
  set s₃ := G s₂ with hs₃
  have hb := growth_function_lower_bound_cone_fundamental_theory_3 hG
  set a₁ := G s with ha₁
  set a₂ := G a₁ with ha₂
  set a₃ := G a₂ with ha₃
  set a₄ := G a₃ with h_a4_zero
  set a₅ := G a₄ with h_mid
  set a₆ := G a₅ with a6_ne_zero_2
  set a₇ := G a₆ with intro_hypothesis_6
  set a₈ := G a₇ with h_extra_condition_2
  have h₀ := hb s
  have h₁ := hb a₁
  have h₂ := hb a₂
  have h₃ := hb a₃
  have h₆ := hb a₆
  have h₇ := hb a₇
  have h₈ := hb a₈
  have hA : s₁ + 2 ≤ G s₁ := by have := hb s₁; omega
  have e2 : G s₁ ≤ a₂ := hG.1 (by omega)
  have hk : 2 * (1 + 2 * (s * s)) ≤ a₃ := by omega
  have cp_log_q_times_H1_pi_le_q_times : s₂ ≤ a₄ := (Nat.mul_le_mul hk (e2.trans (by omega))).trans h₃.2
  have counting_function_upper_bound_choice_cardinality_bounds : s₃ ≤ a₅ := hG.1 cp_log_q_times_H1_pi_le_q_times
  have height_plus_one_le_two_pow_bit : G s₃ ≤ a₆ := hG.1 counting_function_upper_bound_choice_cardinality_bounds
  have factorial_le_a6 : (G s₂).factorial ≤ a₆ := (factorial_le_growth hG s₃).trans height_plus_one_le_two_pow_bit
  have hBC : s₂ + 2 ≤ s₃ := by have := hb s₂; omega
  have hAB : G s₁ ≤ s₂ := Nat.le_mul_of_pos_left _ (by positivity)
  have hsa : s ≤ a₆ := by
    have := hb a₄; have := hb a₅; omega
  have bit_length_le_threshold : s * G s₃ ≤ G a₆ := (Nat.mul_le_mul hsa height_plus_one_le_two_pow_bit).trans h₆.2
  have square_le_group_value : s * s ≤ G a₆ := (Nat.mul_le_mul hsa hsa).trans h₆.2
  have not_dvd_eight : s * s * ((G s₂).factorial + s) ≤ G a₇ := (Nat.mul_le_mul square_le_group_value (by omega)).trans h₇.2
  have galois_gl_finite_fiber_2 : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G a₈ := by omega
  have hC : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G' s := galois_gl_finite_fiber_2.trans (lift_bound hL (k := 9) (by norm_num) s)
  have g_le_lift_bound : G s₁ ≤ G' s := e2.trans (lift_bound hL (k := 2) (by norm_num) s)
  have h_s2_le_g : G s₂ ≤ G' s := counting_function_upper_bound_choice_cardinality_bounds.trans (lift_bound hL (k := 5) (by norm_num) s)
  have g_le_g_prime_4 : G s₃ ≤ G' s := height_plus_one_le_two_pow_bit.trans (lift_bound hL (k := 6) (by norm_num) s)
  refine ⟨(G s₂).factorial, Nat.factorial_dvd_factorial (by omega), ?_⟩
  intro n m X F E _ _ _ _ _ _ z S b hO hm0 hms hd hz h_finite_6 b_finite hinf hfin
  set N := (G s₂).factorial with hN
  have hn : n ≤ s := hO.1
  have hz₁ : X.good_hypothesis z (G s₁) := cone_vanishing_at_smaller_exponent g_le_lift_bound hz
  have hz₂ : X.good_hypothesis z (G s₂) := cone_vanishing_at_smaller_exponent h_s2_le_g hz
  have h_z_power_eq : X.good_hypothesis z (G s₃) := cone_vanishing_at_smaller_exponent g_le_g_prime_4 hz
  have has_rational_expansion_2 : has_rational_expansion s₂ X.τ := over_implies_tau_property (by omega) hO
  have h_rational_exp : has_rational_expansion s₃ X.τ := over_implies_tau_property (by omega) hO
  obtain ⟨c, h_card_bound_58, hc, c_witness_2⟩ := hB F E S N h_finite_6 (Nat.factorial_pos _)
  obtain ⟨countable_polynomial, h_countable_poly, h_countable_poly_2, next_witness⟩ := theta_in_nonunits s₁ n X E z (by omega) hz₁
  have hbs : ∀ w, bounded_dependence_with_constant s X.τ (b w) := by
    rintro (v | v)
    · exact (hinf v).2.1
    · by_cases h : v ∈ gen_set_at_j E S ∨ v (N : E) ≠ 1
      · exact ((hfin v).1 h).2.1
      · push Not at h
        exact implies_tau_bound hM ((hfin v).2 h.1 h.2)
  let P : valuation_subring_data_reduced_basis_valuation E → ℝ := fun w => X.norm_bound_term z w m (b w)
  let cc : valuation_subring_data_reduced_basis_valuation E → ℝ := Sum.elim (fun _ => 0) c
  let ℓ : valuation_subring_data_reduced_basis_valuation E → ℝ := fun w => (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w
  have sup_tangent_det_pos : ∀ w, 0 ≤ P w ∧ P w ≤ (1 + 2 * m * n) * countable_polynomial w := fun w =>
    norm_power_weighted_bound (next_witness w).1 ((next_witness w).2 _ (evaluation_divisibility_monotone (by omega) (hbs w)))
      (fun l => (next_witness w).2 _ (evaluation_divisibility_monotone (by omega) (cone_pred_generator X l)))
  have floor_log_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have nonvanishing_log_representation : ∀ w, X.solution_point_data X.has_bounded_lift z.val w s m (b w) → cc w = w.cone_height →
      ∃ u, X.base_change_fiber_data s₃ u ∧ ℓ w ≤ X.place_weight_cone_valuation_height_bounds z w u + log (w.bound (nat_factorial s₃)) := by
    intro w hw h_aeval_eq_submodule
    obtain ⟨u, hu, hle⟩ := (h_analytic_6 s₂ n m X (b w) E z w has_rational_expansion_2 (by omega) hz₂).1 (eps_monotone (by omega) hw)
    refine ⟨u, hu, ?_⟩
    have corollary_Q : 0 ≤ log (w.bound (nat_factorial s₃)) := Real.log_nonneg ((hP E).2.1 w _ 1).1
    have hmb : log (w.bound (nat_factorial s₃)) ≤ m * log (w.bound (nat_factorial s₃)) := le_mul_of_one_le_left corollary_Q hm1
    have hP0 : 0 ≤ P w / (s₂ + 1) := div_nonneg (sup_tangent_det_pos w).1 (by positivity)
    show (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w ≤ _
    rw [h_aeval_eq_submodule, sub_le_iff_le_add, div_le_iff₀ floor_log_pos]
    linarith
  have hfr : ∀ w, ∃ u, X.base_change_fiber_data s₃ u ∧ ℓ w ≤ X.place_weight_cone_valuation_height_bounds z w u + log (w.bound (nat_factorial s₃)) := by
    rintro (v | v)
    · exact nonvanishing_log_representation _ (hinf v) rfl
    · by_cases h : v ∈ gen_set_at_j E S ∨ v (N : E) ≠ 1
      · exact nonvanishing_log_representation _ ((hfin v).1 h) ((hc v).1 h)
      · push Not at h
        obtain ⟨u, c', hu, hc', hle⟩ := all_evals_vanish s₂ n m X (b (.inr v)) F E z v (cone_over_monotone (by omega) hO) (by omega) hz₂
          h.2 (monotone_in_s_cone_fundamental_theory_3 (by omega) ((hfin v).2 h.1 h.2))
        refine ⟨u, hu, ?_⟩
        have hcc : c' ≤ c v := by
          rcases hc' with ⟨rfl, integrality_under_hasse_derivative_property⟩ | h_mul_le_mul_15
          · exact (hc v).2.1 integrality_under_hasse_derivative_property
          · exact (hc v).2.2 c' h_mul_le_mul_15
        have corollary_Q : 0 ≤ log (valuation_subring_data_reduced_basis_valuation.bound (.inr v : valuation_subring_data_reduced_basis_valuation E) (nat_factorial s₃)) := Real.log_nonneg ((hP E).2.1 _ _ 1).1
        have unitary_inverse_product := mul_le_mul_of_nonneg_left hcc floor_log_pos.le
        show (log (v (z.val (b (.inr v)))) - X.norm_bound_term z (.inr v) m (b (.inr v)) / (s₂ + 1)) / m - c v ≤ _
        rw [sub_le_iff_le_add, div_le_iff₀ floor_log_pos]
        have := mul_nonneg floor_log_pos.le corollary_Q
        linarith
  have cc_support_finite : cc.support.Finite := (h_card_bound_58.image Sum.inr).subset (by
    rintro (a | v) h
    · simp [cc] at h
    · exact ⟨v, h, rfl⟩)
  have h_triple_component_2 : P.support.Finite := h_countable_poly.subset fun w hw h0 =>
    hw (le_antisymm (by simpa [h0] using (sup_tangent_det_pos w).2) (sup_tangent_det_pos w).1)
  have log_support_finite : (fun w : valuation_subring_data_reduced_basis_valuation E => log (w.norm (z.val (b w)))).support.Finite :=
    b_finite.subset fun w hw h1 => hw (by simp only [h1, Real.log_one])
  have support_finite_3 : ℓ.support.Finite := by
    refine ((log_support_finite.union h_triple_component_2).union cc_support_finite).subset fun w hw => ?_
    by_contra hw'
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hw'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw'
    exact hw (by simp [ℓ, h1, h2, h3])
  have log_bound_2 := main_implication_20 s₃ n X E z h_rational_exp (by omega) h_z_power_eq ℓ support_finite_3 hfr
  have h_frobenius_defect_eq : (fun w : valuation_subring_data_reduced_basis_valuation E => log (w.norm (z.val (b w)))) =
      fun w => (m : ℝ) * ℓ w + ((m : ℝ) * cc w + ((s₂ : ℝ) + 1)⁻¹ * P w) := by
    funext w
    simp only [ℓ]
    field_simp
    ring
  have hcc : ∑ᶠ w, cc w = ∑ᶠ v, c v := sum_elim_right_finite h_card_bound_58
  have hsum : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation E, log (w.norm (z.val (b w))) =
      m * ∑ᶠ w, ℓ w + (m * ∑ᶠ v, c v + ((s₂ : ℝ) + 1)⁻¹ * ∑ᶠ w, P w) := by
    rw [h_frobenius_defect_eq, finsum_add_distrib (scalar_mul_support_finite _ support_finite_3)
        (((scalar_mul_support_finite _ cc_support_finite).union (scalar_mul_support_finite _ h_triple_component_2)).subset
          (Function.support_add _ _)),
      finsum_add_distrib (scalar_mul_support_finite _ cc_support_finite) (scalar_mul_support_finite _ h_triple_component_2),
      ← mul_finsum, ← mul_finsum, ← mul_finsum, hcc]
  have hh := nonneg_cone_fundamental_theory hP z
  have h_product_factorization : ∑ᶠ w, P w ≤ (1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.log_height_with_one z)) :=
    calc ∑ᶠ w, P w ≤ ∑ᶠ w, (1 + 2 * m * n : ℝ) * countable_polynomial w :=
          finsum_le_finsum h_triple_component_2 (scalar_mul_support_finite _ h_countable_poly) fun w => (sup_tangent_det_pos w).2
      _ = (1 + 2 * m * n) * ∑ᶠ w, countable_polynomial w := (mul_finsum _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h_countable_poly_2 (by positivity)
  have hdr : (finrank ℚ E : ℝ) ≤ s := by exact_mod_cast hd
  have h_m_le_n : (m : ℝ) ≤ s := by exact_mod_cast hms
  have hEF : (finrank F E : ℝ) ≤ finrank ℚ E := by
    have : finrank F E ≤ finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ F E]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact_mod_cast this
  have f1 : (m : ℝ) * (X.log_height_with_one z / (s₃ + 1)) ≤ X.log_height_with_one z / 2 := by
    have h2 : 2 * G s₁ ≤ s₂ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 (by positivity))
    have h3 : (2 * s + 2 : ℝ) ≤ s₃ := by exact_mod_cast (by omega : 2 * s + 2 ≤ s₃)
    have h4 : (m : ℝ) / (s₃ + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (m : ℝ) * (X.log_height_with_one z / (s₃ + 1)) = X.log_height_with_one z * (m / (s₃ + 1)) := by ring
      _ ≤ X.log_height_with_one z * (1 / 2) := mul_le_mul_of_nonneg_left h4 hh
      _ = X.log_height_with_one z / 2 := by ring
  have f2 : ((s₂ : ℝ) + 1)⁻¹ * ((1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.log_height_with_one z))) ≤
      (finrank ℚ E + X.log_height_with_one z) / 2 := by
    have hk : (1 + 2 * m * n) * G s₁ * 2 ≤ s₂ := by
      have : m * n ≤ s * s := Nat.mul_le_mul hms hn
      calc (1 + 2 * m * n) * G s₁ * 2 = 2 * (1 + 2 * (m * n)) * G s₁ := by ring
        _ ≤ 2 * (1 + 2 * (s * s)) * G s₁ := Nat.mul_le_mul_right _ (by omega)
    have hk' : ((1 + 2 * m * n : ℝ)) * G s₁ * 2 ≤ s₂ + 1 := by
      have : (((1 + 2 * m * n) * G s₁ * 2 : ℕ) : ℝ) ≤ s₂ := by exact_mod_cast hk
      push_cast at this
      linarith
    have h_is_unit_diff : (0 : ℝ) ≤ finrank ℚ E + X.log_height_with_one z := by positivity
    rw [inv_mul_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk' h_is_unit_diff
    linarith
  have parametric_hypotheses_imply_cardinality_bound : (m : ℝ) * G s₃ ≤ s * G s₃ := mul_le_mul_of_nonneg_right h_m_le_n (Nat.cast_nonneg _)
  have pair_four_eq_and : (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) ≤ s * s * (N + s) := by
    have h_mem_cast : log (N : ℝ) ≤ N := Real.log_le_self (Nat.cast_nonneg _)
    have log_le_finrank : log (finrank F E : ℝ) ≤ finrank F E := Real.log_le_self (Nat.cast_nonneg _)
    have hY : log (N : ℝ) + log (finrank F E) ≤ N + s := by linarith
    have h_half_dim : (m : ℝ) * finrank ℚ E ≤ s * s := mul_le_mul h_m_le_n hdr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) = (m * finrank ℚ E) * (log N + log (finrank F E)) := by
          ring
      _ ≤ (m * finrank ℚ E) * (N + s) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ (s * s) * (N + s) := mul_le_mul_of_nonneg_right h_half_dim (by positivity)
  have cramer_rule_det : (s : ℝ) * G s₃ + s * s * (N + s) + s ≤ G' s := by exact_mod_cast hC
  have g1 := mul_le_mul_of_nonneg_left log_bound_2 floor_log_pos.le
  have g2 : (m : ℝ) * ∑ᶠ v, c v ≤ m * (finrank F E * (sum_log_abs_norm_places S + log |(discr F : ℝ)|) +
      finrank ℚ E * (log N + log (finrank F E)) - log |(discr E : ℝ)|) :=
    mul_le_mul_of_nonneg_left (by linarith) floor_log_pos.le
  have galois_factor_multiplicative := mul_le_mul_of_nonneg_left h_product_factorization (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ s₂ + 1))
  rw [hsum]
  linarith

end bounded_height_framework.height_bound_conjectures_2.Cone
