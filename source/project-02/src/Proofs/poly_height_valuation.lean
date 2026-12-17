import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace height_valuation_monotonicity

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem X_is_unit {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

theorem base_parameter_b {σ : Type} {g : ℕ} (c : ℤ) (h : c.natAbs ≤ 2 ^ g) :
    bounded_height_number_field_structure g (MvPolynomial.C c : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 c h

theorem neg_poly_height_bound {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 h

theorem height_add_approximation_height_integral {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) :
    bounded_height_number_field_structure (g + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem height_mul_approximation_height_integral {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) :
    bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem evaluation_divisibility_monotone {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  unfold bounded_dependence_with_constant bounded_algebraic_dependence at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

theorem cone_rank_monotone {n r : ℕ} (F : transcendence_cone_data n) {s s' : ℕ} {e : Fin r → F.K} (h : s ≤ s') (he : F.good_tuple_structure_truncated_gauge_approximation s e) :
    F.good_tuple_structure_truncated_gauge_approximation s' e := by
  unfold transcendence_cone_data.good_tuple_structure_truncated_gauge_approximation at *
  exact ⟨he.1.trans h, fun i => evaluation_divisibility_monotone h (he.2 i)⟩

theorem genericity_monotone_in_degree_field {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : reduction_axioms.has_rational_expansion g z) : reduction_axioms.has_rational_expansion g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => evaluation_divisibility_monotone h (hw l), hg⟩

theorem monotone_in_order_parameter {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : bounded_approximation_structure s τ O) : bounded_approximation_structure s' τ O := by
  unfold bounded_approximation_structure at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => evaluation_divisibility_monotone h (hs i), hu⟩

theorem valuation_set_bound_monotone {n : ℕ} (F : transcendence_cone_data n) {s s' : ℕ} {b : F.K} {S : Set F.K} (h : s ≤ s')
    (hb : F.denominator_clearing_pair_valuation_construction s b S) : F.denominator_clearing_pair_valuation_construction s' b S := by
  unfold transcendence_cone_data.denominator_clearing_pair_valuation_construction at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, monotone_in_order_parameter h hO, evaluation_divisibility_monotone h hl, hbl, hS⟩

theorem eval_of_b_eq_aeval {n : ℕ} (F : transcendence_cone_data n) (O : ValuationSubring F.K) (i : Fin n) :
    ∃ u d : F.K, O.valuation u = 1 ∧ bounded_dependence_with_constant 4 F.τ u ∧ d ≠ 0 ∧
      (∀ a, F.D a u = if a = i then d else 0) ∧
      ∀ B, 1 ≤ B → O.valuation (F.τ i) ≤ B → (O.valuation d)⁻¹ ≤ B ^ 2 := by
  have g_nonzero_tau : F.τ i ≠ 0 := F.basis.1.ne_zero i
  rcases lt_trichotomy (O.valuation (F.τ i)) 1 with h | h | h
  · refine ⟨1 + F.τ i, 1, Valuation.map_one_add_of_lt _ h, ?_, one_ne_zero, ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none + -MvPolynomial.X (some i)) + MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact poly_degree_monotone_algebraic_independence_bounding (by norm_num)
          (height_add_approximation_height_integral (height_add_approximation_height_integral (X_is_unit _) (neg_poly_height_bound (X_is_unit _))) (base_parameter_b (-1) (by norm_num)))
      · simp
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, F.dual a i, zero_add]
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · refine ⟨F.τ i, 1, h, ?_, one_ne_zero, fun a => F.dual a i, ?_⟩
    · refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun o : Option (Fin n) => o.elim (1 : ℤ) 0)) h0
        simp at this
      · exact poly_degree_monotone_algebraic_independence_bounding (by norm_num) (height_add_approximation_height_integral (X_is_unit _) (neg_poly_height_bound (X_is_unit _)))
      · simp
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · have frame_derivative_formula : O.valuation (F.τ i)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    refine ⟨1 + (F.τ i)⁻¹, -((F.τ i)⁻¹ ^ 2), Valuation.map_one_add_of_lt _ frame_derivative_formula, ?_,
      neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero g_nonzero_tau)), ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none * MvPolynomial.X (some i) + -MvPolynomial.X (some i)) +
        MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact poly_degree_monotone_algebraic_independence_bounding (by norm_num)
          (height_add_approximation_height_integral (height_add_approximation_height_integral (height_mul_approximation_height_integral (X_is_unit _) (X_is_unit _)) (poly_degree_monotone_algebraic_independence_bounding (by norm_num) (neg_poly_height_bound (X_is_unit _))))
            (base_parameter_b (-1) (by norm_num)))
      · simp
        field_simp
        ring
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_inv, F.dual a i, zero_add]
      split_ifs <;> simp
    · intro B _ hB
      rw [Valuation.map_neg, map_pow, map_inv₀, inv_pow, inv_inv]
      exact pow_le_pow_left' hB 2

theorem determinant_diagonal_formula {n : ℕ} (F : transcendence_cone_data n) (u d : Fin n → F.K)
    (hD : ∀ i a, F.D a (u i) = if a = i then d i else 0) :
    log_sum_over_places F.D u = ∏ i, d i / u i := by
  unfold log_sum_over_places
  have : (Matrix.of fun a i => F.D a (u i) / u i) = Matrix.diagonal fun i => d i / u i := by
    ext a i
    rw [Matrix.of_apply, hD i a, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [this, Matrix.det_diagonal]

theorem sup_exponential_weight {n : ℕ} (F : transcendence_cone_data n) (O : ValuationSubring F.K) {s : ℕ} (hn : n ≤ s) (h4 : 4 ≤ s) :
    ∃ u : Fin n → F.K, F.good_tuple_structure_truncated_gauge_approximation s u ∧ (∀ i, O.valuation (u i) = 1) ∧ log_sum_over_places F.D u ≠ 0 ∧
      F.valuation_height_bounds_2 O (2 * n) (log_sum_over_places F.D u)⁻¹ := by
  choose u d hu hs hd hD hB using eval_of_b_eq_aeval F O
  have hlv := determinant_diagonal_formula F u d hD
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by
    have := hu i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨u, ⟨by simpa using hn, fun i => evaluation_divisibility_monotone h4 (hs i)⟩, hu, ?_, ?_⟩
  · rw [hlv]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hd i) (hu0 i)
  · intro B hB1 hτ
    rw [hlv, map_inv₀, map_prod]
    simp only [map_div₀, hu, div_one]
    rw [← Finset.prod_inv_distrib]
    calc ∏ i, (O.valuation (d i))⁻¹ ≤ ∏ _i : Fin n, B ^ 2 :=
          Finset.prod_le_prod fun i _ => hB i B hB1 (hτ i)
      _ = B ^ (2 * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem valuation_pi_adjustment {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K}
    (h_level_bound_2 : O.valuation π < 1) (hk : π ^ k * a ≠ 0) (ha' : a' ≠ 0)
    (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, O.valuation π' < 1 ∧ π' ^ (k + 1) * a' ≠ 0 ∧
      O.valuation (π ^ k * a) ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hk
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a / a' := ⟨_, rfl⟩
  have h_a_eq_rho_a_prime : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have h_delta_bound_3 : ρ ≠ 0 := by rw [hρ]; exact div_ne_zero ha ha'
  have rho_cont_diff : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [h_a_eq_rho_a_prime, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := mul_le_mul_left hc _
  rw [h_a_eq_rho_a_prime]
  rcases lt_or_ge (O.valuation ρ) (O.valuation π) with h | h
  · have hπ : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    refine ⟨π, h_level_bound_2, mul_ne_zero (pow_ne_zero _ hπ) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left h.le _) _
  · refine ⟨ρ, rho_cont_diff, mul_ne_zero (pow_ne_zero _ h_delta_bound_3) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_left (pow_le_pow_left' h k) _

theorem valuation_inverse_bound_transfer {n : ℕ} (F : transcendence_cone_data n) {O : ValuationSubring F.K} {e : ℕ} {x x' : F.K}
    (hx : x ≠ 0) (hle : O.valuation x ≤ O.valuation x') (hP : F.valuation_height_bounds_2 O e x⁻¹) :
    F.valuation_height_bounds_2 O e x'⁻¹ := by
  intro B hB hτ
  refine le_trans ?_ (hP B hB hτ)
  rw [map_inv₀, map_inv₀]
  exact inv_anti₀ ((Valuation.pos_iff _).mpr hx) hle

end height_valuation_monotonicity

open height_valuation_monotonicity in
theorem height_valuation_monotonicity : cone_lift_transfer_7 := by
  intro G G' left_kernel_of_one_minus_eps hR s n L m r X t b O homogeneous_submodule_as_span ht h_decomposition hms hb hO
  have hG := left_kernel_of_one_minus_eps.1
  have hsG : ∀ k ≤ L + 1, G^[k + 1] s ≤ G' s := fun k hk =>
    (hG.iterate_le_bounded_iterate (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 99 s; omega)).trans (by simpa using left_kernel_of_one_minus_eps.2 s)
  have h4 : 4 ≤ G s := by
    refine le_trans ?_ (hG.2 s)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n ≤ G s := homogeneous_submodule_as_span.2.1.trans (hG.le_iterate_self 1 s)
  have key : ∀ k ≤ L, X.relaxed_valuation_bound O L m b ∨ X.denominator_clearing_pair_valuation_construction (G' s) b {f | X.is_rational_function_at_c t m f} ∨
      ∃ u : Fin n → X.K, X.good_tuple_structure_truncated_gauge_approximation (G^[k + 1] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        ∃ π : X.K, O.valuation π < 1 ∧ π ^ k * log_sum_over_places X.D u ≠ 0 ∧
          X.valuation_height_bounds_2 O (2 * n) (π ^ k * log_sum_over_places X.D u)⁻¹ := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨u, hu, hu1, hu0, hP⟩ := sup_exponential_weight X O hn h4
      refine Or.inr (Or.inr ⟨u, by simpa using hu, hu1, 0, by rw [map_zero]; exact zero_lt_one,
        by simpa using hu0, by simpa using hP⟩)
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, π, h_level_bound_2, pi_ne_zero_2, hP⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k + 1] s := hG.le_iterate_self (k + 1) s
      have hu0 : log_sum_over_places X.D u ≠ 0 := right_ne_zero_of_mul pi_ne_zero_2
      rcases hR (G^[k + 1] s) n m r X t b O u (genericity_monotone_in_degree_field hsk homogeneous_submodule_as_span) (cone_rank_monotone X hsk ht)
          (hms.trans hsk) (evaluation_divisibility_monotone hsk hb) hO hu hu1 hu0 with
        hle | ⟨u', hu', h_lt_bound, hlt⟩ | hsep
      · exact Or.inl ⟨u, hu1, Or.inl hle⟩
      · have h_u_prime_ne_zero : log_sum_over_places X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact not_lt_zero hlt
        obtain ⟨π', h1, h2, h3⟩ := valuation_pi_adjustment h_level_bound_2 pi_ne_zero_2 h_u_prime_ne_zero hlt
        refine Or.inr (Or.inr ⟨u', ?_, h_lt_bound, π', h1, h2, valuation_inverse_bound_transfer X pi_ne_zero_2 h3 hP⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (valuation_set_bound_monotone X ?_ hsep))
        rw [← Function.iterate_succ_apply' G (k + 1) s]
        exact hsG (k + 1) (by omega)
  rcases key L le_rfl with h | h | ⟨u, -, hu1, π, h_level_bound_2, pi_ne_zero_2, hP⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨u, hu1, Or.inr ⟨π, h_level_bound_2, pi_ne_zero_2, hP⟩⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
