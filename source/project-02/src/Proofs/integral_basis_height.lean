import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace integral_basis_height_monotone

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem evaluation_divisibility_monotone {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  unfold bounded_dependence_with_constant bounded_algebraic_dependence at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

theorem cone_rank_monotone {d : ℕ} (X : transcendence_basis_structure d) {s s' N : ℕ} {e : Fin N → X.K} (h : s ≤ s') (he : X.good_tuple_structure_truncated_gauge_approximation s e) :
    X.good_tuple_structure_truncated_gauge_approximation s' e := by
  unfold transcendence_basis_structure.good_tuple_structure_truncated_gauge_approximation at *
  exact ⟨he.1.trans h, fun i => evaluation_divisibility_monotone h (he.2 i)⟩

theorem monotone_in_order_parameter {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : bounded_approximation_structure s τ O) : bounded_approximation_structure s' τ O := by
  unfold bounded_approximation_structure at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => evaluation_divisibility_monotone h (hs i), hu⟩

theorem valuation_set_bound_monotone {d : ℕ} (X : transcendence_basis_structure d) {s s' : ℕ} {b : X.K} {S : Set X.K} (h : s ≤ s')
    (hb : X.denominator_clearing_pair_valuation_construction s b S) : X.denominator_clearing_pair_valuation_construction s' b S := by
  unfold transcendence_basis_structure.denominator_clearing_pair_valuation_construction at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, monotone_in_order_parameter h hO, evaluation_divisibility_monotone h hl, hbl, hS⟩

theorem integral_basis_tau_nonzero {d : ℕ} (X : transcendence_basis_structure d) (i : Fin X.n) : X.τ i ≠ 0 :=
  X.basis.1.ne_zero i

theorem n_le_g {d : ℕ} (X : transcendence_basis_structure d) : X.n ≤ d + 2 := by
  have hT : Function.Injective X.T := Function.Injective.of_comp X.basis.1.injective
  simpa using Fintype.card_le_of_injective X.T hT

theorem integral_basis_tau_valuation_one {d : ℕ} (X : transcendence_basis_structure d) {O : ValuationSubring X.K} (hO : X.good_function_structure_probabilistic_independence_bounds O) (i : Fin X.n) :
    O.valuation (X.τ i) = 1 := by
  unfold transcendence_basis_structure.good_function_structure_probabilistic_independence_bounds at hO
  have hT : X.T i ≠ 0 := by
    intro h
    apply integral_basis_tau_nonzero X i
    simp [transcendence_basis_structure.τ, h, X.zero]
  have := hO.2 (X.T i) 0 hT
  rwa [X.zero, sub_zero] at this

theorem integral_basis_tau_is_two {d : ℕ} (X : transcendence_basis_structure d) (i : Fin X.n) : bounded_dependence_with_constant 2 X.τ (X.τ i) := by
  unfold bounded_dependence_with_constant bounded_algebraic_dependence
  refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
  · rw [← sub_eq_add_neg, sub_ne_zero]
    exact fun h => Option.some_ne_none i (MvPolynomial.X_injective h).symm
  · have h1 := (bounded_poly_closure_properties_holds (Option (Fin X.n)) (Option (Fin X.n)) 0 0 0 0).2.2.1
    have hn := (bounded_poly_closure_properties_holds (Option (Fin X.n)) (Option (Fin X.n)) 1 0
      (MvPolynomial.X (some i)) 0).2.2.2.2.1 (h1 (some i))
    exact (bounded_poly_closure_properties_holds (Option (Fin X.n)) (Option (Fin X.n)) 1 0 (MvPolynomial.X none)
      (-MvPolynomial.X (some i)) ).2.2.2.2.2.1 (h1 none) hn
  · simp

theorem integral_basis_y_implies_tau {d s : ℕ} (X : transcendence_basis_structure d) (hy : X.good_tuple_structure_truncated_gauge_approximation s X.y) : X.good_tuple_structure_truncated_gauge_approximation s X.τ := by
  unfold transcendence_basis_structure.good_tuple_structure_truncated_gauge_approximation at *
  exact ⟨(n_le_g X).trans hy.1, fun i => evaluation_divisibility_monotone (by omega) (integral_basis_tau_is_two X i)⟩

theorem integral_basis_disc_times_tau_prod_inv {d : ℕ} (X : transcendence_basis_structure d) : log_sum_over_places X.D X.τ = ∏ i, (X.τ i)⁻¹ := by
  unfold log_sum_over_places
  have : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) = Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, X.dual a i, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [this, Matrix.det_diagonal]

theorem integral_basis_disc_tau_valuation_one {d : ℕ} (X : transcendence_basis_structure d) {O : ValuationSubring X.K} (hO : X.good_function_structure_probabilistic_independence_bounds O) :
    O.valuation (log_sum_over_places X.D X.τ) = 1 := by
  rw [integral_basis_disc_times_tau_prod_inv, map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_inv₀, integral_basis_tau_valuation_one X hO i, inv_one]

theorem valuation_pi_adjustment {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K} (pi_ne_zero_2 : π ≠ 0)
    (h_level_bound_2 : O.valuation π ≤ 1) (h_graded_reduction : 0 < k → O.valuation π < 1) (hk : 1 ≤ O.valuation (π ^ k * a))
    (ha' : a' ≠ 0) (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, π' ≠ 0 ∧ O.valuation π' ≤ 1 ∧ O.valuation π' < 1 ∧
      1 ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [mul_zero, map_zero] at hk
    exact absurd hk (not_le.mpr zero_lt_one)
  set ρ := a / a' with hρ
  have h_a_eq_rho_a_prime : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have h_delta_bound_3 : ρ ≠ 0 := div_ne_zero ha ha'
  have rho_cont_diff : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [h_a_eq_rho_a_prime, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := by gcongr
  rw [h_a_eq_rho_a_prime, map_mul, map_mul, map_pow] at hk
  by_cases hc : k = 0 ∨ O.valuation π ≤ O.valuation ρ
  · refine ⟨ρ, h_delta_bound_3, rho_cont_diff.le, rho_cont_diff, ?_⟩
    have house_pow_le_pow_house : O.valuation π ^ k ≤ O.valuation ρ ^ k := by
      rcases hc with rfl | hc
      · simp
      · exact pow_le_pow_left' hc k
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation ρ ^ k * (O.valuation ρ * O.valuation a') := by gcongr
      _ = O.valuation ρ ^ k * O.valuation ρ * O.valuation a' := by rw [mul_assoc]
  · rw [not_or, not_le] at hc
    refine ⟨π, pi_ne_zero_2, h_level_bound_2, h_graded_reduction (Nat.pos_of_ne_zero hc.1), ?_⟩
    rw [map_mul, map_pow, pow_succ]
    calc (1 : _) ≤ O.valuation π ^ k * (O.valuation ρ * O.valuation a') := hk
      _ ≤ O.valuation π ^ k * (O.valuation π * O.valuation a') := by gcongr; exact hc.2.le
      _ = O.valuation π ^ k * O.valuation π * O.valuation a' := by rw [mul_assoc]

end integral_basis_height_monotone

open integral_basis_height_monotone in
theorem integral_basis_height_monotone : relation_preserves_property_g_lift_preservation_main_theorems_3 := by
  intro G G' left_kernel_of_one_minus_eps hR s d L m X b O hy hL h_decomposition hms hb hO
  have hG := left_kernel_of_one_minus_eps.1
  have hsG : ∀ k ≤ L, G^[k] s ≤ G' s := fun k hk =>
    (hG.lift_iterate_monotone hk le_rfl).trans ((hG.iterate_le_bounded_iterate (h_decomposition.trans (hG.le_iterate_self 99 s))).trans
      (by simpa using left_kernel_of_one_minus_eps.2 s))
  have key : ∀ k ≤ L, X.relaxed_valuation_bound O L m b ∨ X.denominator_clearing_pair_valuation_construction (G' s) b {f | X.period_matrix_structure m f} ∨
      ∃ u : Fin X.n → X.K, X.good_tuple_structure_truncated_gauge_approximation (G^[k] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        log_sum_over_places X.D u ≠ 0 ∧ ∃ π : X.K, π ≠ 0 ∧ O.valuation π ≤ 1 ∧ (0 < k → O.valuation π < 1) ∧
          1 ≤ O.valuation (π ^ k * log_sum_over_places X.D u) := by
    intro k hk
    induction k with
    | zero =>
      have frame_derivative_formula := integral_basis_disc_tau_valuation_one X hO
      refine Or.inr (Or.inr ⟨X.τ, integral_basis_y_implies_tau X hy, integral_basis_tau_valuation_one X hO, ?_, 1, one_ne_zero, by simp,
        by simp, by rw [pow_zero, one_mul, frame_derivative_formula]⟩)
      intro h
      rw [h, map_zero] at frame_derivative_formula
      exact zero_ne_one frame_derivative_formula
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, hu0, π, pi_ne_zero_2, h_level_bound_2, h_graded_reduction, hπ⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k] s := hG.le_iterate_self k s
      rcases hR (G^[k] s) d m X b O u (cone_rank_monotone X hsk hy) (hms.trans hsk) (evaluation_divisibility_monotone hsk hb)
          hO hu hu1 hu0 with hle | ⟨u', hu', h_lt_bound, hlt⟩ | hsep
      · left
        unfold transcendence_basis_structure.relaxed_valuation_bound
        exact ⟨u, hu1, Or.inl hle⟩
      · have h_u_prime_ne_zero : log_sum_over_places X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact (not_lt.mpr zero_le) hlt
        obtain ⟨π', h0, h1, h2, h3⟩ := valuation_pi_adjustment pi_ne_zero_2 h_level_bound_2 h_graded_reduction hπ h_u_prime_ne_zero hlt
        refine Or.inr (Or.inr ⟨u', ?_, h_lt_bound, h_u_prime_ne_zero, π', h0, h1, fun _ => h2, h3⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (valuation_set_bound_monotone X ?_ hsep))
        rw [← Function.iterate_succ_apply' G k s]
        exact hsG _ hk
  rcases key L le_rfl with h | h | ⟨u, -, hu1, -, π, pi_ne_zero_2, -, h_graded_reduction, hπ⟩
  · exact Or.inl h
  · exact Or.inr h
  · left
    unfold transcendence_basis_structure.relaxed_valuation_bound
    exact ⟨u, hu1, Or.inr ⟨π, pi_ne_zero_2, h_graded_reduction hL, hπ⟩⟩

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
