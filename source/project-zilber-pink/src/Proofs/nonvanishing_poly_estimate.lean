import Proofs.polynomial_coeff_bounds
import Proofs.scaled_rational_vanishing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.rational_polynomial_bounds
open MvPolynomial W V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M w r Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {y : vec_2 D.n ℝ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ}
  {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {A : Fin (derivation_as_end D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
theorem relation_preserved_on_nonzero_subset (a : ∀ j i, A j i ∈ algebraic_closure_Q_in_C) (h₁ : d₁ ∈ algebraic_closure_Q_in_C) (h₂ : d₂ ∈ algebraic_closure_Q_in_C)
    (h : vector_entries_in_subalgebra D.X (fun x (o : Option _) => o.elim (lam * taylor_determinant D β (sc_from_ack_two z A) x ^ w) (z x)) y) (h0 : sc_from_ack_two z A y 0 ≠ 0) :
    vector_entries_in_subalgebra {x ∈ D.X | sc_from_ack_two z A x 0 ≠ 0} (label_set w z β A lam d₁ d₂ i) y := by
  let l : Fin (derivation_as_end D + 1) → MvPolynomial (Option (Fin r)) algebraic_closure_Q_in_C := fun j => ∑ k, C ⟨A j k, a j k⟩ * X (some k)
  have e : ∀ (G : ℂ) x j, aeval (fun o : Option _ => o.elim G (z x)) (l j) = sc_from_ack_two z A x j := fun G x j => by
    simp only [l, map_sum, map_mul, aeval_C, aeval_X]; rfl
  refine h.bounded_div_instance (l 0) (fun o => o.elim (C ⟨d₂, h₂⟩ * X none) (·.elim (C ⟨d₁, h₁⟩ * X (some i)) (l ·.succ)))
    (·.elim (w * (derivation_as_end D + 1) + 1) fun _ => 1) (by rwa [e]) ⟨h.1, h0⟩ fun x m => ⟨m.1, by rw [e]; exact m.2, ?_⟩
  rintro (_ | _ | j) <;> simp only [Option.elim_none, Option.elim_some, e, map_mul, aeval_C, aeval_X, pow_one] <;> rfl

theorem countable_alg_closed {τ : Type} [Fintype τ] {x : τ → ℂ} {a : ℂ} {B : ℝ} {Q : ℕ} (h : bounded_height_algebraic_element B Q a x) :
    ∃ R : Polynomial (MvPolynomial τ algebraic_closure_Q_in_C), R ≠ 0 ∧ R.eval₂ (eval₂Hom algebraic_closure_Q_in_C.subtype x) a = 0 := by
  obtain ⟨P, a, b, -⟩ := h
  let ι : combined_structural_conditions_analytic_coordinate_subalgebra →+* algebraic_closure_Q_in_C := combined_structural_conditions_analytic_coordinate_subalgebra.subtype.codRestrict algebraic_closure_Q_in_C coeff_in_algebraic_closure
  refine ⟨_, (a.map (map ι)).ne_zero, ?_⟩
  rw [Polynomial.eval₂_map, ← b]
  exact congrArg (P.eval₂ · _) (ringHom_ext (fun r => by simp [ι]) fun k => by simp)

theorem analytic_at_coefficient (bs : divisibility_base_property) (bounded_of_succ : generic_point_dense_in_prime_variety_smoothness_elimination_density_2) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (analytic : covering_map_height_bound) (c : local_chart_structure_nonvanishing_interpolation D β cd) (E : embedding_data_automorphic_transfer_framework D M w z Δ) (proper_subgroup_existence : symmetric_matrix_def z A)
    {𝒰 : Set (Fin (derivation_as_end D + 1) → ℂ)} (block_to_move_alt : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • sc_from_ack_two z A p.1) 𝒰)
    (w_is_grade_zero : ∀ y ∈ D.X, ∀ l : ℂ, l • sc_from_ack_two z A y ∈ 𝒰 → taylor_determinant D β (sc_from_ack_two z A) y ≠ 0) {q : Fin (derivation_as_end D) → MvPolynomial (Fin (derivation_as_end D)) combined_structural_conditions_analytic_coordinate_subalgebra} {C : ℝ}
    (iterated_power_tower_bounded_height_finiteness : ∀ x, (∀ j, int_weight_to_lie x (q j) ≠ 0) → ∃ f, ∃ ψ : (Fin (derivation_as_end D) → ℂ) → Fin (derivation_as_end D) → ℂ, kl_pair_conditions q x f ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) ∧
        ‖∏ j, f j‖ ≤ C * ‖(fderiv ℂ ψ 0).det‖)
    (h : vector_entries_in_subalgebra {x ∈ D.X | sc_from_ack_two z A x 0 ≠ 0} (label_set w z β A lam d₁ d₂ i) y) (g_at_base : label_set w z β A lam d₁ d₂ i y none ≠ 0) {B : ℝ} {Q : ℕ}
    (al : ∀ o, bounded_height_algebraic_element B Q (label_set w z β A lam d₁ d₂ i y o) (ratio_sequence (sc_from_ack_two z A y))) :
    ∃ m m' : ℕ, ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ good_point_structure_analytic_rigidity_jet_transfer (label_set w z β A lam d₁ d₂ i y), v none ≠ 0 →
      (∀ k, int_weight_to_lie (v ∘ some ∘ some) (q k) ≠ 0) → ∃ f, kl_pair_conditions q (v ∘ some ∘ some) f ∧
        ‖v (some none) / v none * (∏ k, f k) ^ w‖ ^ N * ‖∏ k, f k‖ ^ m ≤ K * ‖v none‖ ^ m' := by
  refine ⟨w * (derivation_as_end D + 1) + 1, derivation_as_end D + 1, fun N => ⟨N * (derivation_as_end D + 1), Nat.le_mul_of_pos_right N (Nat.succ_pos _), ?_⟩⟩
  obtain ⟨K, K0, k⟩ := analytic D M w β (sc_from_ack_two z A) (z · i) 𝒰 N E.pos.2.1 E.pos.2.2.1 c.bs (linear_map_component_symplectic_property E A) (E.theta_specialization i) block_to_move_alt w_is_grade_zero
  refine ⟨(‖d₁‖ / ‖d₂ * lam‖) ^ (N * (derivation_as_end D + 1)) * |C| ^ (w * (N + 1) * (derivation_as_end D + 1) + 1) * K / ‖d₂ * lam‖ ^ (derivation_as_end D + 1),
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      (pow_nonneg (abs_nonneg _) _)) K0) (pow_nonneg (norm_nonneg _) _), fun v m v0 q0 => ?_⟩
  have id := c.lift_equiv (fun j => (linear_map_component_symplectic_property E A j).1.1) h.1.1 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1
    (right_ne_zero_of_mul (right_ne_zero_of_mul (div_ne_zero_iff.1 g_at_base).1)))
  obtain ⟨x, a, s0, rfl⟩ := main_theorem_vanishing_implication (lam := lam) (d₁ := d₁) (d₂ := d₂) (i := i) bs bounded_of_succ pr c E proper_subgroup_existence (fun P k => adic_complete_add_hom_zero.1 (h.closure_implies_universe_membership (some ∘ some)
    (fun F k => loc_nonvanishing_eventually id F fun x a b => k x ⟨a, b⟩) (fun o => countable_alg_closed (al o)) P fun x a => k x a.1 a.2) v m) v0
  obtain ⟨f, ψ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2⟩ := iterated_power_tower_bounded_height_finiteness _ q0
  have b := k x a ψ s0 r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table
  replace v0 : d₂ * lam * taylor_determinant D β (sc_from_ack_two z A) x ^ w ≠ 0 := (mul_assoc d₂ lam _).trans_ne (div_ne_zero_iff.1 v0).1
  rw [norm_mul, norm_pow] at b
  refine ⟨f, r1, ?_⟩
  have := rational_num_bound (norm_nonneg _) (norm_pos_iff.2 s0) (norm_pos_iff.2 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1 (right_ne_zero_of_mul v0)))
    (norm_nonneg _) (norm_nonneg d₁) (norm_pos_iff.2 (left_ne_zero_of_mul v0)) (abs_nonneg C)
    (etale_lifting_2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) b
  simpa only [label_set, alternating_bilinear_form_siegel_parabolic_covering, Option.elim_none, Option.elim_some, norm_mul, norm_div, norm_pow, mul_assoc] using this

end almost_complex_lattice_automorphic.smoothness_elimination_density.H.rational_polynomial_bounds
