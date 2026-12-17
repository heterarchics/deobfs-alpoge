import Proofs.valuation_order_scaling
import Proofs.coefficient_evaluation_powers
import Proofs.periodic_divisibility_symplectic
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (pred_pow_gauss_sum_identities decay_pow)
open theta_series_lie_algebra.valuation_gauss_sum_transcendence (wt pp indicator_index)

theorem weight_implies {L : ℕ} (hL : 0 < L) {a : lie_algebra_basis_structure (g + r)} {o : optional_ordered_pair r} (h : wt a = indicator_index o) : structure_factorization_bound L a :=
  ⟨o, 1, by rw [abs_one]; exact_mod_cast hL, fun j => by rw [Int.cast_one, one_mul, ← theta_series_lie_algebra.valuation_gauss_sum_transcendence.indicator_cast_eq, ← h]; rfl⟩
theorem wt_one_eq_degree (i : fin_g_coproduct (g + r)) : wt (Pi.single i 1 : lie_algebra_basis_structure (g + r)) = 0 ∨
    ∃ p, i = g_inverse_lipschitz g r (.inr (.inr p)) ∧ wt (Pi.single i 1 : lie_algebra_basis_structure (g + r)) = Pi.single p 1 := by
  by_cases h : ∃ p, i = g_inverse_lipschitz g r (.inr (.inr p))
  · obtain ⟨p, rfl⟩ := h
    exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  · exact .inl (funext fun j => Pi.single_eq_of_ne (fun e => h ⟨j, e.symm⟩) _)
theorem coprime_divisibility_implies_l_divides_A {L : ℕ} (hL : 0 < L) (h2 : IsCoprime (2 : ℤ) L) {A : matrix_over (g + r) ℤ}
    (s : p_adic_valuation_bound_spectral_decomposition_core L (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A)) (h : ∀ a, structure_factorization_bound L a → (L : ℤ) ∣ closure_transfer_across_spans (A *ᵥ a) a) : p_adic_valuation_bound_spectral_decomposition_core L A := by
  have swap_flag : ∀ a b, (L : ℤ) ∣ closure_transfer_across_spans (A *ᵥ a) b - closure_transfer_across_spans (A *ᵥ b) a := fun a b => by
    have : closure_transfer_across_spans (A *ᵥ a) b - closure_transfer_across_spans (A *ᵥ b) a = a ⬝ᵥ (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A) *ᵥ b := by
      rw [matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_antisymmetry a, sub_neg_eq_add, closure_transfer_across_spans, closure_transfer_across_spans, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Aᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  have l1 : ∀ i, structure_factorization_bound L (Pi.single i 1 : lie_algebra_basis_structure (g + r)) := fun i => by
    rcases wt_one_eq_degree i with e | ⟨p, -, e⟩
    · exact weight_implies (o := none) hL e
    · obtain ⟨o, ho⟩ := theta_series_lie_algebra.valuation_gauss_sum_transcendence.indicator_single_exists p; exact weight_implies hL (e.trans ho.symm)
  have choice_q_H_pi_bound : ∀ i j, i ≠ j → structure_factorization_bound L (Pi.single i 1 + Pi.single j 1 : lie_algebra_basis_structure (g + r)) := fun i j hij => by
    rcases wt_one_eq_degree i with e | ⟨p, rfl, e⟩ <;> rcases wt_one_eq_degree j with e' | ⟨p', rfl, e'⟩
    · exact weight_implies (o := none) hL (by rw [map_add, e, e', add_zero]; rfl)
    · obtain ⟨o, ho⟩ := theta_series_lie_algebra.valuation_gauss_sum_transcendence.indicator_single_exists p'; exact weight_implies hL (by rw [map_add, e, e', zero_add, ho])
    · obtain ⟨o, ho⟩ := theta_series_lie_algebra.valuation_gauss_sum_transcendence.indicator_single_exists p; exact weight_implies hL (by rw [map_add, e, e', add_zero, ho])
    · obtain ⟨o, ho⟩ := theta_series_lie_algebra.valuation_gauss_sum_transcendence.exists_single_sum_decomposition (i := p) (i' := p') fun e => hij (e ▸ rfl)
      exact weight_implies hL (by rw [map_add, e, e', ho])
  have b : ∀ i j, (L : ℤ) ∣ closure_transfer_across_spans (A *ᵥ Pi.single j 1) (Pi.single i 1) := fun i j => by
    by_cases e : j = i
    · rw [e]; exact h _ (l1 i)
    have k := dvd_add (dvd_sub (dvd_sub (h _ (choice_q_H_pi_bound j i e)) (h _ (l1 i))) (h _ (l1 j))) (swap_flag (Pi.single j 1) (Pi.single i 1))
    refine h2.symm.dvd_of_dvd_mul_left ?_
    convert k using 1
    simp only [mulVec_add, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_add_left_valuation_gauss_sum_transcendence, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_add_right_valuation_gauss_sum_transcendence]
    ring
  intro i j
  have := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.divisibility_of_component_valuation_gauss_sum_transcendence (l := L) (d := A *ᵥ Pi.single j 1) (fun x => by
    rw [matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_antisymmetry, dvd_neg, closure_transfer_across_spans, dotProduct_mulVec]
    refine Finset.dvd_sum (s := Finset.univ) fun i _ => Dvd.dvd.mul_right ?_ _
    have := b i j
    rwa [closure_transfer_across_spans, dotProduct_mulVec, dotProduct_single, mul_one] at this) i
  simpa using this

theorem main_congruence_result_valuation_equivalence_asymptotics (hA : special_element_action_statement) (H : theta_function_existence_statement) (lw : Lw g M) {c₀ : separating_model_data g M} {τ : ℂ → triplet_structure (g + r)} {R : multiplicative_submultiplicative (g + r)} {e L : ℕ}
    (hR : good_tuple_structure_polynomial_representation_and_determinant_solvers M R) (sq : (R.1 - 1) * (R.1 - 1) = 0) (p_adic_prime_nonzero : 0 < L) (countable_mv_polynomial : IsCoprime (2 * M : ℤ) L)
    (hu : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, τ u ∈ extended_siegel_domain g r ∧ theta_series_lie_algebra.co M (τ u) (none, c₀) ≠ 0 ∧ τ (u + e) = multiplicative_action_instance R.1 (τ u)) {s₀ ρ : ℚ} {μ k : ℤ} {D : ℕ}
    (hm : s₀ * e = μ) {a : lie_algebra_basis_structure (g + r)} {η : lie_algebra_basis_structure g} (exp_growth_rate : exponential_growth_rate (fun u => units_map_matrix L c₀ (τ u) ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η)) ρ)
    (e1 : D * ρ = k * s₀) : Q_symmetric L (R.1 - 1) (-2 * μ) a D k := by
  have M0 := lw_implies_positive_valuation_height_approximation lw
  obtain ⟨q, hq⟩ : 4 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
  obtain ⟨-, pm, κ, hκ⟩ := hA g r M lw c₀ R hR.1 fun a b => dvd_trans (by norm_num) (hR.2 a b)
  have w_is_grade_zero : ∀ x, wt ((R.1 - 1) *ᵥ x) = 0 := fun x => funext fun j => by
    rw [sub_mulVec, one_mulVec]; exact sub_eq_zero.2 (dot_product_tail_identity (pm L) x j)
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq w_is_grade_zero ⊢
  have up : ∀ n : ℕ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, u + n ∈ bounded_coefficient_condition_bounded_growth_radical := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, units_map_matrix L c₀ (τ u) x =
      (height_bounds_and_theta_series_approximation.epsilon_M M ^ κ) ^ n * units_map_matrix L c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hu _ (up (n * e) u a)
      rw [ih, (hκ _ bound_iterated k_leq_R_bound L p_adic_prime_nonzero).1, ← card_le_two_pow_T, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have integer_matrix_one : height_bounds_and_theta_series_approximation.epsilon_M M ^ (8 * M ^ 2) = 1 := matrix_quadratic_form_bounds.number_theoretic_transfer.R.exp_power_identity M0
  generalize hx : (4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η = x at exp_growth_rate
  have l1 : (L : ℂ) ≠ 0 := by exact_mod_cast p_adic_prime_nonzero.ne'
  obtain ⟨c, hc⟩ := symplectic_congruence_valuation.periodicity_implies_integer (w := (4 * q ^ 2 * closure_transfer_across_spans (ν *ᵥ x) x : ℤ) / L) (T := 8 * M ^ 2 * L * e) exp_growth_rate fun u a => by
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := hu _ (up (8 * M ^ 2 * L * e) u a)
    rw [it (8 * M ^ 2 * L) x u a, pow_right_comm, pow_mul, integer_matrix_one, one_pow, one_pow, one_mul,
      (theta_series_lie_algebra.valuation_gauss_sum_transcendence.co_nonvanishing_power H p_adic_prime_nonzero.ne' bound_iterated k_leq_R_bound).1.mem_open_map_mul x (((M : ℤ) ^ 2) • pp (ν *ᵥ x)) (by rw [map_smul]; push_cast; module)
        (by rw [map_smul, w_is_grade_zero, smul_zero]), matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_smul_left_valuation_gauss_sum_transcendence, complex_exponential_at_rational]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have g_inverse_lipschitz : 8 * M ^ 2 * μ * L ^ 2 * k = D * (L * c - 4 * q ^ 2 * closure_transfer_across_spans (ν *ᵥ x) x) := by
    have l1 : (L : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * L ^ 2 * e * e1 - 8 * M ^ 2 * L ^ 2 * k * hm
  refine ⟨4 * q ^ 2 * (8 * closure_transfer_across_spans (ν *ᵥ a) (p_is_unit η) + 8 * closure_transfer_across_spans (ν *ᵥ p_is_unit η) a + 4 * L * closure_transfer_across_spans (ν *ᵥ p_is_unit η) (p_is_unit η)) - c,
    (2 * M) ^ 2, countable_mv_polynomial.pow_left, ?_⟩
  rw [← hx] at g_inverse_lipschitz
  simp only [mulVec_add, mulVec_smul, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_add_left_valuation_gauss_sum_transcendence, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_add_right_valuation_gauss_sum_transcendence, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_smul_left_valuation_gauss_sum_transcendence, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_smul_right_valuation_gauss_sum_transcendence, hq] at g_inverse_lipschitz ⊢
  push_cast at g_inverse_lipschitz ⊢
  linear_combination -g_inverse_lipschitz
theorem divisibility_of_cross_product {L D : ℕ} {N N' : matrix_over (g + r) ℤ} {s s' k : ℤ} {a : lie_algebra_basis_structure (g + r)} (zero_pos_def : 0 < D) (h : Q_symmetric L N s a D k)
    (h' : Q_symmetric L N' s' a D k) : (L : ℤ) ∣ closure_transfer_across_spans ((s' • N - s • N') *ᵥ a) a := by
  obtain ⟨b, t, h1, h2⟩ := h
  obtain ⟨b', t', matrix_right_inverse, matrix_left_inverse⟩ := h'
  refine (h1.mul_left matrix_right_inverse).symm.dvd_of_dvd_mul_left ⟨t * s * b' - t' * s' * b, mul_left_cancel₀
    (show (D : ℤ) ≠ 0 by positivity) ?_⟩
  simp only [sub_mulVec, smul_mulVec, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_sub_left, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.symplectic_form_smul_left_valuation_gauss_sum_transcendence]
  linear_combination t * s * matrix_left_inverse - t' * s' * h2

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ x z : Γ} {ρ σ : ℚ}
def is_power_ratio (γ x : Γ) (ρ : ℚ) : Prop := ∃ (d : ℕ) (a : ℤ), 0 < d ∧ d * ρ = a ∧ x ^ d = γ ^ a
theorem power_ratio_iff_exponent_eq (h0 : 0 < γ) (h1 : γ ≠ 1) (hx : is_power_ratio γ x ρ) (hz : is_power_ratio γ z σ) (D : ℕ) (k : ℤ) :
    x ^ D = z ^ k ↔ D * ρ = k * σ := by
  obtain ⟨d, a, d0, e1, e2⟩ := hx
  obtain ⟨d', a', h_finrank_nonneg_2, f1, f2⟩ := hz
  have p1 : (x ^ D) ^ (d * d') = γ ^ (a * (D * d' : ℕ)) := by
    rw [_root_.zpow_mul, ← e2, _root_.zpow_natCast, ← pow_mul, ← pow_mul]; congr 1; ring
  have p2 : (z ^ k) ^ (d * d') = γ ^ (a' * (k * d)) := by
    rw [_root_.zpow_mul, ← f2, ← _root_.zpow_natCast (z ^ k), ← _root_.zpow_natCast z, ← _root_.zpow_mul,
      ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [← pow_left_inj₀ zero_le zero_le (mul_pos d0 h_finrank_nonneg_2).ne', p1, p2, (zpow_right_injective₀ h0 h1).eq_iff,
    ← Int.cast_inj (α := ℚ)]
  push_cast
  rw [← e1, ← f1, ← mul_right_inj' (show (d : ℚ) * d' ≠ 0 by positivity) (b := D * ρ)]
  constructor <;> intro h <;> linear_combination h
theorem power_ratio_mul_shift (h0 : 0 < γ) {E : ℕ} (h : is_power_ratio γ (γ ^ E * x) ρ) : is_power_ratio γ x (ρ - E) := by
  obtain ⟨d, a, d0, e1, e2⟩ := h
  refine ⟨d, a - (E * d : ℕ), d0, by push_cast; linear_combination e1, ?_⟩
  rw [zpow_sub₀ h0.ne', ← e2, mul_pow, ← pow_mul, zpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ h0.ne')]
end
theorem valuation_power_ratio_from_growth {s : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} (o : integrated s y u₀ O) {f w : ℂ → ℂ} (hw : analytic_function_algebraic_dependence s y w)
    (alpha_mul_w_zero : exponential_growth_rate w 1) (h : analytic_function_algebraic_dependence s y f) {ρ : ℚ} (h0 : 0 ≤ ρ) (a : exponential_growth_rate f ρ) : is_power_ratio (O.valuation (w u₀)) (O.valuation (f u₀)) ρ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 h0)
  have e : (ρ.den : ℚ) * ρ = k * 1 := by rw [Rat.den_mul_eq_num, hk]; simp
  refine ⟨ρ.den, k, ρ.pos, by simpa using e, ?_⟩
  rw [zpow_natCast, ← map_pow, ← map_pow]
  exact le_antisymm ((o.2.2 _ _ _ _ (pred_pow_gauss_sum_identities h _) (pred_pow_gauss_sum_identities hw _) (decay_pow a _) (decay_pow alpha_mul_w_zero _)).2 e.ge)
    ((o.2.2 _ _ _ _ (pred_pow_gauss_sum_identities hw _) (pred_pow_gauss_sum_identities h _) (decay_pow alpha_mul_w_zero _) (decay_pow a _)).2 e.le)
theorem valuation_mul_shift {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} {E : ℕ} {ρ : ℚ} (h : exponential_growth_rate (fun u => (s * ex u) ^ E * f u) ρ) :
    exponential_growth_rate f (ρ - E) := by
  obtain ⟨c, c0, h⟩ := h
  have s0 : (s : ℂ) ^ E ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hs.ne')
  refine ⟨c / s ^ E, div_ne_zero c0 s0, (h.div_const _).congr fun u => ?_⟩
  have e : ex (ρ * u) = ex u ^ E * ex ((ρ - E : ℚ) * u) := by
    rw [symplectic_congruence_valuation.exp_power_rule, ← symplectic_congruence_valuation.exp_addition_formula]; congr 1; push_cast; ring
  have a := pow_ne_zero E (symplectic_congruence_valuation.complex_exp_ne_zero_torus_fourier_theta_series u)
  have b := symplectic_congruence_valuation.complex_exp_ne_zero_torus_fourier_theta_series ((ρ - E : ℚ) * u)
  beta_reduce
  rw [e, mul_pow]
  generalize ex ((ρ - E : ℚ) * u) = B at b
  generalize ex u ^ E = A at a
  generalize (s : ℂ) ^ E = C at s0
  field_simp
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
