import Proofs.matrix_mixing_variance
import Proofs.group_action_sum_free
import Proofs.good_regime_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz inv_sq scaled_lambda ratio_mod_p)

section Order
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem approx_scaling_lattice_approximation_construction {δ : ℝ} {x y : (product_finite_type → Γ) → W.M.F} (h : pairwise_approximate_independence δ x y) (c : ℝ≥0) :
    pairwise_approximate_independence (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← smul_sup_2, ← smul_sup_2, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem approx_monotone {δ δ' : ℝ} {x y : (product_finite_type → Γ) → W.M.F} (h : pairwise_approximate_independence δ x y) (hδ : δ ≤ δ') : pairwise_approximate_independence δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem equivalence_scaling {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun E => c • x E :=
  ⟨weighted_triple_approximation.equivalence_preserved_under_scaling hx.eqv c, fun E hE => (hx.phi_satisfies_property E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem approx_triangle_via_le (hT : equivalence_locality_composition) {b : ℝ} {x y z : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y)
    (hz : Eqv z) (h : Le x y) (h' : pairwise_approximate_independence b y z) : pairwise_approximate_independence (2 * b) x z :=
  approx_iff_eventwise.2 fun E' h_k_exists_2 => by
    simpa using hT hx hy (hz.holds_operator_norm_indicator_properties h_k_exists_2) (top_le_preimage_iff_mem.1 h) (approx_iff_eventwise.1 h' E' h_k_exists_2)

private theorem approx_triangle_via_approx (hT : equivalence_locality_composition) {b : ℝ} {x y z : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y)
    (hz : Eqv z) (h : pairwise_approximate_independence b x y) (h' : Le y z) : pairwise_approximate_independence (2 * b) x z :=
  approx_iff_eventwise.2 fun E' h_k_exists_2 => by
    simpa using hT hx hy (hz.holds_operator_norm_indicator_properties h_k_exists_2) h (approx_iff_eventwise.1 (top_le_preimage_iff_mem.1 h') E' h_k_exists_2)

omit [NeZero p] in
private theorem norm_bound_log_card {x : (product_finite_type → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : eqv_and_measurable_structure x)
    (h : Le x fun E => R • algebraic_zeros_property W E) {E : product_finite_type → Γ} (hE : proper_analytic_action_data E) :
    hermitian_norm (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : Le (fun E => R⁻¹ • x E) (algebraic_zeros_property W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := weighted_triple_approximation.equiv_map_norm_bound (equivalence_scaling hx R⁻¹) h' hE
  rw [gauss_valuation_smul] at key
  have hR' : (0 : ℝ) < R := hR
  calc hermitian_norm (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * hermitian_norm (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section ultrafilter_limit_structure_reduction_valuation_roth
variable [growth_parameters] {n a : ℕ} {s : Sc}

private theorem parameter_bounds_from (h : pos_def_separated_adjoint_bounded n a s) :
    (10 : ℝ) ^ 6 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ∧ (2 : ℝ) ^ n ≤ s.J ∧ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, implies_hecke_eigenvec_and_sl2_triple_3, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := (bounded_height_framework_2.schanuel_constants_2.bound_by_million le_rfl).trans hT
  have flat_subproperty_from_valuation_separation : 1 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := le_trans (by norm_num) ht
  have hE : tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ flat_subproperty_from_valuation_separation h.exponent).trans implies_hecke_eigenvec_and_sl2_triple_3
  have l_ne_one : 1 ≤ s.lam := (one_le_pow₀ flat_subproperty_from_valuation_separation).trans hE
  have h_compat_2 : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ l_ne_one growth_parameters.h_be_lower_bound).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ l_ne_one (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by nlinarith)).trans hE, l_ne_one, h_compat_2, hE⟩
  calc (2 : ℝ) ^ n ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by nlinarith)
    _ ≤ s.J := hE.trans (hl.trans h_compat_2)

private theorem zmod_congruence_result (h : pos_def_separated_adjoint_bounded n a s) {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} (hX : proper_analytic_action_data X)
    (hq : s.weight_function_sieve_bilinear_intersection_axioms n 10 1 ≤ q) : parameter_size_constraints_complexity_degree_bounds s n 10 (term_inv X) := by
  obtain ⟨-, h_ineq_5, -, l_ne_one, h_compat_2, -⟩ := parameter_bounds_from h
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := l_ne_one.trans ((le_self_pow₀ l_ne_one (by norm_num)).trans h_compat_2)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.weight_function_sieve_bilinear_intersection_axioms n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.weight_function_sieve_bilinear_intersection_axioms, Sc.lift_to_extended_index, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ left_kernel_of_one_minus_eps (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ left_kernel_of_one_minus_eps)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := modular_update_probability.exists_map_embedding hm hX (modular_update_probability.local_variable_independent_of_trivial hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : real_span_lie ((p.1 : ℕ) ^ n) (term_inv X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [real_span_lie, term_inv]
  rw [hrs]
  refine hτ.trans ?_
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h_pow_ineq_2 : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ zero_character_bounded_denominator, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ h_pow_ineq_2]; exact hpn
  have : q / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 h_pow_ineq_2]
  linarith
end ultrafilter_limit_structure_reduction_valuation_roth

section parameter_constraints_germ_weight_and_complexity_bounds

private theorem sqrt_le_of_le_sq_lattice_approximation_construction {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem large_param_inequality_chain {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ) (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (reduction_coordinate_height_dichotomy : t ^ 6 ≤ ε ^ 3 * l) (h_sigma_exists_2 : 0 ≤ σ) (hσ1 : σ ≤ 1) (h_sigma_sq_eq : σ ^ 2 = t * ε) (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (left_kernel_of_one_minus_eps : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) + (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have flat_subproperty_from_valuation_separation : 1 ≤ t := le_trans (by norm_num) ht
  have height_of_pair_u_one : 1 ≤ t ^ 2 := one_le_pow₀ flat_subproperty_from_valuation_separation
  have hP0 : 0 ≤ P := by linarith
  have h_delta_bound_7 : 0 ≤ ρ := by linarith
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_mem_ioo : t * ε ≤ 1 := by rw [← h_sigma_sq_eq]; nlinarith
  have epsilon_minus_one_mem : ε ≤ 1 := by nlinarith
  have h_eps_le_sigma : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le h_sigma_exists_2 two_ne_zero).1 (by rw [h_sigma_sq_eq]; nlinarith)
  have h_bound_61 : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have h_rho_bound : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) height_of_pair_u_one
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have l_ne_one : 1 ≤ l := by linarith
  have h_last_bound_2 : 0 ≤ l := by linarith
  have h_eps_cubed_le_eps : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h_phi_expand : t ^ 6 ≤ ε * l := reduction_coordinate_height_dichotomy.trans (mul_le_mul_of_nonneg_right h_eps_cubed_le_eps h_last_bound_2)
  have h_pow_bound_2 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
  have eps_l_le_p_mul : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have bound_30_le : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have h_lower_bound_17 : 30 ≤ P * σ * l := bound_30_le.trans hed
  have h_l_t_pe_l_bound : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have h_closed_ball_prop : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [h_sigma_sq_eq]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right h_closed_ball_prop (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left bound_30_le (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    sqrt_le_of_le_sq_lattice_approximation_construction (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have pfaffian_as_determinant_of_submatrix : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine sqrt_le_of_le_sq_lattice_approximation_construction (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left h_l_t_pe_l_bound (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt h_delta_bound_7
    have pair_three_eq_not : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have h_rho_cond : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have h_factorization_4 : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed h_delta_bound_7
  have rho_bound_lower : 30 ≤ ρ * (P * ε * l) := bound_30_le.trans (le_mul_of_one_le_left (by positivity) hρ)
  have mul_le_mul_right_3 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have mul_le_mul_scaled := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have h_mul_le_mul_21 := mul_le_mul_of_nonneg_left hs1 h_delta_bound_7
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have p_eps_le_rho_p_eps : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have h_max_lt : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le l_ne_one height_of_pair_u_one
  have one_le_pow_255 : 1 ≤ l ^ 255 := one_le_pow₀ l_ne_one
  have l_pow_le : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ l_ne_one (by norm_num)
  have h_power_bound_4 : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ l_ne_one (by norm_num)
      _ ≤ J := left_kernel_of_one_minus_eps
  have h_nonneg_rho_p_t_sq : 0 ≤ ρ * P * t ^ 2 := by positivity
  have p_le_pt2 : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 height_of_pair_u_one
  have one_le_pow_eighteen : 18 * P * t ^ 2 ≤ l := by linarith
  have h_pow_le_pow_11 : 20 * (ρ * P) ≤ l := by linarith
  have h_sub_ne_zero : 9 * P ≤ l := by linarith
  have h_mul_le_4 := mul_le_mul_of_nonneg_right one_le_pow_eighteen h_last_bound_2
  have h_bound_88 := mul_le_mul_of_nonneg_right hl h_last_bound_2
  have mul_pow_le := mul_le_mul_of_nonneg_right h_pow_le_pow_11 (by positivity : 0 ≤ l ^ 255)
  have mul_le_right_3 := mul_le_mul_of_nonneg_right h_sub_ne_zero (by positivity : 0 ≤ l ^ 255)
  have h_mul_le_10 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have h_at_a_eq_y := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have h_mul_le_mul_16 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have mul_le_scaled_3 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have h_mul_le_mul_13 := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨bound_30_le, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end parameter_constraints_germ_weight_and_complexity_bounds

private theorem gauss_sum_real_part_bound {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) : |(term_inv X ω : ℝ)| ≤ q := by
  simp only [term_inv]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem opaque_13_hypothesis_implication (h_base_point : base_point_existence_lattice_approximation_construction_3) (h_param_constraints : parameter_constraints_lattice_approximation_construction) (galois_equiv : box_combining_step)
    (h_error_bounds : modular_lifting_step) (h_equivariant_lift : equivariant_lift_commutes) (h_lifted_expr_dist : lifted_expression_distance_bounds) (h_sobolev_bounds : sobolev_fourier_coefficient_bounds)
    (h_lattice_equivariance : intermediate_level_approximation) (locality_composition : equivalence_locality_composition) (equiv_class_approx : equivalence_class_approximation_package)
    (equivariant_height_hyp : equivariant_height_invariance) (h_approx_transfer : refined_approximation_transfer) (w_scaled_approx_bound : scaled_approximation_distance_bound_lattice_approximation_construction_3) : level_induction_step := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, h_y_witness_2, is_step_fn, hyL⟩ := h1
  obtain ⟨y', y_prime_exists, h_y_exists_5, y_exists_2⟩ := h0
  have auxiliary_type_unit_fin2_or_empty := h_base_point hadm
  obtain ⟨rho_cont_diff, h_reduction_coord, reduction_coordinate_height_dichotomy, hsq, -, -, nonvanishing_log_3, nonvanishing_log_representation⟩ := h_param_constraints hadm
  obtain ⟨ht, -, h_param_5, l_ne_one, h_compat_2, exp_nilpotent_intertiner⟩ := parameter_bounds_from hadm
  have flat_subproperty_from_valuation_separation : 1 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := le_trans (by norm_num) ht
  have height_of_finite_family_nonneg : 0 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by linarith
  have h_scaled_var_ge_one : (1 : ℝ) ≤ N_j_criterion n a s := by exact_mod_cast rho_cont_diff
  have hε : 0 < sqrt_expression_nr n a s := pow_pos (inv_pos.2 (by linarith)) _
  have h_defect_lower_bound : 1 ≤ modified_energy_functional a s := by linarith
  have h_sigma_exists_2 := Real.sqrt_nonneg (tower_monotonicity_hilbert_irreducibility_nullstellensatz s * sqrt_expression_nr n a s)
  have hσ1 : √(tower_monotonicity_hilbert_irreducibility_nullstellensatz s * sqrt_expression_nr n a s) ≤ 1 := by nlinarith [one_le_pow₀ (n := n + 1) h_defect_lower_bound]
  have h_sigma_sq_eq : √(tower_monotonicity_hilbert_irreducibility_nullstellensatz s * sqrt_expression_nr n a s) ^ 2 = tower_monotonicity_hilbert_irreducibility_nullstellensatz s * sqrt_expression_nr n a s := Real.sq_sqrt (by positivity)
  have h_mem_cast : (s.s_eq_lam : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := (bounded_height_framework_2.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ)).trans hadm.ok.1
  have h_det_norm_lower_bound : 40 * (N_j_criterion n a s : ℝ) * modified_energy_functional a s ^ k * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 ≤ s.lam := by
    have h_scaled_variance : (N_j_criterion n a s : ℝ) = 8 * n * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
    have hk : modified_energy_functional a s ^ k ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ ((2 * a + 2) * n) := by
      rw [modified_energy_functional, ← pow_mul]
      exact pow_le_pow_right₀ flat_subproperty_from_valuation_separation (Nat.mul_le_mul_left _ (by omega))
    have cube_root_lower_bound : (320 : ℝ) ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [h_scaled_variance]
    calc 40 * (8 * n * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a)) * modified_energy_functional a s ^ k * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2
        ≤ 40 * (8 * tower_monotonicity_hilbert_irreducibility_nullstellensatz s * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a)) * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ ((2 * a + 2) * n) * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 2 := by gcongr
      _ = 320 * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 3 * tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by nlinarith)
      _ ≤ s.lam := exp_nilpotent_intertiner
  obtain ⟨n1, real_combined_power_bound, degree_triple, square_cubic_bound, triple_product_cubic_bound, product_bound_cubic_analytic_iteration_bounds, main_hypotheses_chain_one_2, h_cubic_analytic_bound, product_bound_cubic, h_bound_2, h_analytic_bound, h_pow_ne_zero_7, h_cubic_bound_13⟩ :=
    large_param_inequality_chain (e := modified_energy_functional a s ^ k * sqrt_expression_nr n a s * s.lam) (d := modified_energy_functional a s ^ k * √(tower_monotonicity_hilbert_irreducibility_nullstellensatz s * sqrt_expression_nr n a s) * s.lam) ht h_scaled_var_ge_one
      h_reduction_coord hε reduction_coordinate_height_dichotomy h_sigma_exists_2 hσ1 h_sigma_sq_eq (one_le_pow₀ h_defect_lower_bound) h_det_norm_lower_bound h_compat_2 rfl rfl
  rw [← show s.sc_inv_lam_pow_c 1 = s.lam⁻¹ ^ 1 from rfl] at h_cubic_analytic_bound product_bound_cubic
  set θ := epsilon_bound_probabilistic_independence_bounds (offset_param n a s) s.s_eq_lam with h_theta_def
  have h7 : ∀ p : divisibility_constraints_full 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (auxiliary_type_unit_fin2_or_empty p).1.computable_height_growth_bound_under_hypotheses
  choose y₄ choose_y4 using fun p => h_equivariant_lift (W := (𝒮 p).W) θ (h7 p) (h_y_witness_2 p) (y_prime_exists p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ offset_param n a s := add_nonneg (by unfold inv_sq; positivity) (by positivity)
    rw [h_theta_def, epsilon_bound_probabilistic_independence_bounds, Real.coe_toNNReal', h_mem_cast]
    exact max_le (by nlinarith) (by linarith)
  have h_weight_mono : ∀ {i i' : ℕ}, i ≤ i' → s.weight_function_sieve_bilinear_intersection_axioms n 10 i ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 i' := fun h => by
    have hb : 1 ≤ s.lift_to_extended_index n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := l_ne_one.trans ((le_self_pow₀ l_ne_one (by norm_num)).trans h_compat_2)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have sc_lower_bound := s.sc_lower_bound_sc_parameter_definitions n 10 1
  have lower_bound_3 := s.sc_lower_bound_sc_parameter_definitions n 10 (2 * n + 50 - k)
  have : NeZero (s.weight_function_sieve_bilinear_intersection_axioms n 10 1) := ⟨by omega⟩
  have : NeZero (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := box_existence lower_bound_3 sc_lower_bound (box_dim := 0) (box_nat := 1) fun h => Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : proper_analytic_action_data B.X := chain_of_boxes.construction_satisfies_property_good_regime_eventual_bounds lower_bound_3 B.box_dim
  have hY : proper_analytic_action_data B.Y := chain_of_boxes.construction_satisfies_property_good_regime_eventual_bounds sc_lower_bound B.box_nat
  have h_entropy_subadd : proper_analytic_action_data B.Box_g6_eval := hX.loc_rename _
  have h1K : s.weight_function_sieve_bilinear_intersection_axioms n 10 1 ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k) := h_weight_mono (by omega)
  obtain ⟨u1, lift_bound_2, h_gauss_bound⟩ := hyL (term_inv B.X) (zmod_congruence_result hadm hX h1K) (gauss_sum_real_part_bound B.X)
  obtain ⟨u0, h_u0, h_zmod_lift⟩ := y_exists_2 (term_inv B.Y) (zmod_congruence_result hadm hY le_rfl)
    fun ω => (gauss_sum_real_part_bound B.Y ω).trans (by exact_mod_cast h_weight_mono (by omega))
  obtain ⟨u, b, hu, h_destruct_3, bm_def⟩ := galois_equiv (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ) (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ lift_bound_2 h_u0 real_combined_power_bound degree_triple n1 (fun p => ⟨h_y_witness_2 p, y_prime_exists p⟩) choose_y4 h_gauss_bound h_zmod_lift
  have hJ1 : (1 : ℝ) ≤ s.J := l_ne_one.trans ((le_self_pow₀ l_ne_one (by norm_num)).trans h_compat_2)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : divisibility_constraints_full 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (auxiliary_type_unit_fin2_or_empty p).2.2.2.trans (by
      have : (s.weight_function_sieve_bilinear_intersection_axioms n 10 1 : ℝ) ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) := by exact_mod_cast h_weight_mono (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 1)])
  have hsize : ∀ p : divisibility_constraints_full 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ 2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (auxiliary_type_unit_fin2_or_empty p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.weight_function_sieve_bilinear_intersection_axioms n 10 1 : ℝ) ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) := by exact_mod_cast h_weight_mono (by omega)
      linarith only [this, h2, h3]
    · have := nonvanishing_log_3 (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ 2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by exact_mod_cast h_weight_mono (by omega)
      have hpos : (0 : ℝ) < s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k) := by exact_mod_cast (by omega : 0 < s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k))
      have h_last_bound_2 : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.sc_lower_bound_sc_parameter_definitions n 10 (3 *       n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have h_lam_le_j_2 : s.lam ≤ s.J := (le_self_pow₀ l_ne_one (by norm_num)).trans h_compat_2
      calc Real.log (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) := Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) := le_mul_of_one_le_left h_last_bound_2 (by linarith only [hn1])
        _ ≤ s.J := by linarith only [nonvanishing_log_representation, h_param_5, h_lam_le_j_2]
  have h_lattice_approx : ∀ p, local_data_structure_lattice_approximation_construction B.Box_g6_eval id (b p) (j + 1) (2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨h_entropy_subadd.1, h_entropy_subadd, h_destruct_3 p, hsize p⟩
  have local_data : ∀ p, local_data_structure_lattice_approximation_construction B.Box_g6_eval id (N_j_criterion n a s • b p) (j + 1) (2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨h_entropy_subadd.1, h_entropy_subadd, weighted_triple_approximation.cond_set_closed_smul (h_destruct_3 p) _, hsize p⟩
  have proper_analytic_fun := fun p (hp : ∀ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n), proper_analytic_action_data E →
      probability_x (fun ω => E ω ≠ real_span_lie _ (term_inv B.Box_g6_eval) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (modified_energy_functional a s ^ k * sqrt_expression_nr n a s * s.lam)) =>
    equiv_class_approx (N_j_criterion n a s) (auxiliary_type_unit_fin2_or_empty p).1 hj1 (h_lattice_approx p) (choose_y4 p).1 (hpn p) hp
  choose Y eval_option_bound using fun p => equivariant_height_hyp (W := (𝒮 p).W) s.s_eq_lam (local_data p)
  have h_ae_nonsingular : almost_every_def (2 * (9 * modified_energy_functional a s ^ k * sqrt_expression_nr n a s) + s.sc_inv_lam_pow_c 1) fun p =>
      dist (A.fiber_map_x p.1 (N_j_criterion n a s • u)) ((𝒮 p).map_2 (N_j_criterion n a s • b p)) ≤
        N_j_criterion n a s * (7 * (modified_energy_functional a s ^ k * sqrt_expression_nr n a s * s.lam)) ∧
      equivariant_projection B.Box_g6_eval id (N_j_criterion n a s • b p) (j + 1) (2 * (s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * N_j_criterion n a s * (12 * (modified_energy_functional a s ^ k * sqrt_expression_nr n a s * s.lam))) :=
    bm_def.mono le_rfl fun p hp => ⟨by
      rw [adelic_structure.proj_smul_x, dense_embedding_data.map_preserves_nnneg_smul, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
      exact mul_le_mul_of_nonneg_left hp.1 (N_j_criterion n a s).2, (proper_analytic_fun p hp.2.2).1⟩
  obtain ⟨sieve_existence, h_sieve_result⟩ := h_error_bounds (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j := j + 1) (Q := s.weight_function_sieve_bilinear_intersection_axioms n 10 (2 * n + 50 - k))
    (Z := B.Box_g6_eval) (x := id) (v := N_j_criterion n a s • u) (b := fun p => N_j_criterion n a s • b p) (Y := Y) hA hadm (by omega) (by omega)
    hj1 (h_weight_mono (by omega)) (hu.smul hA _) square_cubic_bound triple_product_cubic_bound local_data eval_option_bound h_ae_nonsingular
  refine ⟨Y, fun p => (eval_option_bound p).1, ?_, fun V hV h_decomp_component => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at h_decomp_component
    obtain ⟨w, hw, h_witness_28⟩ := h_sieve_result V hV h_decomp_component
    rw [pow_succ (modified_energy_functional a s) k]
    exact ⟨w, hw.mono product_bound_cubic_analytic_iteration_bounds main_hypotheses_chain_one_2, h_witness_28.mono product_bound_cubic h_cubic_bound_13⟩
  rw [pow_succ (modified_energy_functional a s) k, Nat.add_sub_add_right]
  refine (((is_step_fn.holds_for_and h_y_exists_5).holds_for_and bm_def).holds_for_and sieve_existence).mono h_cubic_analytic_bound fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ => ⟨?_, ?_, fun E hE => (Hp E hE).trans h_pow_ne_zero_7⟩
  ·
    obtain ⟨rational_to_complex_matrix_embedding, h_q_ne_zero, h_obtained_11⟩ := h_sobolev_bounds (L := T.low p) (auxiliary_type_unit_fin2_or_empty p).1 (auxiliary_type_unit_fin2_or_empty p).2.2.1 (auxiliary_type_unit_fin2_or_empty p).2.1 rho_cont_diff rfl hjn
    have h_height_nonneg_4 := (h_lifted_expr_dist (h7 p) h_q_ne_zero (h_y_witness_2 p) (y_prime_exists p) (choose_y4 p) height_of_finite_family_nonneg Hc.2.1).1 H1.1 H0.1
    have r := equivalence_scaling h_q_ne_zero.Z_equiv.1 s.s_eq_lam
    have ultrametric_bounded_growth_conclusion := approx_triangle_via_le locality_composition r.eqv (equivalence_scaling h_q_ne_zero.Z_equiv.2.2 _)
      (weighted_triple_approximation.equivalence_preserved_under_scaling (choose_y4 p).1 _) h_obtained_11 (approx_scaling_lattice_approximation_construction h_height_nonneg_4 (N_j_criterion n a s))
    have lm := h_approx_transfer (auxiliary_type_unit_fin2_or_empty p).1 hj1 (local_data p) (eval_option_bound p) r (h_q_ne_zero.le.1.smul s.s_eq_lam)
      ((proper_analytic_fun p Hc.2.2).2.1 _ _ r.eqv (h_q_ne_zero.le.1.smul s.s_eq_lam) ultrametric_bounded_growth_conclusion)
    exact approx_monotone lm (by rw [h_mem_cast]; exact h_bound_2)
  ·
    obtain ⟨exponent_bound, tail_in_u, h_aux_result_2, unit_fin2_exists⟩ := h_lattice_equivariance (L := T.high p) (i := j - k) (j := j) (auxiliary_type_unit_fin2_or_empty p).1 (auxiliary_type_unit_fin2_or_empty p).2.2.1 rho_cont_diff
      (Nat.sub_le j k) hjn
    have h1_inner := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at h1_inner
    have group_action_theta_compatibility_for_rank_one := (h_lifted_expr_dist (h7 p) tail_in_u (h_y_witness_2 p) (y_prime_exists p) (choose_y4 p) height_of_finite_family_nonneg Hc.2.1).2 h1_inner H0.2.1
    have hR : (0 : ℝ≥0) < epsilon_bound_v2 (offset_param n a s) s.s_eq_lam :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, h_mem_cast]; linarith) (auxiliary_type_unit_fin2_or_empty p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := by
      refine sqrt_le_of_le_sq_lattice_approximation_construction height_of_finite_family_nonneg ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have h_j1_le_n : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right h_j1_le_n hp0).trans (auxiliary_type_unit_fin2_or_empty p).1.zero_adjoined_range.1
    have h_red : ∀ E : product_finite_type → ZMod ((p.1 : ℕ) ^ (j + 1)), proper_analytic_action_data E →
        hermitian_norm (N_j_criterion n a s • exponent_bound E) ≤ 2 * N_j_criterion n a s * s.s_eq_lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s := fun E hE => by
      rw [gauss_valuation_smul, h_mem_cast]
      have h1 := norm_bound_log_card hR tail_in_u.Z_equiv.2.2 tail_in_u.le.2.2 hE
      have h2 : (epsilon_bound_v2 (offset_param n a s) s.s_eq_lam : ℝ) ≤ 2 * s.lam := by
        rw [← h_mem_cast]; exact_mod_cast (auxiliary_type_unit_fin2_or_empty p).1.le.2.2
      have h3 : hermitian_norm (exponent_bound E) ≤ 2 * s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (N_j_criterion n a s : ℝ) * hermitian_norm (exponent_bound E) ≤ N_j_criterion n a s * (2 * s.lam * tower_monotonicity_hilbert_irreducibility_nullstellensatz s) :=
            mul_le_mul_of_nonneg_left h3 (N_j_criterion n a s).2
        _ = _ := by ring
    have h_aux_result_5 := w_scaled_approx_bound (auxiliary_type_unit_fin2_or_empty p).1 hj1 (local_data p) (eval_option_bound p) (equivalence_scaling tail_in_u.Z_equiv.2.2 _) rho_cont_diff h_red h_aux_result_2
      ((proper_analytic_fun p Hc.2.2).2.2 exponent_bound _ group_action_theta_compatibility_for_rank_one) Hp
    have hz : eqv_and_measurable_structure (digit_value (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).Z_equiv
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (h_lattice_equivariance (L := T.high p) (i := i) (j := j) (auxiliary_type_unit_fin2_or_empty p).1 (auxiliary_type_unit_fin2_or_empty p).2.2.1 rho_cont_diff (by omega) hjn).choose_spec.1.Z_equiv.1
    have valuation_sum_mul_mem_le := approx_triangle_via_approx locality_composition (eval_option_bound p).1 h_aux_result_2 (weighted_triple_approximation.equivalence_preserved_under_scaling hz.eqv _) h_aux_result_5 unit_fin2_exists
    exact approx_monotone valuation_sum_mul_mem_le (by rw [h_mem_cast]; exact h_analytic_bound)

end bounded_height_framework_2.E.lattice_approximation_construction
