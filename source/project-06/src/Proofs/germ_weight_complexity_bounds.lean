import Proofs.iterated_size_bounds
import Proofs.germ_weight_complexity

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_3
open NumberField Module Height MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.distance_completeness smooth_proper_scheme_over_field
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility)
open bounded_height_framework.V.height_bound_roth_theorem.germ_weight_and_complexity_bounds (mk_germ_from_transcendence_basis)

namespace size_cost_growth_bounds

private theorem implies_germ_weight_and_complexity_bounds_2 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility 2 b P) : main_estimates_and_descent b P :=
  ⟨h.1, h.2⟩

private theorem implies_germ_weight_and_complexity_bounds_3 {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : main_estimates_and_descent g P) :
    choice_admissibility 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem eval_vanishes_monotone {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, boolean_component_weight⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, boolean_component_weight⟩

private theorem is_transcendence_basis_of_alg_indep_germ_weight_and_complexity_bounds {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, bounded_dependence_with_constant g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem nonzero_on_dense_open {k : Type} [Field k] {V : smooth_proper_scheme_over_field k} {D : V.divisor_data}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.ratio_regular_on_affine U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem germ_bound_monotone_subset {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : theory_with_continuous_lub F} {ℓ : ℝ} (hΦ : 𝒢.germ_log_inequality Φ N w ℓ) : 𝒢.germ_log_inequality Ψ N w ℓ := by
  obtain ⟨u, hu, left_kernel_of_one_minus_eps, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), left_kernel_of_one_minus_eps, hle⟩

private theorem power_max_bound {dual_pair_sep_val dual_pair_separation H Y S B E d s_eq_lam C1 diophantine_approximation_and_covering g : ℝ} (hsum : dual_pair_separation = dual_pair_sep_val) (v_le_bound_expr : dual_pair_separation ≤ 1 / B * H + E + 2 * d * s_eq_lam)
    (hH : H ≤ S * (Y + d * C1)) (h_alg_indep_apply : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * s_eq_lam + C1 ≤ diophantine_approximation_and_covering) (spectrum_map_comp : 0 ≤ C1) : dual_pair_sep_val ≤ 1 / (g + 1) * Y + (E + d * diophantine_approximation_and_covering) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have h_second : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd spectrum_map_comp]
  have h3 : d * (2 * s_eq_lam + C1) ≤ d * diophantine_approximation_and_covering := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith


variable {F : Type} [Field F] [NumberField F]

open Classical in
def log_norm_weighted_function {ι : Type} (κ : ι → F) (φ : F) (b : theory_with_continuous_lub F → ι) (T : Finset (theory_with_continuous_lub F)) (x : T → ℝ) (w : theory_with_continuous_lub F) : ℝ :=
  -Real.log (w.norm (κ (b w) / φ)) + if hw : w ∈ T then x ⟨w, hw⟩ else 0

private theorem log_norm_sum_decomposition (hPL : product_formula_axiom) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (b : theory_with_continuous_lub F → ι) (T : Finset (theory_with_continuous_lub F)) (x : T → ℝ) :
    (log_norm_weighted_function κ φ b T x).support.Finite ∧ ∑ᶠ w, log_norm_weighted_function κ φ b T x w =
      (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (κ (b w)))) + ∑ w : T, x w := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : theory_with_continuous_lub F) (y : F), y ≠ 0 → 0 < w.norm y := fun w y hy =>
    lt_of_le_of_ne (hm w y y).2.2.1 (Ne.symm fun h0 => hy ((hm w y y).2.2.2.1.mp h0))
  set A : theory_with_continuous_lub F → ℝ := fun w => -Real.log (w.norm (κ (b w))) with hA
  set B : theory_with_continuous_lub F → ℝ := fun w => Real.log (w.norm φ) with hB
  set X : theory_with_continuous_lub F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have existence_special_eigenvector : ∀ w, log_norm_weighted_function κ φ b T x w = A w + B w + X w := by
    intro w
    have hk := hpos w _ (hκ (b w))
    have hf := hpos w _ hφ
    have log_height_division_bound : w.norm (κ (b w) / φ) = w.norm (κ (b w)) * (w.norm φ)⁻¹ := by
      rw [div_eq_mul_inv, (hm w _ _).1, (hm w φ φ).2.1]
    have hl : -Real.log (w.norm (κ (b w) / φ)) = A w + B w := by
      rw [log_height_division_bound, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      simp only [hA, hB]
      ring
    by_cases hw : w ∈ T
    · simp only [log_norm_weighted_function, hl, hX, hw, ↓reduceDIte]
    · simp only [log_norm_weighted_function, hl, hX, hw, ↓reduceDIte]
  have vanishing_outside_t : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have h_good_sequence : A.support.Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨b w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one, neg_zero]
  have hBf : B.support.Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have h_last_mul_zero : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (vanishing_outside_t w (Finset.mem_coe.not.mp hT))
  have hAB : (Function.support fun w => A w + B w).Finite :=
    (h_good_sequence.union hBf).subset (Function.support_add _ _)
  have heq : log_norm_weighted_function κ φ b T x = fun w => A w + B w + X w := funext existence_special_eigenvector
  refine ⟨heq ▸ (hAB.union h_last_mul_zero).subset (Function.support_add _ _), ?_⟩
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (vanishing_outside_t w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  rw [heq, finsum_add_distrib hAB h_last_mul_zero, finsum_add_distrib h_good_sequence hBf, hsB, hXs, add_zero]

private theorem germ_divisibility_extension (hPL : product_formula_axiom) {𝒢 : Germ F} {Φ : Set 𝒢.K} {N M : ℕ+} (hNM : N ∣ M)
    {w : theory_with_continuous_lub F} {ℓ : ℝ} (hΦ : 𝒢.germ_log_inequality Φ N w ℓ) : 𝒢.germ_log_inequality Φ M w ℓ := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨u, hu, left_kernel_of_one_minus_eps, hle⟩ := hΦ
  refine ⟨u, hu, left_kernel_of_one_minus_eps, hle.trans ?_⟩
  have h := (hPL F).2.1 w N k
  have hk := ((hPL F).2.1 w k 1).1
  rw [h.2.1, Real.log_mul (zero_lt_one.trans_le h.1).ne' (zero_lt_one.trans_le hk).ne']
  have := Real.log_nonneg hk
  linarith

end size_cost_growth_bounds

open size_cost_growth_bounds in
theorem error_bound_main_implication_result : size_cost_growth_bounds := by
  intro hPL h_intro_var2 hr_applied hLP mem_v_all hSR hCe hBC h_bc sum_nonneg_2 hCF hPG e err h_option_equiv_eq
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  have hCF := hCF g
  obtain ⟨h_linear_tower_lower, h_r_le_k, rank_bound_4, h_pos_zero_two⟩ := linear_tower_lower_bounds g
  have bounded_dep_finite : ∀ m' ≤ g, (size (step_three g) + 2) ^ (m' + 3) ≤ size_bound_g g := fun m' hm' => size_depth_pow_leq_bound hm'
  have hframe := two_pow_exponent_sum_le_iterated_bound g n
  have upper_bound_le_iter := upper_bound_le_iterated_bound g n
  have h_card_fin_le_pow : ∀ s' x, s' ≤ g → x ≤ 2 ^ size_bound_g g → s' + x ≤ objective_function g := fun _ _ h1 h2 => sum_leq_v_bound h1 h2
  have h_sum_power_bound : ∀ s' m', s' ≤ g → m' ≤ g → s' + s' ^ m' ≤ objective_function g := fun _ _ h1 h2 => sum_power_le_v_bound h1 h2
  have eventually_near_zero_2 := iterate_bound_lower_estimate g n
  have h_bound_instance := g_leq_size_of_function_value g
  have hN : lift_scale_factor 1 (size (g + 1 + threshold_power (g + 1) 5)) = prime_factor_bound_diophantine_height_bounds_5 g := rfl
  unfold composite_bound_g_diophantine_height_bounds_5
  generalize step_three g = L₁ at hCF h_r_le_k h_pos_zero_two bounded_dep_finite hframe h_bound_instance
  generalize size_bound_g g = β₁ at bounded_dep_finite upper_bound_le_iter h_card_fin_le_pow
  generalize log_adjusted_bound g n = β₀ at hframe upper_bound_le_iter eventually_near_zero_2 ⊢
  generalize objective_function g = a₂ at h_linear_tower_lower h_r_le_k rank_bound_4 h_card_fin_le_pow h_sum_power_bound ⊢
  generalize prime_factor_bound_diophantine_height_bounds_5 g = N₁ at hN ⊢
  by_cases hx : has_small_degree_annihilator (e g β₀ (finrank ℚ F) + size (a₂ + threshold_power a₂ 3)) (P.extend_eval_to_K ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro b T Y W c h j hb hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have h_cost_monotone_2 : threshold_power a₂ 0 ≤ threshold_power a₂ 3 := function_monotone_in_k _ (by norm_num)
  have h_g_le_succ : g ≤ size (g + 1) := (Nat.le_succ g).trans (L_le_size_L _)
  obtain ⟨h_log_house_bound_9, shift_deriv, homogeneous_poly_deriv_at_zero⟩ := h_intro_var2 k V 𝒜.τ 𝒜.independent
  have hτ := is_transcendence_basis_of_alg_indep_germ_weight_and_complexity_bounds 𝒜.independent h_log_house_bound_9
  obtain ⟨z, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, h_z_in_analytic, h_lp_component, h_integrality⟩ := hLP k V F P
  have entries_in_z : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (h_z_in_analytic _).2 (((𝒜.variable_inclusion_map_substitution_polynomial_construction i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := mk_germ_from_transcendence_basis 𝒜 shift_deriv homogeneous_poly_deriv_at_zero hτ z h_lp_component h_integrality fun i => entries_in_z 0 (𝒜.base i)
  have complex_sign_to_zmod2 : z.val ∘ 𝒢.T = P.extend_eval_to_K ∘ 𝒜.τ := by
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
    rfl
  have h_not_bounded : ¬ has_small_degree_annihilator (size (a₂ + threshold_power a₂ 3)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (eval_vanishes_monotone (by omega) (complex_sign_to_zmod2 ▸ h'))
  have h_not_alg_dep : ¬ has_small_degree_annihilator (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (eval_vanishes_monotone (by omega) (complex_sign_to_zmod2 ▸ h'))
  have h_val_compat_2 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + threshold_power a' k' ≤ a₂ + threshold_power a₂ 3 →
      𝒢.valuation_compatibility_state_machine_expansion a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => h_not_bounded ⟨H, hH,
      ⟨(implies_germ_weight_and_complexity_bounds_2 hs).1.trans (size_monotone_inductive_step_arithmetic h3), (implies_germ_weight_and_complexity_bounds_2 hs).2.trans
        (Nat.pow_le_pow_right two_pos (size_monotone_inductive_step_arithmetic h3))⟩, h0⟩⟩
  have r_nonneg : ∀ k', k' ≤ 4 → 𝒢.valuation_compatibility_state_machine_expansion (g + 1) 2 (g + 1) k' := fun k' hk' =>
    h_val_compat_2 _ _ _ (by omega) le_rfl (by have := function_monotone_in_k (g + 1) hk'; omega)
  have radius_bound_2 : 𝒢.valuation_compatibility_state_machine_expansion (g + 1) 2 L₁ 3 := h_val_compat_2 _ _ _ (by omega) (by omega) (by omega)
  have h_val_compat_5 : 𝒢.valuation_compatibility_state_machine_expansion a₂ 2 a₂ 3 := h_val_compat_2 _ _ _ (by omega) le_rfl le_rfl
  have h_nonneg_product_8 : 𝒢.valuation_compatibility_state_machine_expansion a₂ 2 a₂ 0 := h_val_compat_2 _ _ _ (by omega) le_rfl (by omega)
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ f, bounded_dependence_with_constant g 𝒜.τ f → field_extension_data 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, implies_germ_weight_and_complexity_bounds_3 h_g_le_succ hb, h0⟩
  have h_valuation_cond_11 : ∀ i j, 𝒢.constrained_simplex 2 (g + 1) (𝒜.t i j) := fun i j => ⟨entries_in_z i j, log_height_upper_bound_height_bounds_and_monotonicity _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, bounded_dependence_with_constant g 𝒜.τ f → 𝒢.constrained_simplex 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (r_nonneg 3 (by norm_num)) (h_valuation_cond_11 0) 𝒜.unit_ratio_nonvanishing f (log_height_upper_bound_height_bounds_and_monotonicity f hf)
  have coefficients_realizable_as_mvpolynomials := fun L => (hr_applied F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have log_height_division_bound : ∀ x y : V.K, 𝒢.constrained_simplex 2 (g + 1) x → 𝒢.constrained_simplex 2 (g + 1) y → y ≠ 0 →
      𝒢.constrained_simplex 2 (g + 2 + threshold_power (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨kernel_nonzero, hyi⟩ := (hr_applied F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (r_nonneg 0 (by norm_num)) hy
    have hx2 : 𝒢.constrained_simplex 2 (g + 2) x := 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) hx'
    have hmul := size_bound_mul 𝒢 (coefficients_realizable_as_mvpolynomials (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (valuation_val_mul z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := valuation_one_is_one_height_bound_algebraic_independence z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, kernel_nonzero hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := valuation_val_mul z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i j, 𝒢.constrained_simplex 2 (g + 1 + threshold_power (g + 1) 1) (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_height_axioms_instance
    have h1 := (coefficients_realizable_as_mvpolynomials (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact h_valuation_cond_11 i j)
      (mvpolynomial_size_bound (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (bounded_poly_C le_rfl 1 (by norm_num)) (bounded_poly_X (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact h1
  set Φ : Set V.K := {f | bounded_dependence_with_constant (size L₁) 𝒜.τ f} with hΦ
  have center_eq_comap := hCe V.K (Fin V.dim) (size L₁) 𝒜.τ 𝒜.independent
  have hcard : Φ.ncard ≤ 2 ^ β₁ := center_eq_comap.2.trans (Nat.pow_le_pow_right two_pos
    (by rw [Fintype.card_fin]; exact bounded_dep_finite V.dim (by omega)))
  have h_mem_phi_iff : ∀ f, bounded_dependence_with_constant g 𝒜.τ f → f ∈ Φ := fun f hf => eval_vanishes_monotone h_bound_instance hf
  have one_mem_phi : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => by
    obtain ⟨-, H, hH, hs, h0⟩ := house_one_le_one_house_function_and_theta_polynomials i j
    exact eval_vanishes_monotone (size_monotone_inductive_step_arithmetic h_pos_zero_two) ⟨H, hH, implies_germ_weight_and_complexity_bounds_2 hs, h0⟩
  have h_bound_70 : ∀ u ∈ Φ, 𝒢.constrained_simplex 2 L₁ u := fun u hu => by
    have hu' : bounded_dependence_with_constant (size L₁) 𝒜.τ u := hu
    obtain ⟨H, hH, hb, h0⟩ := hu'
    exact hSR F (Fin s) 𝒢 (g + 1) 2 L₁ (𝒜.t 0) radius_bound_2
      (fun l => 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (h_valuation_cond_11 0 l)) 𝒜.unit_ratio_nonvanishing u
      ⟨H, hH, implies_germ_weight_and_complexity_bounds_3 le_rfl hb, h0⟩
  rcases h_option_equiv_eq F 𝒢 g (g + 1) L₁ β₀ center_eq_comap.1.toFinset (show V.dim ≤ g by omega) radius_bound_2 hframe
      ((Set.ncard_eq_toFinset_card Φ center_eq_comap.1).symm.le.trans
        (hcard.trans (Nat.pow_le_pow_right two_pos upper_bound_le_iter)))
      (fun u hu => h_bound_70 u (center_eq_comap.1.mem_toFinset.1 hu)) with hex | hgf
  · exact absurd hex h_not_alg_dep
  have h_shift_deriv_result := mem_v_all k V q s 𝒜 shift_deriv homogeneous_poly_deriv_at_zero
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (r_nonneg 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, h_valuation_cond_11 i j⟩) h_shift_deriv_result.1
  rw [hN] at hbc
  have hb1 : ∀ (w : theory_with_continuous_lub F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have h_w_lt_one : ∀ (w : theory_with_continuous_lub F) j, w.norm (z.val (𝒜.t (b w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.extend_eval_to_K (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
      exact hi j
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
    exact (hb w).2 i (hP i) _ (hb1 w _) hi' j
  have h_alg_indep_6 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have h_bounded_poly := sum_nonneg_2 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (r_nonneg 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => h_valuation_cond_11 i j) (fun i => ⟨nonzero_on_dense_open ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 h_alg_indep_6
    (fun i O hO l => (h_shift_deriv_result.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) b N₁
    h_w_lt_one
  rw [← evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
  have phi_bound : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_nonneg_expression : ∀ i, κ i ≠ 0 := fun i => nonzero_on_dense_open ⟨P.pt, hP i⟩ (hκ i).1
  have h_v_ne_zero : ∀ f : V.K, bounded_dependence_with_constant g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf rational_in_zmultiples_implies_zero =>
    ((hr_applied F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (r_nonneg 0 (by norm_num)) (hreg f hf)).1 rational_in_zmultiples_implies_zero
  set x : T → ℝ := fun w => -(c w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) - w.1.local_height_weight with h_x_def
  obtain ⟨hfin, h_f_property⟩ := log_norm_sum_decomposition hPL (fun i => z.val (κ i)) (fun i => h_v_ne_zero _ (hκ i).2 (h_nonneg_expression i))
    (z.val φ) (h_v_ne_zero _ hφ phi_bound) b T x
  have key := hgf (lift_scale_factor N₁ (size (a₂ + threshold_power a₂ 4)) *
      (N₁ ^ (g + 1) * lift_scale_factor N₁ (size (a₂ + threshold_power a₂ 5))))
    (log_norm_weighted_function (fun i => z.val (κ i)) (z.val φ) b T x) hfin (fun w => by
      refine germ_bound_monotone_subset (Φ := Φ) (fun u hu => center_eq_comap.1.mem_toFinset.2 hu) ?_
      obtain ⟨hq, hqv, -⟩ := log_height_division_bound (κ (b w)) φ (hreg _ (hκ _).2) (hreg _ hφ) phi_bound
      by_cases hw : w ∈ T
      · have h_denominator_bound := hD ⟨w, hw⟩
        have hpf := hCF k V q s 𝒜 shift_deriv K φ (κ (b w)) (b w) (Y ⟨w, hw⟩) (W ⟨w, hw⟩) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) h𝒜 ⟨P.pt, hP _⟩ homogeneous_poly_deriv_at_zero hK hφ (hκ _) h_denominator_bound.1 h_denominator_bound.2.1 h_denominator_bound.2.2.1 h_denominator_bound.2.2.2.1 h_denominator_bound.2.2.2.2
        have bilinear_form_add_left_pointwise_product_bilinear_shift := hPG F 𝒢 a₂ a₂ s g Φ (𝒜.t (b w)) φ (κ (b w)) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) w N₁ h_nonneg_product_8 center_eq_comap.1 (h_card_fin_le_pow _ _ (show s ≤ g by omega) hcard)
          (fun u hu => 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (h_bound_70 u hu))
          (fun i => h_mem_phi_iff _ (h𝒜.2 _ i)) (h_mem_phi_iff _ hφ) (h_mem_phi_iff _ (hκ _).2)
          (fun i => ⟨h_mem_phi_iff _ (h_denominator_bound.2.2.2.2 i).1, h_mem_phi_iff _ (h_denominator_bound.2.2.2.2 i).2⟩) hpf (h_w_lt_one w)
        have log_height_bound_2 : log_norm_weighted_function (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w)) / z.val φ)) +
              (-(c ⟨w, hw⟩ : ℝ) * Real.log (⨆ i, w.norm (z.val (h ⟨w, hw⟩ i))) +
                Real.log (⨆ i, w.norm (z.val (j ⟨w, hw⟩ i))) - w.local_height_weight) := by
          simp only [log_norm_weighted_function, hw, ↓reduceDIte, h_x_def]
        rw [log_height_bound_2]
        exact germ_divisibility_extension hPL (dvd_mul_right _ _) bilinear_form_add_left_pointwise_product_bilinear_shift
      · have bilinear_form_add_left_pointwise_product_bilinear_shift := (h_bc F 𝒢 a₂ a₂ s (𝒜.t (b w)) (κ (b w) / φ : V.K) w N₁ h_val_compat_5
          (fun j => 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (h_valuation_cond_11 _ j))
          (𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) hq) (h_w_lt_one w)).2
          (h_sum_power_bound s 𝒢.s (show s ≤ g by omega) (show V.dim ≤ g by omega))
          ((h_shift_deriv_result.2 (b w) ⟨P.pt, hP _⟩).1 K φ (κ (b w)) hK (hκ _).1).1
        have log_height_bound_2 : log_norm_weighted_function (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w) / φ))) := by
          simp only [log_norm_weighted_function, hw, ↓reduceDIte, hqv, add_zero]
        rw [log_height_bound_2]
        refine germ_divisibility_extension hPL ?_ (germ_bound_monotone_subset (fun u hu => ?_) bilinear_form_add_left_pointwise_product_bilinear_shift)
        · exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow _ (show V.dim + 1 ≤ g + 1 by omega)) dvd_rfl) _
        · rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact h_mem_phi_iff _ (h𝒜.2 _ i)
          · exact one_mem_phi _ i)
  have h_alg_indep_apply : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hS := sz_pos (g + 1 + threshold_power (g + 1) 3)
  have hSB := eventually_near_zero_2
  generalize size (g + 1 + threshold_power (g + 1) 3) = S at h_bounded_poly hS hSB
  generalize lift_scale_factor N₁ (size (g + 1 + threshold_power (g + 1) 5)) = N₃ at h_bounded_poly ⊢
  generalize lift_scale_factor N₁ (size (a₂ + threshold_power a₂ 4)) *
      (N₁ ^ (g + 1) * lift_scale_factor N₁ (size (a₂ + threshold_power a₂ 5))) = N₂ at key ⊢
  have spectrum_map_comp : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (Real.log_natCast_nonneg _))
  have hC : 2 * Real.log ((N₂ : ℕ) : ℝ) + (1 + 2 * Real.log ((N₃ : ℕ) : ℝ)) ≤
      1 + 2 * Real.log (((N₂ * N₃ : ℕ+) : ℕ) : ℝ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N₂.ne_zero) (Nat.cast_ne_zero.2 N₃.ne_zero)]
    exact le_of_eq (by ring)
  exact power_max_bound h_f_property key h_bounded_poly h_alg_indep_apply (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hC spectrum_map_comp

end bounded_height_framework.diophantine_height_bounds_3
