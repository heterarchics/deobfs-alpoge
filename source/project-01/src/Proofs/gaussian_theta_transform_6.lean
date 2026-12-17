module
public import Proofs.cyclotomic_poly_eval
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

variable {g : ℕ}

private theorem primitive_root_8M2 {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (root_of_unity_exponential M) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  exact h

private theorem weighted_homogeneous_scaling_gaussian_theta_transformations_4 {M d : ℕ} {r : mv_poly_option_type g M}
    (hr : r.IsWeightedHomogeneous (option_degree_one g M) d) (t : ℂ) (v : derivation_rank_kernel_structure g M → ℂ) :
    aeval_to_complex (fun a => t * v a) r = t ^ d * aeval_to_complex v r := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq hp' hq' => rw [map_add, map_add, hp', hq', mul_add]
  | monomial m c hm =>
    subst hm
    simp only [aeval_to_complex, aeval_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      ← Finset.prod_pow_eq_pow_sum]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    cases o with
    | none => simp [option_degree_one]
    | some a => simp [option_degree_one, mul_pow]

private theorem transform_shift_formula {M : ℕ} (s : permutation_power_pair_type g M) (v : derivation_rank_kernel_structure g M → ℂ)
    (r : mv_poly_option_type g M) :
    aeval_to_complex v (permutation_power_endomorphism s r) =
      aeval_to_complex (fun a => root_of_unity_exponential M ^ (s.2 a : ℕ) * v (s.1 a)) r := by
  rw [permutation_power_endomorphism, ← AlgHom.comp_apply, comp_aeval, aeval_to_complex]
  refine congrArg (fun f => aeval f r) (funext fun o => ?_)
  cases o <;> simp

private theorem shift_preserves_weighted_homogeneity {M d : ℕ} (s : permutation_power_pair_type g M) {r : mv_poly_option_type g M}
    (hr : r.IsWeightedHomogeneous (option_degree_one g M) d) :
    (permutation_power_endomorphism s r).IsWeightedHomogeneous (option_degree_one g M) d := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q hp hq hp' hq' => rw [map_add]; exact hp'.add hq'
  | monomial m c hm =>
    subst hm
    have hX : ∀ o, (Option.elim o (X none) fun a =>
        (X none : mv_poly_option_type g M) ^ (s.2 a : ℕ) * X (some (s.1 a))).IsWeightedHomogeneous
          (option_degree_one g M) (option_degree_one g M o) := by
      intro o
      cases o with
      | none => exact isWeightedHomogeneous_X ℚ _ none
      | some a =>
        have h := ((isWeightedHomogeneous_X ℚ (option_degree_one g M) none).pow (s.2 a : ℕ)).mul
          (isWeightedHomogeneous_X ℚ (option_degree_one g M) (some (s.1 a)))
        simpa [option_degree_one] using h
    rw [bounded_height_framework_2.gaussian_theta_transformations.permutation_power_endomorphism, aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum m _), algebraMap_eq]
    exact (isWeightedHomogeneous_C _ c).mul (IsWeightedHomogeneous.prod _ _ _ fun o _ => (hX o).pow _)

private theorem eval2Hom_eq_eval2 {M : ℕ} (q : mv_poly_option_type g M) (x : invertible_matrix_opens g) :
    (aeval_to_cyclotomic g M q).1 x = aeval_to_complex (fun a => x.1 none * theta_series_zero_linear_term M (matrix_from_extended_function x.1) a) q := by
  change ((smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x).restrictScalars ℚ) (aeval_to_cyclotomic g M q) = _
  rw [aeval_to_cyclotomic, ← AlgHom.comp_apply, comp_aeval, aeval_to_complex]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x).commutes _
  | some a => exact eval_of_single_coefficient M a x

private theorem coefficient_extraction_with_index {g' M : ℕ} (j : Fin (g' + 1)) (q : mv_poly_option_type (g' + 1) M) (y : invertible_matrix_opens g') :
    (restrict_j_th_algebra_hom M j q).1 y = aeval_to_complex (fun a => if (a.1 j : ℕ) = 0 then
      y.1 none * theta_series_zero_linear_term M (matrix_from_extended_function y.1) (a.erase j) else 0) q := by
  change ((smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring y).restrictScalars ℚ) (restrict_j_th_algebra_hom M j q) = _
  rw [restrict_j_th_algebra_hom, ← AlgHom.comp_apply, comp_aeval, aeval_to_complex]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring y).commutes _
  | some a =>
    simp only [Option.elim_some]
    split_ifs
    · exact eval_of_single_coefficient M _ y
    · exact map_zero _

private theorem weighted_homogeneous_degree_bound_gaussian_theta_transformations {M d : ℕ} {q : mv_poly_option_type g M}
    (hq : q.IsWeightedHomogeneous (option_degree_one g M) d) : is_polynomial_of_degree d (aeval_to_cyclotomic g M q) :=
  ⟨fun τ => aeval_to_complex (theta_series_zero_linear_term M τ) q, fun x => by
    rw [eval2Hom_eq_eval2, weighted_homogeneous_scaling_gaussian_theta_transformations_4 hq]⟩

private theorem is_polynomial_of_degree.pow' {d : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) (n : ℕ) :
    is_polynomial_of_degree (n * d) (F ^ n) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => f τ ^ n, fun x => ?_⟩
  change smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (F ^ n) = _
  rw [map_pow]
  change F.1 x ^ n = _
  rw [hf, mul_pow, ← pow_mul, mul_comm d n]

private theorem evaluation_bounded_on_ball {M : ℕ} (q : mv_poly_option_type g M) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : derivation_rank_kernel_structure g M → ℂ, ‖v‖ ≤ R → ‖aeval_to_complex v q‖ ≤ B := by
  have hc : Continuous fun v : derivation_rank_kernel_structure g M → ℂ => aeval_to_complex v q := by
    have h : (fun v : derivation_rank_kernel_structure g M → ℂ => aeval_to_complex v q) =
        (fun w => eval w (map (algebraMap ℚ ℂ) q)) ∘ fun v o => Option.elim o (root_of_unity_exponential M) v := by
      funext v
      rw [Function.comp_apply, aeval_to_complex, aeval_def, eval₂_eq_eval_map]
    rw [h]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun o => ?_)
    cases o with
    | none => exact continuous_const
    | some a => exact continuous_apply a
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : derivation_rank_kernel_structure g M → ℂ) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun v ratio_le_sum_cross => (hB v (by simpa using ratio_le_sum_cross)).trans (le_max_left _ _)⟩

private theorem vanishing_implies_zero_gaussian_theta_transformations_3 {g' M : ℕ} {q : mv_poly_option_type (g' + 1) M} (s : permutation_power_pair_type (g' + 1) M)
    (j : Fin (g' + 1)) (hq : q.IsWeightedHomogeneous (option_degree_one (g' + 1) M) 0)
    (h : restrict_j_th_algebra_hom M j (permutation_power_endomorphism s q) = 0) : aeval_to_cyclotomic (g' + 1) M q = 0 := by
  have hconst : ∀ v, aeval_to_complex v q = aeval_to_complex (fun _ => 0) q := fun v => by
    have h0 := weighted_homogeneous_scaling_gaussian_theta_transformations_4 hq 0 v
    simp only [zero_mul, pow_zero, one_mul] at h0
    exact h0.symm
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g')
  have hy := congrArg (fun F : localized_ring_gaussian_theta_transformations g' => F.1 ⟨fun o => o.elim 0 t, ht⟩) h
  simp only [coefficient_extraction_with_index, transform_shift_formula] at hy
  rw [hconst] at hy
  refine Subtype.ext (funext fun x => ?_)
  rw [eval2Hom_eq_eval2, hconst]
  exact hy

private def monomial_from_injection {M : ℕ} (ℓ : ℕ)
    (i : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ} × derivation_rank_kernel_structure g M) :
    mv_poly_option_type g M :=
  (∏ t, X (some (i.1.1 t))) * X (some i.2) ^ ℓ

private theorem monomial_weighted_homogeneous_gaussian_theta_transformations {M : ℕ} (ℓ : ℕ)
    (i : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ} × derivation_rank_kernel_structure g M) :
    (monomial_from_injection ℓ i).IsWeightedHomogeneous (option_degree_one g M) (Fintype.card (derivation_rank_kernel_structure g 2) + ℓ) := by
  have h1 := IsWeightedHomogeneous.prod Finset.univ (fun t => (X (some (i.1.1 t)) : mv_poly_option_type g M))
    (fun _ => 1) fun t _ => isWeightedHomogeneous_X ℚ (option_degree_one g M) (some (i.1.1 t))
  have h2 := (isWeightedHomogeneous_X ℚ (option_degree_one g M) (some i.2)).pow ℓ
  simpa [monomial_from_injection, option_degree_one] using h1.mul h2

private theorem monomial_evaluation_formula_gaussian_theta_transformations {M : ℕ} (ℓ : ℕ)
    (i : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ} × derivation_rank_kernel_structure g M)
    (v : derivation_rank_kernel_structure g M → ℂ) :
    aeval_to_complex v (monomial_from_injection ℓ i) = (∏ t, v (i.1.1 t)) * v i.2 ^ ℓ := by
  simp [monomial_from_injection, aeval_to_complex, map_prod]

private theorem monomial_formula_gaussian_theta_transformations_2 {M : ℕ} (ℓ : ℕ)
    (i : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ} × derivation_rank_kernel_structure g M) :
    aeval_to_cyclotomic g M (monomial_from_injection ℓ i) = (product_over_parity_maps M i.1.1).1 * theta_series_with_characteristic M i.2 ^ ℓ := by
  rw [product_over_parity_maps, SubmonoidClass.coe_finsetProd]
  simp [monomial_from_injection, aeval_to_cyclotomic, map_prod]

private theorem product_evaluation_bound_gaussian_theta_transformations {M : ℕ} [DecidableEq (permutation_power_pair_type g M)] {c c' C₀ : ℝ}
    (r : permutation_power_pair_type g M → Fin g → mv_poly_option_type g M) (algebraic_element : permutation_power_pair_type g M → Fin g → ℝ)
    (B : permutation_power_pair_type g M → permutation_power_pair_type g M → Fin g → ℝ) (hB0 : ∀ s s' j, 0 ≤ B s s' j)
    (hCs : ∀ s j τ, positive_definite_imaginary_bound c τ →
      ‖aeval_to_complex (theta_series_zero_linear_term M τ) (permutation_power_endomorphism s (r s j))‖ ≤ algebraic_element s j * Real.exp (-c' * (τ j j).im / M ^ 2))
    (hB : ∀ s s' j (v : derivation_rank_kernel_structure g M → ℂ), ‖v‖ ≤ C₀ → ‖aeval_to_complex v (permutation_power_endomorphism s (r s' j))‖ ≤ B s s' j)
    (hC₀ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, positive_definite_imaginary_bound c τ → ‖theta_series_zero_linear_term M τ‖ ≤ C₀) (s : permutation_power_pair_type g M)
    {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : positive_definite_imaginary_bound c τ) :
    ‖aeval_to_complex (theta_series_zero_linear_term M τ) (permutation_power_endomorphism s (∏ s', ∏ j, r s' j))‖ ≤
      (∑ s, (∏ j, max (algebraic_element s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * trace_imaginary τ / M ^ 2) := by
  classical
  rw [map_prod, map_prod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  simp only [map_prod, norm_prod]
  have hE : 0 ≤ Real.exp (-c' * trace_imaginary τ / M ^ 2) := (Real.exp_pos _).le
  have hA : ∀ s, 0 ≤ (∏ j, max (algebraic_element s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j := fun s =>
    mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  have h1 : ∏ j, ‖aeval_to_complex (theta_series_zero_linear_term M τ) (permutation_power_endomorphism s (r s j))‖ ≤
      (∏ j, max (algebraic_element s j) 0) * Real.exp (-c' * trace_imaginary τ / M ^ 2) := by
    have exp_nilpotent_intertiner : Real.exp (-c' * trace_imaginary τ / M ^ 2) = ∏ j, Real.exp (-c' * (τ j j).im / M ^ 2) := by
      rw [← Real.exp_sum, trace_imaginary, Finset.mul_sum, Finset.sum_div]
    rw [exp_nilpotent_intertiner, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
      (hCs s j τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h2 : ∏ s' ∈ Finset.univ.erase s, ∏ j, ‖aeval_to_complex (theta_series_zero_linear_term M τ) (permutation_power_endomorphism s (r s' j))‖ ≤
      ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.prod_le_prod₀ (fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _) fun s' _ =>
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hB s s' j _ (hC₀ τ hτ)
  have h3 := Finset.single_le_sum (f := fun s => (∏ j, max (algebraic_element s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j)
    (fun s _ => hA s) (Finset.mem_univ s)
  calc _ ≤ ((∏ j, max (algebraic_element s j) 0) * Real.exp (-c' * trace_imaginary τ / M ^ 2)) *
        ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _) hE)
    _ = ((∏ j, max (algebraic_element s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * trace_imaginary τ / M ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hE

private theorem power_coefficient_bound_gaussian_theta_transformations {M : ℕ} [DecidablePred (parity_preserving_map (g := g) (M := M))]
    (hM : 0 < M) (h2 : 2 ∣ M) {c c' K C₁ A : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) (h_poly_coeff_nonneg : 0 ≤ A) (h_main_bound_3 : uniform_density_condition g M c)
    (ideal_restriction_norm_bound : ∀ τ, positive_definite_imaginary_bound c τ → ∀ s : derivation_rank_kernel_structure g M, ∃ a, same_parity_mod_two a s ∧
      C₁ * Real.exp (-K * trace_imaginary τ / M ^ 2) ≤ ‖theta_series_zero_linear_term M τ a‖)
    (half_r_s_eq : ∀ τ, positive_definite_imaginary_bound c τ → ∃ a : derivation_rank_kernel_structure g M, 1 / 2 ≤ ‖theta_series_zero_linear_term M τ a‖)
    {p : mv_poly_option_type g M} {D ℓ n₂ : ℕ} (hn₂ : Fintype.card (derivation_rank_kernel_structure g 2) = n₂)
    (hp : p.IsWeightedHomogeneous (option_degree_one g M) D)
    (h_vanishes_2 : ∀ s τ, positive_definite_imaginary_bound c τ →
      ‖aeval_to_complex (theta_series_zero_linear_term M τ) (permutation_power_endomorphism s p)‖ ≤ A * Real.exp (-c' * trace_imaginary τ / M ^ 2))
    (orthogonality_condition : (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c') (x : invertible_matrix_opens g) :
    ‖(aeval_to_cyclotomic g M p ^ (n₂ + ℓ)).1 x‖ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D *
      ‖fun i : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ} × derivation_rank_kernel_structure g M =>
        (aeval_to_cyclotomic g M (monomial_from_injection ℓ i)).1 x‖ ^ D := by
  have bounded_integral_power_and_root := primitive_root_8M2 hM
  have z_sub_x_ne_zero : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have root_of_unity_norm_2 : ‖root_of_unity_exponential M‖ = 1 := bounded_integral_power_and_root.norm'_eq_one z_sub_x_ne_zero
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨Γ, hΓ⟩ := h_main_bound_3 (matrix_from_extended_function x.1) x.2
  set τ := matrix_from_extended_function x.1 with tau_def_proof
  set τ' := Γ.act τ with hτ'
  set h_lifted_char_poly := Γ.factor τ with h_factor_def
  set κ := x.1 none with hκ
  let perm_pair_2 : permutation_power_pair_type g M :=
    (Γ.perm, fun a => ⟨Γ.exponent a % (8 * M ^ 2), Nat.mod_lt _ (Nat.pos_of_ne_zero z_sub_x_ne_zero)⟩)
  have hθ : theta_series_zero_linear_term M τ =
      fun a => h_lifted_char_poly * (root_of_unity_exponential M ^ (perm_pair_2.2 a : ℕ) * theta_series_zero_linear_term M τ' (perm_pair_2.1 a)) := by
    funext a
    rw [Γ.gaussian_sum_scaling τ x.2 a]
    have house_pow_le_pow_house : root_of_unity_exponential M ^ Γ.exponent a = root_of_unity_exponential M ^ (Γ.exponent a % (8 * M ^ 2)) := by
      conv_lhs => rw [← Nat.div_add_mod (Γ.exponent a) (8 * M ^ 2), pow_add, pow_mul, bounded_integral_power_and_root.pow_eq_one,
        one_pow, one_mul]
    show _ = h_lifted_char_poly * (root_of_unity_exponential M ^ (Γ.exponent a % (8 * M ^ 2)) * theta_series_zero_linear_term M τ' (Γ.perm a))
    rw [house_pow_le_pow_house]
    ring
  have hnorm : ∀ a, ‖theta_series_zero_linear_term M τ a‖ = ‖h_lifted_char_poly‖ * ‖theta_series_zero_linear_term M τ' (Γ.perm a)‖ := by
    intro a
    simp only [hθ, norm_mul, norm_pow, root_of_unity_norm_2, one_pow, one_mul]
    rfl
  set V := aeval_to_complex (theta_series_zero_linear_term M τ') (permutation_power_endomorphism perm_pair_2 p) with h_eval_3
  have hPx : (aeval_to_cyclotomic g M p).1 x = κ ^ D * (h_lifted_char_poly ^ D * V) := by
    rw [eval2Hom_eq_eval2, ← tau_def_proof, ← hκ, weighted_homogeneous_scaling_gaussian_theta_transformations_4 hp, hθ, weighted_homogeneous_scaling_gaussian_theta_transformations_4 hp, h_eval_3,
      transform_shift_formula]
  have cyclotomic_eval_pow : (aeval_to_cyclotomic g M p ^ (n₂ + ℓ)).1 x = (aeval_to_cyclotomic g M p).1 x ^ (n₂ + ℓ) :=
    map_pow (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x) _ _
  have hV : ‖V‖ ≤ A * Real.exp (-c' * trace_imaginary τ' / M ^ 2) := h_vanishes_2 perm_pair_2 τ' hΓ
  let lift : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M := fun t =>
    (fun j => ⟨t.1 j, by have := (t.1 j).isLt; omega⟩, fun j => ⟨t.2 j, by have := (t.2 j).isLt; omega⟩)
  choose σ' h_sigma_bound_3 h_norm_bound_7 using fun t => ideal_restriction_norm_bound τ' hΓ (lift t)
  have h_parity_map : parity_preserving_map σ' := fun t j =>
    ⟨(h_sigma_bound_3 t j).1.trans (Nat.mod_eq_of_lt (t.1 j).isLt), (h_sigma_bound_3 t j).2.trans (Nat.mod_eq_of_lt (t.2 j).isLt)⟩
  obtain ⟨e, he⟩ := Γ.perm_parity_equivalence h2
  let σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M := fun t => Γ.perm.symm (σ' (e.symm t))
  have hσ : parity_preserving_map σ := by
    rw [he σ]
    convert h_parity_map using 1
    funext t
    simp [σ]
  obtain ⟨a₀, ha₀⟩ := half_r_s_eq τ' hΓ
  let i₀ : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ} × derivation_rank_kernel_structure g M :=
    (⟨σ, hσ⟩, Γ.perm.symm a₀)
  have h_nonzero_9 : ‖(aeval_to_cyclotomic g M (monomial_from_injection ℓ i₀)).1 x‖ =
      (‖κ‖ * ‖h_lifted_char_poly‖) ^ (n₂ + ℓ) * ((∏ t, ‖theta_series_zero_linear_term M τ' (σ' t)‖) * ‖theta_series_zero_linear_term M τ' a₀‖ ^ ℓ) := by
    rw [eval2Hom_eq_eval2, ← tau_def_proof, ← hκ, weighted_homogeneous_scaling_gaussian_theta_transformations_4 (monomial_weighted_homogeneous_gaussian_theta_transformations ℓ i₀),
      monomial_evaluation_formula_gaussian_theta_transformations]
    simp only [norm_mul, norm_pow, norm_prod, hnorm, i₀, σ, Equiv.apply_symm_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hn₂]
    rw [Equiv.prod_comp e.symm (fun t => ‖theta_series_zero_linear_term M τ' (σ' t)‖), pow_add]
    ring
  have H_product_rule : (C₁ * Real.exp (-K * trace_imaginary τ' / M ^ 2)) ^ n₂ ≤ ∏ t, ‖theta_series_zero_linear_term M τ' (σ' t)‖ := by
    calc (C₁ * Real.exp (-K * trace_imaginary τ' / M ^ 2)) ^ n₂
        = ∏ _t : derivation_rank_kernel_structure g 2, C₁ * Real.exp (-K * trace_imaginary τ' / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, hn₂]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC₁.le (Real.exp_pos _).le) fun t _ => h_norm_bound_7 t
  have hT : 0 ≤ trace_imaginary τ' := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
  have exp_nilpotent_intertiner : Real.exp (-c' * trace_imaginary τ' / M ^ 2) ^ (n₂ + ℓ) ≤ Real.exp (-K * trace_imaginary τ' / M ^ 2) ^ (n₂ * D) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hu : 0 ≤ trace_imaginary τ' / M ^ 2 := div_nonneg hT (pow_nonneg (Nat.cast_nonneg _) _)
    have e1 : ((n₂ + ℓ : ℕ) : ℝ) * (-c' * trace_imaginary τ' / M ^ 2) =
        -(((n₂ + ℓ : ℕ) : ℝ) * c') * (trace_imaginary τ' / M ^ 2) := by ring
    have e2 : ((n₂ * D : ℕ) : ℝ) * (-K * trace_imaginary τ' / M ^ 2) = -(D * n₂ * K) * (trace_imaginary τ' / M ^ 2) := by
      push_cast
      ring
    rw [e1, e2]
    have h := mul_le_mul_of_nonneg_right orthogonality_condition hu
    linarith
  have hy : 0 ≤ ‖κ‖ * ‖h_lifted_char_poly‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h_pow_nonneg_6 : (0 : ℝ) ≤ (1 / 2) ^ ℓ := pow_nonneg (by norm_num) _
  have h_last_component_16 : (‖κ‖ * ‖h_lifted_char_poly‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * trace_imaginary τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) ≤
      ‖(aeval_to_cyclotomic g M (monomial_from_injection ℓ i₀)).1 x‖ := by
    rw [h_nonzero_9]
    exact mul_le_mul_of_nonneg_left (mul_le_mul H_product_rule (pow_le_pow_left₀ (by norm_num) ha₀ ℓ)
      h_pow_nonneg_6 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg hy _)
  have hC : 0 ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D :=
    div_nonneg (pow_nonneg h_poly_coeff_nonneg _) (pow_nonneg (mul_nonneg (pow_nonneg hC₁.le _) h_pow_nonneg_6) _)
  have nonneg_product_8 : 0 ≤ (‖κ‖ * ‖h_lifted_char_poly‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * trace_imaginary τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) :=
    mul_nonneg (pow_nonneg hy _) (mul_nonneg (pow_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) _) h_pow_nonneg_6)
  calc ‖(aeval_to_cyclotomic g M p ^ (n₂ + ℓ)).1 x‖ = ((‖κ‖ * ‖h_lifted_char_poly‖) ^ D * ‖V‖) ^ (n₂ + ℓ) := by
        rw [cyclotomic_eval_pow, hPx, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_pow]
    _ ≤ ((‖κ‖ * ‖h_lifted_char_poly‖) ^ D * (A * Real.exp (-c' * trace_imaginary τ' / M ^ 2))) ^ (n₂ + ℓ) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hy D) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hV (pow_nonneg hy D)) _
    _ = (‖κ‖ * ‖h_lifted_char_poly‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-c' * trace_imaginary τ' / M ^ 2) ^ (n₂ + ℓ) := by
        ring
    _ ≤ (‖κ‖ * ‖h_lifted_char_poly‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-K * trace_imaginary τ' / M ^ 2) ^ (n₂ * D) :=
        mul_le_mul_of_nonneg_left exp_nilpotent_intertiner (mul_nonneg (pow_nonneg hy _) (pow_nonneg h_poly_coeff_nonneg _))
    _ = A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ((‖κ‖ * ‖h_lifted_char_poly‖) ^ (n₂ + ℓ) *
          ((C₁ * Real.exp (-K * trace_imaginary τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ)) ^ D := by
        field_simp
        ring
    _ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ‖(aeval_to_cyclotomic g M (monomial_from_injection ℓ i₀)).1 x‖ ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg_product_8 h_last_component_16 D) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm (fun i : {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M // parity_preserving_map σ} ×
          derivation_rank_kernel_structure g M => (aeval_to_cyclotomic g M (monomial_from_injection ℓ i)).1 x) i₀) D) hC

private theorem integral_dependence_via_homogeneous {R ι : Type*} [CommRing R] [Algebra ℚ R] (I : Ideal R) (F : ι → R)
    (hF : ∀ i, F i ∈ I) {P : R} {m T : ℕ} (hT : 0 < T) (Q : ℕ → MvPolynomial ι ℚ)
    (hQ : ∀ j, (Q j).IsHomogeneous (j * T))
    (heq : P ^ m + ∑ j ∈ Finset.range m, aeval F (Q (m - j)) * P ^ j = 0) : P ^ m ∈ I := by
  have weighted_sum_def : ∀ n, 0 < n → aeval F (Q n) ∈ I := fun n hn => by
    have hmem : Q n ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial ι ℚ)) := by
      rw [mem_ideal_span_X_image]
      intro mm hmm
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      have h0 : mm = 0 := Finsupp.ext fun i => kernel_nonzero i (Set.mem_univ i)
      have h1 := hQ n (mem_support_iff.mp hmm)
      rw [h0, map_zero] at h1
      exact Nat.mul_ne_zero hn.ne' hT.ne' h1.symm
    have h := Ideal.mem_map_of_mem (aeval F) hmem
    rw [Ideal.map_span, Set.image_image, Set.image_univ] at h
    refine Ideal.span_le.2 ?_ (by simpa only [aeval_X] using h)
    rintro _ ⟨i, rfl⟩
    exact hF i
  rw [eq_neg_of_add_eq_zero_left heq]
  exact I.neg_mem (I.sum_mem fun j hj => I.mul_mem_right _ (weighted_sum_def _ (by simp at hj; omega)))

theorem product_in_radical_of_span {g' M : ℕ} {c : ℝ} (hg : 1 ≤ g')
    (hL : good_pair_condition_gaussian_theta_transformations_3 (g' + 1) c M) (hF : ∀ g'' ≤ g' + 1, all_properties_at_M g'' M) :
    ∀ r : permutation_power_pair_type (g' + 1) M → Fin (g' + 1) → mv_poly_option_type (g' + 1) M,
      (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (option_degree_one (g' + 1) M) d) →
      (∀ s j, restrict_j_th_algebra_hom M j (permutation_power_endomorphism s (r s j)) = 0) →
      (⟨aeval_to_cyclotomic (g' + 1) M (∏ s, ∏ j, r s j), weighted_homogeneous_in_submodule M _⟩ : generated_subalgebra_closure (g' + 1) M) ∈
        (Ideal.span (Set.range fun σ : {σ : derivation_rank_kernel_structure (g' + 1) 2 → derivation_rank_kernel_structure (g' + 1) M //
          parity_preserving_map σ} => product_over_parity_maps M σ.1)).radical := by
  classical
  have hc := hL.good_pair_c_positive
  have hM := hL.to_nat_primrec
  have h4 := hL.four_divides_M
  have hA := hL.prop_gives_prop_M
  obtain ⟨-, -, -, hBI, -⟩ := hF (g' + 1) le_rfl
  obtain ⟨c', hc', h_j_bound_4⟩ := exponential_decay_of_twisted_evaluation g' hc
  obtain ⟨K, hK, h_vanishing_graded⟩ := theta_series_even_lower_bound (g' + 1) hc
  obtain ⟨C₀, hC₀⟩ := uniform_boundedness_of_discrete_sum (g' + 1) hc
  intro r hhom total_coeff_degree
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have z_sub_x_ne_zero : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  obtain ⟨C₁, hC₁, ideal_restriction_norm_bound⟩ := h_vanishing_graded M hM hL.prop_gives_prop_half_M h2
  have half_r_s_eq := existence_large_norm_under_condition (Nat.le_of_dvd hM h2) hA
  choose d hd using hhom
  have hp : (∏ s, ∏ j, r s j).IsWeightedHomogeneous (option_degree_one (g' + 1) M) (∑ s, ∑ j, d s j) :=
    IsWeightedHomogeneous.prod _ _ _ fun s _ => IsWeightedHomogeneous.prod _ _ _ fun j _ => hd s j
  set Pm : generated_subalgebra_closure (g' + 1) M := ⟨aeval_to_cyclotomic (g' + 1) M (∏ s, ∏ j, r s j), weighted_homogeneous_in_submodule M _⟩
    with p_eq_maximal_ideal
  rcases Nat.eq_zero_or_pos (∑ s, ∑ j, d s j) with hD0 | discriminant_pos
  ·
    obtain ⟨s₀⟩ : Nonempty (permutation_power_pair_type (g' + 1) M) := ⟨(1, fun _ => ⟨0, Nat.pos_of_ne_zero z_sub_x_ne_zero⟩)⟩
    have moller_character_formula : d s₀ 0 = 0 :=
      Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 hD0) s₀ (Finset.mem_univ _)) 0 (Finset.mem_univ _)
    have hr0 := hd s₀ 0
    rw [moller_character_formula] at hr0
    have h0 : aeval_to_cyclotomic (g' + 1) M (r s₀ 0) = 0 := vanishing_implies_zero_gaussian_theta_transformations_3 s₀ 0 hr0 (total_coeff_degree s₀ 0)
    have hP0 : Pm = 0 := by
      refine Subtype.ext ?_
      show aeval_to_cyclotomic (g' + 1) M (∏ s, ∏ j, r s j) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) h0
    rw [hP0]
    exact Ideal.zero_mem _
  generalize hD : ∑ s, ∑ j, d s j = D at hp discriminant_pos
  generalize hn₂ : Fintype.card (derivation_rank_kernel_structure (g' + 1) 2) = n₂
  have h_n2_pos : 0 < n₂ := hn₂ ▸ Fintype.card_pos
  choose algebraic_element hCs using fun (s : permutation_power_pair_type (g' + 1) M) (j : Fin (g' + 1)) =>
    h_j_bound_4 M hM j _ (d s j) (shift_preserves_weighted_homogeneity s (hd s j)) (total_coeff_degree s j)
  choose B hB0 hB using fun (s s' : permutation_power_pair_type (g' + 1) M) (j : Fin (g' + 1)) =>
    evaluation_bounded_on_ball (permutation_power_endomorphism s (r s' j)) C₀
  have h_poly_coeff_nonneg : 0 ≤ ∑ s, (∏ j, max (algebraic_element s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c' := by
    refine ⟨⌈(D : ℝ) * n₂ * K / c'⌉₊, ?_⟩
    have h := Nat.le_ceil ((D : ℝ) * n₂ * K / c')
    rw [div_le_iff₀ hc'] at h
    have : (0 : ℝ) ≤ n₂ * c' := mul_nonneg (Nat.cast_nonneg _) hc'.le
    push_cast
    nlinarith
  have hbound := power_coefficient_bound_gaussian_theta_transformations hM h2 hc hC₁ h_poly_coeff_nonneg (hL.good_pair_subproperty le_rfl) ideal_restriction_norm_bound half_r_s_eq hn₂ hp
    (fun s τ hτ => product_evaluation_bound_gaussian_theta_transformations r algebraic_element B hB0 hCs hB (hC₀ M) s hτ) hℓ
  have group_convolution_form : ∀ i : {σ : derivation_rank_kernel_structure (g' + 1) 2 → derivation_rank_kernel_structure (g' + 1) M // parity_preserving_map σ} ×
      derivation_rank_kernel_structure (g' + 1) M, is_polynomial_of_degree (n₂ + ℓ) (aeval_to_cyclotomic (g' + 1) M (monomial_from_injection ℓ i)) := by
    intro i
    rw [← hn₂]
    exact weighted_homogeneous_degree_bound_gaussian_theta_transformations (monomial_weighted_homogeneous_gaussian_theta_transformations ℓ i)
  obtain ⟨m, Q, hQ, heq⟩ := hBI _ (n₂ + ℓ) D (fun i => aeval_to_cyclotomic (g' + 1) M (monomial_from_injection ℓ i))
    (aeval_to_cyclotomic (g' + 1) M (∏ s, ∏ j, r s j) ^ (n₂ + ℓ)) (fun i => ⟨weighted_homogeneous_in_submodule M _, group_convolution_form i⟩)
    (by omega) (pow_mem (weighted_homogeneous_in_submodule M _) _) ((weighted_homogeneous_degree_bound_gaussian_theta_transformations hp).pow' _)
    ⟨_, hbound⟩
  let F' : {σ : derivation_rank_kernel_structure (g' + 1) 2 → derivation_rank_kernel_structure (g' + 1) M // parity_preserving_map σ} ×
      derivation_rank_kernel_structure (g' + 1) M → generated_subalgebra_closure (g' + 1) M :=
    fun i => ⟨aeval_to_cyclotomic (g' + 1) M (monomial_from_injection ℓ i), weighted_homogeneous_in_submodule M _⟩
  have hF' : ∀ i, F' i = product_over_parity_maps M i.1.1 *
      ⟨theta_series_with_characteristic M i.2, eisenstein_series_in_lattice M i.2⟩ ^ ℓ := fun i =>
    Subtype.ext (by push_cast; exact monomial_formula_gaussian_theta_transformations_2 ℓ i)
  have hcoe : ∀ q : MvPolynomial ({σ : derivation_rank_kernel_structure (g' + 1) 2 → derivation_rank_kernel_structure (g' + 1) M //
      parity_preserving_map σ} × derivation_rank_kernel_structure (g' + 1) M) ℚ,
      ((aeval F' q : generated_subalgebra_closure (g' + 1) M) : localized_ring_gaussian_theta_transformations (g' + 1)) =
        aeval (fun i => aeval_to_cyclotomic (g' + 1) M (monomial_from_injection ℓ i)) q := fun q => by
    change (generated_subalgebra_closure (g' + 1) M).val (aeval F' q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have heq' : (Pm ^ (n₂ + ℓ)) ^ m + ∑ j ∈ Finset.range m, aeval F' (Q (m - j)) * (Pm ^ (n₂ + ℓ)) ^ j = 0 := by
    apply Subtype.val_injective
    push_cast [hcoe]
    exact heq
  refine ⟨(n₂ + ℓ) * m, ?_⟩
  rw [pow_mul]
  refine integral_dependence_via_homogeneous _ F' (fun i => ?_) discriminant_pos Q hQ heq'
  rw [hF' i]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.1, rfl⟩)

theorem product_in_radical_for_large_M (hr : global_uniform_bound_gaussian_theta_transformations) (hf : all_properties_hold_eventually) (g' : ℕ) (hg : 1 ≤ g') :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
      ∀ r : permutation_power_pair_type (g' + 1) M → Fin (g' + 1) → mv_poly_option_type (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (option_degree_one (g' + 1) M) d) →
        (∀ s j, restrict_j_th_algebra_hom M j (permutation_power_endomorphism s (r s j)) = 0) →
        (⟨aeval_to_cyclotomic (g' + 1) M (∏ s, ∏ j, r s j), weighted_homogeneous_in_submodule M _⟩ : generated_subalgebra_closure (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : derivation_rank_kernel_structure (g' + 1) 2 → derivation_rank_kernel_structure (g' + 1) M //
            parity_preserving_map σ} => product_over_parity_maps M σ.1)).radical := by
  classical
  obtain ⟨c, M₀, hL⟩ := prop_holds_for_divisible_M hr (g' + 1)
  choose Mf hMf using hf
  refine ⟨M₀ + ∑ i ∈ Finset.range (g' + 2), Mf i, fun M hM h_continuous_bound h4 => ?_⟩
  refine product_in_radical_of_span hg (hL M (by omega) hM h4) fun g'' h_in_radical => ?_
  have h := Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega : g'' < g' + 2))
  exact hMf g'' M hM (by omega) h4

end bounded_height_framework_2.gaussian_theta_transformations
