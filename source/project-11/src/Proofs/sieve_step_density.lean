import Proofs.density_approximation
import Proofs.density_approximation_sieve
import Proofs.distance_approximation_monotone
import Proofs.perturbation_isometry_bounds
import Proofs.lattice_approximation_closure
import Proofs.lift_construction_approximation
import Proofs.submodule_vanishing_filter

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.density_approximation_sieve

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space multivariate_polynomial_homogeneous.lattice_approximation

def sieve_step_property : Prop :=
  ∀ {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : translation_data_structure Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ}
        (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.finite_step_range_condition y → divisibility_pair S Z a y e p m →
    interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.s_bound ∧
        2 * H < S.s_bound → F.valid_params_structure s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := top_val n S.κ (fun j => a (α, j)) - top_val n S.κ (fun j => a (γ, j)) + S.expr_d_parameterized_by_k_and_s k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.height_bound_expression_translation_point_helpers S / S.η + 2 * (k + 1) * T
    divisibility_pair S (linear_combination_update_multivariate_polynomial_homogeneous Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.extract_z_component s) (δ / k + √(2 * μ /
        k))
        (p - π') m' ∧
      ∀ m'', siegel_lemma_approximation_property S Z (p - π') m'' → m' + m'' < S.prime_count_in_range.card →
        k * sqrt_bilinear_difference_lattice_approximation S a 0 ^ 2 - μ - δ * sqrt_bilinear_difference_lattice_approximation S a 0 ≤ norm_from_origin (F.extract_z_component s).shift_by_neg_mean * sqrt_bilinear_difference_lattice_approximation S a 0 ∧
            norm_from_origin (F.extract_z_component s).shift_by_neg_mean ≤ k * sqrt_bilinear_difference_lattice_approximation S a 0 + δ

private theorem witt_vector_unit_criterion (P : Nat.Primes) (n : ℕ) {b : ℤ}
    (h : ¬ ((P : ℕ) : ℤ) ∣ b) : IsUnit (b : ZMod ((P : ℕ) ^ n)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp P.2).coprime_iff_not_dvd.2 h).pow_left

private theorem sieve_distance_bound_density_approximation_sieve {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
    (F : translation_data_structure Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) {P : Nat.Primes} (hP : P ∈ S.prime_count_in_range) (hn : 0 < n) (hαγ : α ≠ γ)
    (hk : 0 < k) (two_pow_k_bound : 2 * k + 8 ≤ S.s_bound)
    (hint : interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)))
    (poly_approx_dist_bound : ∀ (g : exists_renaming_subgroup) E, approximation_by_modular_encoding ((P : ℕ) ^ n) (apply_function_to_family g Z) E p →
      dist (A.res_functorial_map P (g • y)) (S.construct_jacket_instance P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective fun v => (N v : ZMod P))
    (h_main_bound_2 : dist (A.res_functorial_map P (F.extract_z_component s)) (mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P
      (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P)) (fun v => A.res_functorial_map P (F.construct_matrix_family_sieve_approximation_bounds_2.z v))
        (embed_zmod_to_algebraic_closure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : approximation_by_modular_encoding ((P : ℕ) ^ n) Z E (p - π')) :
    let true_side_finset := Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := norm_from_origin (S.construct_jacket_instance P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := top_val n S.κ (fun j => a (α, j)) - top_val n S.κ (fun j => a (γ, j)) +
      S.expr_d_parameterized_by_k_and_s k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ inner_product_form (A.res_functorial_map P (F.extract_z_component s)) (S.construct_jacket_instance P true_side_finset a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.res_functorial_map P (F.extract_z_component s)) (S.construct_jacket_instance P true_side_finset a) ≤ δ / k + √(2 * μ / k) ∧
      norm_from_origin (A.res_functorial_map P (F.extract_z_component s)) ≤ k * r + δ := by
  refine main_approximation_theorem_density_approximation_sieve (P : ℕ) (A.res P) n (S.construct_jacket_instance P) S.κ S.κ₁ S.lam α γ a k _ e _ E N s.1 s.2
    _ _ (S.minkowski_axiom P hP) (S.root_height_bound_exists_root_height_bound_homogenization_3 P hP α γ a k hαγ hint two_pow_k_bound) hn hαγ hk hE.1 hinj hnd
    (fun v => ?_) h_main_bound_2
  have h_cone_extension := proof_row_operation_forward _ Z E (p - π') α γ 1 (N v) hE hαγ
      (by rw [Int.cast_one]; exact isUnit_one)
  have alg_hom_result := height_shift_under_equivalence_holds _ _ _ _ _ π' h_cone_extension (approx_congruence_symmetric_main _ _ _ (F.cur_D_applied_to_toF v))
  rw [sub_add_cancel] at alg_hom_result
  simpa only [Int.cast_one, one_mul, F.translation_eq] using poly_approx_dist_bound (F.translation v) _ alg_hom_result

theorem sieve_step_proved : sieve_step_property := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ h_local_analytic_frac _ hrep hint hk pm_intertwining hadm hT
    δ μ m'
  obtain ⟨two_pow_k_bound, h_intertwining⟩ := pm_intertwining
  obtain ⟨B, hB, cone_satisfaction⟩ := approx_additive_proof S _ _ _ _
    (group_action_preserves_approximation_proof S Z _ y e p m hrep (pairwise_weighted_sum_property_proof S a).1 h_local_analytic_frac)
    (main_hypothesis_holds_density_approximation_sieve F S s T hadm h_intertwining hT)
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP theta_in_nonunits E' h_k_exists => ?_⟩, fun m'' weighted_monomial_function hcard => ?_⟩
  · obtain ⟨poly_approx_dist_bound, hnd, hinj, -, h_main_bound_2⟩ := cone_satisfaction P hP theta_in_nonunits
    obtain ⟨E, hE, rfl⟩ :=
      proof_row_operation_inverse _ Z E' (p - π') α γ s.2 s.1 hαγ (witt_vector_unit_criterion P n
          hnd) h_k_exists
    rw [adelic_structure.proj_smul_x]
    exact (sieve_distance_bound_density_approximation_sieve F S s a e p hP hn hαγ hk two_pow_k_bound hint poly_approx_dist_bound hnd hinj h_main_bound_2 E hE).2.1
  · obtain ⟨P, hP, ⟨poly_approx_dist_bound, hnd, hinj, -, h_main_bound_2⟩, E, hE⟩ :=
      approx_nonempty_below_card_multivariate_polynomial_homogeneous_3 S _ _ (approx_additive_proof S _ _ _ _ ⟨B, hB', cone_satisfaction⟩ weighted_monomial_function) hcard
    obtain ⟨ideal_restriction_norm_bound, -, bound_monotone_exponent⟩ :=
      sieve_distance_bound_density_approximation_sieve F S s a e p hP hn hαγ hk two_pow_k_bound hint poly_approx_dist_bound hnd hinj h_main_bound_2 E hE
    have h_trans := (proof_row_operation_forward _ Z E (p - π') α γ s.2 s.1 hE hαγ
      (witt_vector_unit_criterion P n hnd)).1
    generalize Function.update E α (fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω +
      (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω) = true_side_finset at ideal_restriction_norm_bound h_trans
    rw [(isometry_property_proved S P E a a hP hE.1).2.1] at ideal_restriction_norm_bound bound_monotone_exponent
    refine ⟨ideal_restriction_norm_bound.trans ?_, (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (L := A.M.Sub Unit) A.mass _).trans
      ((adelic_structure.map_preserves_lattice_configuration_box_element_4 P _).symm.trans_le bound_monotone_exponent)⟩
    rw [← (isometry_property_proved S P true_side_finset a a hP h_trans).2.1, ← adelic_structure.map_preserves_lattice_configuration_box_element_4 P, probabilistic_independence_bounds.Lift.commutes_with_map_lift_construction_approximation_2]
    have hip := step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction (L := (A.res P).M.Sub Unit) (A.res P).mass
      (A.res_functorial_map P (F.extract_z_component s)) (S.construct_jacket_instance P true_side_finset a)
    rw [(S.minkowski_axiom P hP).mean _ a h_trans, mul_zero, sub_zero] at hip
    rw [← hip]
    exact (le_abs_self _).trans ((inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans
      (mul_le_mul_of_nonneg_left
        (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (L := (A.res P).M.Sub Unit) (A.res P).mass _) (norm_nonneg_normed_cone_structure_2 _)))

end multivariate_polynomial_homogeneous.density_approximation_sieve
