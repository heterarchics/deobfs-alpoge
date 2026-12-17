import Proofs.harmonic_transfer_structure
import Proofs.elim_form_degree_bounds
import Proofs.uniform_height_bound_3
import Proofs.iterated_bound_shifts
import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open multivariable_power_series_bounds Height Module NumberField bounded_height_framework_2.V.primcodable_structure matrix_quadratic_forms_2 ring_automorphism_lifting.K
open scoped Nat

namespace lift_preserves_two_properties

theorem base_fibre_nonzero {g M : ℕ} (hM : M ≠ 0) (h₄ : 4 ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) :
    ∃ χ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, covering_condition_matrix_quadratic_forms_2 χ ∧ ∀ c, theta_series_zero_linear_term M Ω (χ c) ≠ 0 := by
  obtain ⟨χ, a, b⟩ := exists_character_nonvanishing_mod_M theta_quasi_periodicity_holds theta_nonvanishing_holds hM h₄ h
  exact ⟨χ, a, fun c => by
    rw [twisted_eval_symmetric_case h.1]
    exact mul_ne_zero (Complex.exp_ne_zero _) (b c)⟩

theorem growth_bound_iterated {G : ℕ → ℕ} (hG : good_basis_data G) {g M k A N : ℕ} (hM : 0 < M) (hk : 0 < k)
    (hN : 4 ^ g * (4 * k + 1) = N + 1) :
    auxiliary_height_coefficient (degree_bound_A_N (G (g + M + A)) N) ≤ G^[99] (g + M + k + A) := by
  have h4 : k + 1 ≤ 4 ^ k := Nat.lt_pow_self (by norm_num)
  have hD : 2 * (4 ^ g * (4 * k + 1)) ≤ G (g + M + k + A) :=
    calc 2 * (4 ^ g * (4 * k + 1)) ≤ 2 * (4 ^ g * (8 * 4 ^ k)) := by gcongr; omega
      _ = 4 ^ (g + k + 2) := by ring
      _ ≤ (g + M + k + A + 2) ^ (g + k + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + M + k + A + 2) ^ (g + M + k + A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := hG.2 _
  rw [hN] at hD
  have hA : G (g + M + A) ≤ G (g + M + k + A) := hG.1 (by omega)
  have hB : degree_bound_A_N (G (g + M + A)) N ≤ G^[1 + 1] (g + M + k + A) :=
    hG.iterate_grow_power_bound (by rw [Function.iterate_one]; omega) (by rw [Function.iterate_one]; omega)
  exact bounded_height_framework_2.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterated_bound_plus_97 hG hB

end lift_preserves_two_properties

open lift_preserves_two_properties in
theorem lift_preserves_fiber_bundle_height_bound : lift_preserves_two_properties := by
  intro G G' hG hF g M k n A δ _ Φ hM h4 hk hcov log_height_upper_bound_height_bounds_and_monotonicity τ hτ L _ _ i y ⟨ρ, hy⟩
  obtain ⟨S, _, X, sized, decay, -, fib, -, s, hX⟩ := hF g M k n A δ Φ hM h4 hk hcov log_height_upper_bound_height_bounds_and_monotonicity
  have M0 : 0 < M := lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hM
  obtain ⟨χ, hχ, ne⟩ := base_fibre_nonzero M0.ne' h4 hτ
  obtain ⟨ξ, hξ, h₀, h₁⟩ := hX τ hτ
  have hρ : ρ ≠ 0 := fun o => ne (0, 0) (by simp [hy, o])
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 log_height_upper_bound_height_bounds_and_monotonicity.pos.ne'
  let _ := i.toAlgebra
  have alg (j : δ) : IsIntegral L (Φ τ j / ρ ^ k) := by
    have h := (computable_pair_computable_function_closure_5_2 X fib).extension_is_algebraic (decay χ hχ) (by positivity) (by omega) s hξ hρ
      (fun a => by
        change IsAlgebraic ℚ (X.base s ξ a / ρ)
        rw [h₀, hy, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hρ]
        exact (Algebra.IsAlgebraic.isAlgebraic (y a)).algHom i.toRatAlgHom)
      (fun c => by change X.base s ξ (χ c) ≠ 0; rw [h₀]; exact ne c) j
    change IsAlgebraic ℚ (X.form s ξ j / ρ ^ (4 * k)) at h
    simp only [h₁] at h
    rw [mul_comm 4 k, pow_mul, ← div_pow] at h
    have := (isAlgebraic_natCast (R := ℚ) n).inv.mul (h.of_pow four_pos)
    rw [mul_div_assoc, inv_mul_cancel_left₀ n0] at this
    exact (this.tower_top L).isIntegral
  let E := IntermediateField.adjoin L (Set.range fun j => Φ τ j / ρ ^ k)
  haveI : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin fun _ ⟨j, e⟩ => e ▸ alg j
  haveI : NumberField E := .of_module_finite L E
  let w : δ → E := fun j => ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hw : Φ τ = ρ ^ k • (algebraMap E ℂ ∘ w) :=
    funext fun j => (mul_div_cancel₀ _ (pow_ne_zero _ hρ)).symm
  refine ⟨E, inferInstance, inferInstance, inferInstance, algebraMap E ℂ, w, rfl, ⟨ρ ^ k, hw⟩, ?_⟩
  have card : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) = 4 ^ g := by simp [← mul_pow]
  obtain ⟨N, hN1⟩ : ∃ N, 4 ^ g * (4 * k + 1) = N + 1 := ⟨_, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))).symm⟩
  have hN : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) + 4 * k * 4 ^ g = N + 1 := by rw [card, ← hN1]; ring
  obtain ⟨Y, hd, hr, ratio_le_sum_cross⟩ := exists_system_extension_with_value X sized (by omega) χ hN
  obtain ⟨-, cα, -, h_card_bound_26, -⟩ := sized.card
  obtain ⟨b₁, b₂, -⟩ := degree_bound_dominates (G (g + M + A)) N
  have hi : ∀ z, algebraMap E ℂ (algebraMap L E z) = i z := fun _ => rfl
  have scalar_factor_nonzero : ∀ c, y (χ c) ≠ 0 := fun c o => ne c (by simp [hy, o])
  let y' : derivation_rank_kernel_structure g M → E := algebraMap L E ∘ y
  have H_product_rule : ∏ c, y' (χ c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => (map_ne_zero (algebraMap L E)).2 (scalar_factor_nonzero c)
  have key := height_inequality_bound_multivariable_power_series_bounds_3 _ _ _ _ _ _ Y Sum.inr Sum.inl
    ((Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul cα cα).trans b₁)) (h_card_bound_26.trans (le_trans (by nlinarith) b₂))
    (fiber_one_implies_right_component X fib hr ratio_le_sum_cross) (fun j => fiber_one_implies_left_component_bound X fib (decay χ hχ) (by positivity) hd hr ratio_le_sum_cross j)
    E (algebraMap E ℂ) ((∏ c, y' (χ c)) • w ^ (4 * 4 ^ g)) (fun q => (y' ^ N) q.1 * y' q.2)
    (Y.value s ξ) ⟨s, ξ, hd ▸ hξ, 1, one_ne_zero, (one_smul _ _).symm⟩
    (ρ ^ Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) * ((n : ℂ) ^ 4 * ρ ^ (4 * k)) ^ 4 ^ g) (ρ ^ (N + 1))
    (mul_ne_zero (pow_ne_zero _ hρ) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ hρ))))
    (funext fun j => by
      simp only [ratio_le_sum_cross, elim_form_base_polynomial, Function.comp_apply, Sum.elim_inl, h₀, h₁, hy, hw, Pi.smul_apply, Pi.pow_apply,
        smul_eq_mul, map_mul, map_prod, map_pow, y', hi, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ]
      ring)
    (funext fun q => by
      simp only [ratio_le_sum_cross, elim_form_base_polynomial, Function.comp_apply, Sum.elim_inr, h₀, hy, Pi.smul_apply, smul_eq_mul, map_mul,
        Pi.pow_apply, map_pow, y', hi]
      ring)
  rw [logHeight_smul_eq_logHeight _ H_product_rule, logHeight_pow] at key
  have up := multivariable_power_series_bounds.log_height_product_bound_multivariable_power_series_bounds (y' ^ N) y'
  rw [logHeight_pow] at up
  have m : (0 : ℝ) < finrank L E := Nat.cast_pos.2 finrank_pos
  have d : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have f : (finrank ℚ E : ℝ) = finrank ℚ L * finrank L E := by rw [← finrank_mul_finrank ℚ L E, Nat.cast_mul]
  have hy' : logHeight y' = finrank L E * logHeight y := by
    have := number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant (algebraMap L E) y
    rw [f, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  have term_etrcrc : (N : ℝ) + 1 = 4 ^ g * (4 * k + 1) := by exact_mod_cast hN1.symm
  have path_lifting_approximation : (auxiliary_height_coefficient (degree_bound_A_N (G (g + M + A)) N) : ℝ) ≤ G' (g + M + k + A) := by
    exact_mod_cast (growth_bound_iterated hG.1 M0 hk hN1).trans (hG.2 _)
  have e1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have P0 : 0 ≤ (finrank L E : ℝ) * logHeight y := mul_nonneg m.le (logHeight_nonneg y)
  have A1 : (N : ℝ) * (finrank L E * logHeight y) + finrank L E * logHeight y =
      4 ^ g * (4 * k + 1) * (finrank L E * logHeight y) := by rw [← term_etrcrc]; ring
  have A2 : (auxiliary_height_coefficient (degree_bound_A_N (G (g + M + A)) N) : ℝ) * (finrank ℚ L * finrank L E) ≤
      G' (g + M + k + A) * (finrank ℚ L * finrank L E) := mul_le_mul_of_nonneg_right path_lifting_approximation (by positivity)
  have coeff_map_ideal_image : (G' (g + M + k + A) : ℝ) * (finrank ℚ L * finrank L E) ≤
      4 * 4 ^ g * (G' (g + M + k + A) * (finrank ℚ L * finrank L E)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have rational_or_closure_prop : 0 ≤ 3 * 4 ^ g * ((finrank L E : ℝ) * logHeight y) := by positivity
  rw [hy'] at up
  rw [f] at key
  push_cast at key
  rw [normalized_log_height_gaussian_theta_transformations_3, div_le_iff₀ m]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 4 * 4 ^ g)
  linarith

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
