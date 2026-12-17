import Proofs.log_prime_degree_bound
import Proofs.elliptic_curve_height

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

private theorem step_function_sum_bound {A : adelic_structure} (d : entropy_structure A) {k : ℕ} (E : bounded_matrix_family A k) {s : ℤ}
    {u G : ℕ} (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h₀ : E.twisted_all_steps_in_complement (0, 1))
    (hs' : E.twisted_all_steps_in_complement ((s : ℚ), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, translated_relation_scaled_measure.rel_translated_distance ℓ ((G : ℝ) * u.factorization ℓ) ((E.support_pair (0, 1)).step a)
      ((E.support_pair ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ padic_matrix_height_bounds.prime_sum_coefficient E ℓ := by
  set f : ℤ → ℝ := fun a => translated_relation_scaled_measure.rel_translated_distance ℓ ((G : ℝ) * u.factorization ℓ)
    ((E.support_pair (0, 1)).step a) ((E.support_pair ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI₀ : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.support_pair (0, 1)) E.total_rank_sum := by
    have h := E.tomatrix_step_function_data_structure.stepped_point_is_nonzero (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.tomatrix_step_function_data_structure.step_identity_on_valid_points h₀] at h
  have hI₁ : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.support_pair ((s : ℚ), 1)) E.total_rank_sum := by
    have h := E.tomatrix_step_function_data_structure.stepped_point_is_nonzero (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.tomatrix_step_function_data_structure.step_identity_on_valid_points hs'] at h
  have h_g_le_k : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.total_rank_sum)).image fun j : ℕ => (E.total_rank_sum : ℤ) - j with hI
  have hout : ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.total_rank_sum : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.total_rank_sum : ℝ) := by exact_mod_cast h
      have e₀ : (E.support_pair (0, 1)).step (a : ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.support_pair (0, 1)).anti hc)
      have e₁ : (E.support_pair ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.support_pair ((s : ℚ), 1)).anti (by linarith))
      simp only [hf, translated_relation_scaled_measure.rel_translated_distance, e₀,         e₁, ring_like_structure_on_relation.shift_join]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.total_rank_sum : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.total_rank_sum - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (E.total_rank_sum : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e₀ : (E.support_pair (0, 1)).step (a : ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.support_pair (0, 1)).anti hc)
      simp only [hf, translated_relation_scaled_measure.rel_translated_distance, e₀, adelic_structure.base_change_bot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric bot_le, ENNReal.toReal_zero]
  have opaque_X_property_from_group_data : ∀ j ∈ Finset.range (2 * E.total_rank_sum),
      f ((E.total_rank_sum : ℤ) - j) ≤ A.local_relative_measure ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.step_infimum_submodule (j + 1)) := by
    intro j _
    have h := padic_height_relation E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, translated_relation_scaled_measure.rel_translated_distance, adelic_structure.smith_invariant_to_real]
    push_cast
    exact ENNReal.toReal_mono
      (adelic_structure.smith_invariant_finite_of_valuation_finite ℓ (d.summable _ _ (adelic_structure.mass_le_height_of_z_bound E.tomatrix_step_function_data_structure E.fin (j + 1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.total_rank_sum), f ((E.total_rank_sum : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ padic_matrix_height_bounds.prime_sum_coefficient E ℓ := Finset.sum_le_sum opaque_X_property_from_group_data

theorem good_step_bound_existence_instance : exists_good_step_bound := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f : ℤ → ℝ := fun a => gaussian_prime_sum_bounds.truncated_log_sum A u G ((E.support_pair (0, 1)).step a)
    ((E.support_pair ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ energy_function_bilinear_lipschitz_energy d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ measure_minkowski_constructions.mirror_pair_structure.support_function_set u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            translated_relation_scaled_measure.rel_translated_distance ℓ ((G : ℝ) * u.factorization ℓ) ((E.support_pair (0, 1)).step a)
              ((E.support_pair ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, gaussian_prime_sum_bounds.truncated_log_sum, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ measure_minkowski_constructions.mirror_pair_structure.support_function_set u, padic_matrix_height_bounds.prime_sum_coefficient E ℓ * Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (step_function_sum_bound d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ energy_function_bilinear_lipschitz_energy d E := log_prime_sum_bounded_by_energy d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + L))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L : ℝ) * f a)
    (g := fun _ => energy_function_bilinear_lipschitz_energy d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩

end multivariate_polynomial_homogeneous.bilinear_lipschitz_energy
