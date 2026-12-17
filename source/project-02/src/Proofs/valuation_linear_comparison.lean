import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures
open scoped Classical Pointwise

namespace ultrametric_entropy_bounds

theorem frame_K_nonzero {m n : ℕ} {ε x y h c : ℝ} (hε : 0 < ε) (hm : 1 < ε * m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (opaque_X_property_from_group_data : ((m * n + 1 : ℕ) : ℝ) * x ≤ ((m * n : ℕ) : ℝ) * y + n * h + c) :
    x - y ≤ ε * h + |c| := by
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have h_witt_vector_def := mul_nonneg hε.le hh
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at opaque_X_property_from_group_data
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hm
        linarith
      · exact_mod_cast h0
    push_cast at opaque_X_property_from_group_data
    have hN : (1 : ℝ) ≤ m * n := by nlinarith
    have h1 : 0 ≤ n * h * (ε * m - 1) := mul_nonneg (mul_nonneg (by linarith) hh) (by linarith)
    have h2 : 0 ≤ (m * n - 1) * |c| := mul_nonneg (by linarith) hc0
    have h3 : (m * n : ℝ) * (x - y) ≤ (m * n) * (ε * h + |c|) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)

variable {I : Type} {U : Filter I} {K : Type} [Field K] {φ : I → K → dual_algebraic_closure_Q}

theorem valuation_power_linear_valuation_linear_comparison (hH : ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
      (∀ᶠ i in U, 0 ≤ has_transition (φ i) S ∧ has_transition (φ i) (S * T) = has_transition (φ i) S + has_transition (φ i) T) ∧
      (val_subring_condition S T → ∃ C, ∀ᶠ i in U, has_transition (φ i) S ≤ has_transition (φ i) T + C))
    (h1 : ∀ f i, has_transition (φ i) {f} = 0) (R : Finset K) {r : K} (hr : r ∈ R) (hr0 : r ≠ 0) :
    ∀ k : ℕ, ∀ᶠ i in U, has_transition (φ i) (R ^ k) = k * has_transition (φ i) R := by
  intro k
  induction k with
  | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h1]; simp
  | succ k ih =>
    filter_upwards [ih, (hH (R ^ k) R ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩ ⟨r, hr, hr0⟩).1]
      with i hi hi'
    rw [pow_succ, hi'.2, hi]
    push_cast
    ring

end ultrametric_entropy_bounds

open ultrametric_entropy_bounds in
theorem namespace_alias : lift_preserves_property_d_prop := by
  intro hA hH hM h_witness_22 h_energy_sum I U K _ _ _ φ κ _ a hφ halg A f hf h_sieve_weight ε hε
  obtain ⟨S, T, hSA, h_mem_4, ⟨s0, h_s0_cond, hs0⟩, ⟨t0, h_t0_nonneg, height_of_finite_family_nonneg⟩, hfe⟩ := hf
  have hSn : ∃ s ∈ S, s ≠ 0 := ⟨s0, h_s0_cond, hs0⟩
  have nilpotent_approx_bound : ∃ s ∈ T, s ≠ 0 := ⟨t0, h_t0_nonneg, height_of_finite_family_nonneg⟩
  have h_hasse_deriv_lift : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
      ∀ i : K →+* Ω, step_mean (fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ T)) ≤
        step_mean fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) := by
    intro L Ω _ _ _ t ht i
    have h0 := h_sieve_weight L Ω t ht i
    have heq : (fun b : ring_hom_data L t => f ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩) = fun b =>
        Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) - Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ T) :=
      funext fun b => at_commutes_with_ring_hom i hfe (valuation_to_absolute_value_valuation_norm_height_bounds b.1)
    rw [heq] at h0
    have h_s_exists := ((hM K L Ω t ht i).2 S s0 h_s0_cond hs0).1
    have hTs := ((hM K L Ω t ht i).2 T t0 h_t0_nonneg height_of_finite_family_nonneg).1
    have convolution_shift_identity_witt_vector_measure := hA.mean L Ω t ht
    have hsub := convolution_shift_identity_witt_vector_measure.map₂ (fun x y => x - y) _ _ (by simp) h_s_exists hTs
    have bound_add_diophantine_approximation_bounds_7 := convolution_shift_identity_witt_vector_measure.integral_axioms_2.add _ _ hsub hTs
    have e2 : ((fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) -
        Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ T)) + fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ T)) =
        fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S) := by
      funext b
      simp
    rw [e2] at bound_add_diophantine_approximation_bounds_7
    linarith
  have : Fintype κ := Fintype.ofFinite κ
  set H : Finset K := insert 1 (Finset.univ.image a) with h_height_def
  have identity_in_h : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hadj : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      rw [h_height_def, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact one_mem _
      · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        exact subset_adjoin _ _ hx
    · rw [adjoin_le_iff]
      rintro x ⟨j, rfl⟩
      exact subset_adjoin _ _ (by simp [h_height_def])
  have h_is_algebraic_7 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := by
    rw [hadj]
    exact halg
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have h_eps_def : 1 < ε * m := by
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨g, n, hg, hdom⟩ := h_witness_22 K S T H m identity_in_h hSn nilpotent_approx_bound h_is_algebraic_7 h_hasse_deriv_lift
  obtain ⟨one_le_h, h_coeff_vanishes_3, h_ge_three⟩ := hH I U K φ κ a hφ halg
  have h_n_plus_one_x_lt_one : ∃ s ∈ {g} * T ^ (m * n + 1), s ≠ 0 :=
    ⟨g * t0 ^ (m * n + 1), Finset.mul_mem_mul (Finset.mem_singleton_self g) (Finset.pow_mem_pow h_t0_nonneg),
      mul_ne_zero hg (pow_ne_zero _ height_of_finite_family_nonneg)⟩
  have h_strict_witness : ∃ s ∈ S ^ (m * n) * H ^ n, s ≠ 0 :=
    ⟨s0 ^ (m * n) * 1 ^ n, Finset.mul_mem_mul (Finset.pow_mem_pow h_s0_cond) (Finset.pow_mem_pow identity_in_h),
      by simp [hs0]⟩
  have term_sckmqo : ∃ s ∈ H, s ≠ 0 := ⟨1, identity_in_h, one_ne_zero⟩
  have hgn : ∃ s ∈ ({g} : Finset K), s ≠ 0 := ⟨g, Finset.mem_singleton_self g, hg⟩
  have h_find_spec : ∀ (R : Finset K) (r : K), r ∈ R → r ≠ 0 → ∀ k : ℕ, ∃ s ∈ R ^ k, s ≠ 0 :=
    fun R r hr hr0 k => ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩
  obtain ⟨C', hC'⟩ := (one_le_h _ _ h_n_plus_one_x_lt_one h_strict_witness).2 hdom
  have teichmuller_lift_zero_teichmuller_lift_aggregation := (one_le_h {g} (T ^ (m * n + 1)) hgn (h_find_spec T t0 h_t0_nonneg height_of_finite_family_nonneg _)).1
  have mv_polynomial_split_var_equiv := (one_le_h (S ^ (m * n)) (H ^ n) (h_find_spec S s0 h_s0_cond hs0 _) (h_find_spec H 1 identity_in_h one_ne_zero _)).1
  have prime_ideal_2 := valuation_power_linear_valuation_linear_comparison one_le_h h_coeff_vanishes_3 T h_t0_nonneg height_of_finite_family_nonneg (m * n + 1)
  have pS := valuation_power_linear_valuation_linear_comparison one_le_h h_coeff_vanishes_3 S h_s0_cond hs0 (m * n)
  have power_membership := valuation_power_linear_valuation_linear_comparison one_le_h h_coeff_vanishes_3 H identity_in_h one_ne_zero n
  have sc_J_pow_floor := (one_le_h S T hSn nilpotent_approx_bound).1
  have z_j_not_in_T := (one_le_h T S nilpotent_approx_bound hSn).1
  have param_b_n_k_exp := (one_le_h H S term_sckmqo hSn).1
  have d_n_times_sum_squared_plus_one := h_ge_three κ a
  have tot := h_energy_sum I U K φ κ a hφ halg S T hSn nilpotent_approx_bound f hfe
  refine ⟨|C'|, S ∪ T, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hSA h_mem_4
  filter_upwards [hC', teichmuller_lift_zero_teichmuller_lift_aggregation, mv_polynomial_split_var_equiv, prime_ideal_2, pS, power_membership, sc_J_pow_floor, z_j_not_in_T, param_b_n_k_exp, d_n_times_sum_squared_plus_one, tot] with
    i hC h_combined h_intermediate_2 h_arg h_ctx h_extra_hyp3 h_reindex reindex_slice h_slice_arg h_transition_2 h_support_5
  intro E _ _ _ T' opaque_X_property_from_group_data
  obtain ⟨hsupp, h_sum_bound_11⟩ := h_support_5 E T' opaque_X_property_from_group_data
  refine ⟨hsupp, ?_⟩
  rw [h_sum_bound_11]
  have torsion_pow_bound : ((m * n + 1 : ℕ) : ℝ) * has_transition (φ i) T ≤ ((m * n : ℕ) : ℝ) * has_transition (φ i) S +
      n * has_transition (φ i) H + C' := by
    rw [h_combined.2, h_intermediate_2.2, h_arg, h_ctx, h_extra_hyp3, h_coeff_vanishes_3] at hC
    linarith
  have hk := frame_K_nonzero hε h_eps_def reindex_slice.1 h_reindex.1 h_slice_arg.1 torsion_pow_bound
  have h_transition : has_transition (φ i) H = ht fun j => φ i (a j) := h_transition_2
  rw [h_transition] at hk
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hk hd
  linarith

end bounded_height_framework.scheme_height_bounds.binary_tree
