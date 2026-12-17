module
public import Proofs.weighted_sum_construction_3
public import Proofs.sieve_equidistribution_bound
public import Proofs.gaussian_factor_invariance
public import Proofs.cone_eval_mod_p

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.galois_compositum_lift
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private lemma g_fiber_injective {g : Parameters} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.pairing_map i) (hj : μ ∈ g.pairing_map j) : i = j := by
  have key : ∀ {a b : ℕ}, μ ∈ g.pairing_map a → μ ∈ g.pairing_map b → a ≤ b := by
    intro a b ha hb
    simp only [Parameters.pairing_map, Set.mem_Ioc] at ha hb
    have h1 : g.β * Real.exp (a * g.η) < g.β * Real.exp ((b + 1) * g.η) := lt_of_lt_of_le ha.1 hb.2
    have h2 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.beta_pos_x.le
    have h3 : (a : ℝ) * g.η < (b + 1) * g.η := Real.exp_lt_exp.mp h2
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.h_eta_pos_4.le
    have h5 : a < b + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (key hi hj) (key hj hi)

private lemma step_function_at_index {g : Parameters} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.pairing_map i₀)
    (j : ℕ) : weighted_indicator_sum_sieve_approximation_2 g f j μ = if j < f i₀ then 1 else 0 := by
  unfold weighted_indicator_sum_sieve_approximation_2
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [hμ]
  · intro i _ kernel_nonzero_2
    have hn : μ ∉ g.pairing_map i := fun h => kernel_nonzero_2 (g_fiber_injective h hμ)
    split_ifs <;> simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma step_function_outside_intervals {g : Parameters} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.pairing_map i) (j : ℕ) :
    weighted_indicator_sum_sieve_approximation_2 g f j μ = 0 := by
  unfold weighted_indicator_sum_sieve_approximation_2
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [hn]

private lemma sum_function_at_index {g : Parameters} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.pairing_map i₀) :
    weighted_sum_over_partition g f μ = f i₀ := by
  unfold weighted_sum_over_partition
  rw [Finset.sum_eq_single i₀]
  · simp [hμ]
  · intro i _ kernel_nonzero_2
    have hn : μ ∉ g.pairing_map i := fun h => kernel_nonzero_2 (g_fiber_injective h hμ)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma sum_function_outside_intervals {g : Parameters} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.pairing_map i) :
    weighted_sum_over_partition g f μ = 0 := by
  unfold weighted_sum_over_partition
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [h i (Finset.mem_range.mp hi)]

private lemma eq_polynomial_approximation_core (g : Parameters) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    truncation_cone_approximation.of_submodule (weighted_sum_over_partition g f) j μ = weighted_indicator_sum_sieve_approximation_2 g f j μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.pairing_map i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [step_function_at_index hi₀ hμ, truncation_cone_approximation.of_submodule, sum_function_at_index hi₀ hμ]
  · push_neg at h
    rw [step_function_outside_intervals h, truncation_cone_approximation.of_submodule, sum_function_outside_intervals h]
    simp

private lemma reindexed_value_bounded_by_one (g : Parameters) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : weighted_indicator_sum_sieve_approximation_2 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.pairing_map i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [step_function_at_index hi₀ hμ]
    split_ifs <;> simp
  · push_neg at h
    rw [step_function_outside_intervals h]
    exact zero_le_one

private lemma step_function_bounded_by_n (g : Parameters) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) : decreasing_truncated_sequence_prop n (weighted_indicator_sum_sieve_approximation_2 g f) := by
  refine ⟨fun j => ?_, ⟨1, reindexed_value_bounded_by_one g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold weighted_indicator_sum_sieve_approximation_2
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.pairing_map i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold weighted_indicator_sum_sieve_approximation_2
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold weighted_indicator_sum_sieve_approximation_2
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private lemma scalar_mul_preserves_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0) : decreasing_truncated_sequence_prop n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun j => ?_, ⟨c * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact measurable_const.mul (hm j)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hB j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmono j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · funext μ
    simp [Pi.smul_apply, hz j hj]

private lemma zmod_inj_of_lt_polynomial_approximation_core {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

open Classical in
theorem main_bound_decomposition_polynomial_approximation_core (g : Parameters) (f : ℕ → ℕ) {n : ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n) (m k : ℕ) {ϖ : ℝ≥0} (hϖ : 0 < ϖ)
    (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    build_W_prime_M_F_from_E (w := w) n ϖ m k g f P E = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i => option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution (w := w) (r := m) P n (![0, 1, 2] : Fin 3 → ℤ) example_values ϖ (fun i => mk_renaming_perm (example_values i))
          (fun i => optional_nnreal_val k (example_values i)) (fun _ _ => weighted_indicator_sum_sieve_approximation_2 g f) E)
        (sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := hP
  set Z : product_finite_type → Fin (m + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hE (Equiv.arrowCongr (Equiv.punitProd (Fin (m + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold build_W_prime_M_F_from_E
  rw [dif_pos h7]
  unfold truncation_cone_approximation.weighted_average_moment_function
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have h_zero_locus_prop : (Finset.univ.image fun i => option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, option_int_type.mk_word, eq_comm]
  have existence_special_eigenvector : sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [sieve_equidistribution.projective_point_mod_p_sieve_equidistribution]
  have hn3 : truncation_cone_approximation.three_point_finset (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold truncation_cone_approximation.three_point_finset
    simp [option_int_type.mk_word]
  have norm_nonneg_z : option_int_type.mk_word (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [option_int_type.mk_word]
  have hch : ∀ j u : Fin 3, option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [option_int_type.mk_word, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := zmod_inj_of_lt_polynomial_approximation_core (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have almost_every : ∀ u : Fin 3, sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution (w := w) (r := m) P n ![0, 1, 2] example_values ϖ (fun i => mk_renaming_perm (example_values i))
      (fun i => optional_nnreal_val k (example_values i)) (fun _ _ => weighted_indicator_sum_sieve_approximation_2 g f) E
      (option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * mk_renaming_perm (example_values u)) • cone_family_by_option_int (w.sys P h7) n
        (sieve_equidistribution.scaled_weight_family (r := m) (optional_nnreal_val k (example_values u)) (fun _ : Unit × Fin (m + 1) => weighted_indicator_sum_sieve_approximation_2 g f) ()) Z
        (example_values u) := by
    intro u
    have hex : ∃ i, option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    unfold sieve_equidistribution.conditional_main_term
    rw [dif_pos h7, Finset.univ_unique, finprod_singleton]
  have scalar_bound : ∀ u : Fin 3, u ≠ 0 → ((ϖ * mk_renaming_perm (example_values u)) •
      sieve_equidistribution.scaled_weight_family (r := m) (optional_nnreal_val k (example_values u)) (fun _ : Unit × Fin (m + 1) => weighted_indicator_sum_sieve_approximation_2 g f) () : mono_data m) =
      ϖ • truncation_cone_approximation.scaled_indicator_tuple (m := m) (fun i => 3 * (m - i)) (weighted_sum_over_partition g f) := by
    intro u hu
    have hcu : mk_renaming_perm (example_values u) = 3 ∧ optional_nnreal_val k (example_values u) = 0 := by
      fin_cases u
      · exact absurd rfl hu
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [sieve_equidistribution.scaled_weight_family, Pi.smul_apply, smul_eq_mul, truncation_cone_approximation.scaled_indicator_tuple, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, eq_polynomial_approximation_core, add_zero]
    push_cast
    try simp only [eq_polynomial_approximation_core]
    ring
  have h_nonneg_11 : ((ϖ * mk_renaming_perm (example_values 0)) •
      sieve_equidistribution.scaled_weight_family (r := m) (optional_nnreal_val k (example_values 0)) (fun _ : Unit × Fin (m + 1) => weighted_indicator_sum_sieve_approximation_2 g f) () : mono_data m) =
      ϖ • truncation_cone_approximation.scaled_indicator_tuple (m := m) (fun i => 4 * (m - i + k)) (weighted_sum_over_partition g f) := by
    have hcu : mk_renaming_perm (example_values 0) = 4 ∧ optional_nnreal_val k (example_values 0) = k := ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [sieve_equidistribution.scaled_weight_family, Pi.smul_apply, smul_eq_mul, truncation_cone_approximation.scaled_indicator_tuple, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, eq_polynomial_approximation_core]
    push_cast
    try simp only [eq_polynomial_approximation_core]
    ring
  have hT : ∀ u : Fin 3, all_satisfy_predicate n
      (sieve_equidistribution.scaled_weight_family (r := m) (optional_nnreal_val k (example_values u)) (fun _ : Unit × Fin (m + 1) => weighted_indicator_sum_sieve_approximation_2 g f) ()) :=
    fun u i => scalar_mul_preserves_bound (step_function_bounded_by_n g bilinear_form_neg_left) _
  have h_m_le_12 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [h_zero_locus_prop, existence_special_eigenvector, sieve_equidistribution.specific_point_invariance (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, norm_nonneg_z]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [option_int_type.mk_word], almost_every 2, ← linear_in_first_arg (w.sys P h7) (hT 2) _ one_point_weighted_sum_probabilistic_independence_bounds, scalar_bound 2 (by decide)]
    unfold truncation_cone_approximation.three_branch_moment_function
    simp [option_int_type.mk_word, h_m_le_12]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [option_int_type.mk_word], almost_every 1, ← linear_in_first_arg (w.sys P h7) (hT 1) _ one_point_weighted_sum_probabilistic_independence_bounds, scalar_bound 1 (by decide)]
    unfold truncation_cone_approximation.three_branch_moment_function
    simp [option_int_type.mk_word]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [option_int_type.mk_word], almost_every 0, ← linear_in_first_arg (w.sys P h7) (hT 0) _ one_point_weighted_sum_probabilistic_independence_bounds, h_nonneg_11]
    unfold truncation_cone_approximation.three_branch_moment_function
    simp [option_int_type.mk_word]
    rfl

end spectral_character_approximation.normalization_structure.galois_compositum_lift
