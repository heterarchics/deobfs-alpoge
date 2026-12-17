module

public import Proofs.weighted_sum_construction_3
public import Proofs.sieve_equidistribution_bound
public import Proofs.gaussian_factor_invariance
public import Proofs.cone_eval_mod_p
public import Proofs.monotone_approximability_radius

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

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

private lemma step_as_sum_of_indicators_sieve_approximation (g : Parameters) (f : ℕ → ℕ) : truncation_cone_approximation.of_submodule (weighted_sum_over_partition g f) = weighted_indicator_sum_sieve_approximation_2 g f := by
  funext j μ
  by_cases h : ∃ i < g.K, μ ∈ g.pairing_map i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [step_function_at_index hi₀ hμ, truncation_cone_approximation.of_submodule, sum_function_at_index hi₀ hμ]
  · push Not at h
    rw [step_function_outside_intervals h, truncation_cone_approximation.of_submodule, sum_function_outside_intervals h]
    simp

private lemma reindexed_value_bounded_by_one (g : Parameters) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : weighted_indicator_sum_sieve_approximation_2 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.pairing_map i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [step_function_at_index hi₀ hμ]
    split_ifs <;> simp
  · push Not at h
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

private lemma smul_preserves_approximation_property {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {sc : sieve_parameter_context} {τ' : ℝ} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {yp term_mvzjqw : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    {e e' : ℝ} (c : ℝ≥0) (h : approximation_condition_sieve_approximation sc τ' y yp e) (hc : 1 ≤ c) (he : 0 ≤ e) (hee : (c : ℝ) * e ≤ e')
    (hyp : ∀ P ∈ sc.ω.S, ∀ E : product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E → c • yp P E = term_mvzjqw P E) :
    approximation_condition_sieve_approximation sc τ' (approximation_data_field_sieve_construction.smul c y) term_mvzjqw e' := by
  intro X hX
  have hM := h X hX
  unfold prime_weight_structure.weight_exception_sum_bound at hM ⊢
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hee' : e ≤ e' := le_trans (by nlinarith) hee
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hee')
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE hτ
    have hd := hQ E hE hτ
    rw [← hyp P hP.1 E hE]
    show dist (w.A.field_map P (c • y.Y X)) ((w.core P).core_morphism_map (c • yp P E)) ≤ e'
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, Core.nnonneg_smul, normed_smul_metric_space.dist_smul_nnreal]
    exact le_trans (mul_le_mul_of_nonneg_left hd c.2) hee
  · intro P _ _
    exact sc.ω.nonneg P

private lemma coefficient_inequality_for_large_T {sc : sieve_parameter_context} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 30 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 17 * zmod_equidistribution_main.sieve_decay_power sc 6 := by
  unfold zmod_equidistribution_main.sieve_decay_power
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  set x : ℝ := sc.T ^ (((729 : ℕ) : ℝ)⁻¹) with h_x_def
  have hx0 : 0 < x := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_prod_ne_zero : x ^ 729 = sc.T := Real.rpow_inv_natCast_pow valuation_subring_integral.le (by norm_num)
  have reduction_coordinate_height_dichotomy : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = x⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le, h_x_def]
    norm_num
  have h5 : sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = (x ^ 3)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le, h_x_def, ← Real.rpow_mul_natCast valuation_subring_integral.le]
    norm_num
  rw [h5, reduction_coordinate_height_dichotomy]
  have hx2 : 2 ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : x ^ 729 < 2 ^ 729 := pow_lt_pow_left₀ hlt hx0.le (by norm_num)
    rw [h_prod_ne_zero] at h1
    have h2 : (2 : ℝ) ^ 729 < 10 ^ 5000 :=
      calc (2 : ℝ) ^ 729 ≤ 10 ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ < 10 ^ 5000 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    exact absurd (lt_of_lt_of_le (h1.trans h2) hT) (lt_irrefl _)
  have h_x_le_shift : 4 ≤ x ^ 2 := by nlinarith
  have key : 30 * x ≤ 17 * x ^ 3 := by
    have hx3 : x ^ 3 = x * x ^ 2 := by ring
    rw [hx3]
    nlinarith [mul_le_mul_of_nonneg_left h_x_le_shift hx0.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx0]
  linarith

private lemma distinct_mod_prime_if_close {P : ℕ} (hP : 7 ≤ P) {a b : ℤ} (hab : a ≠ b) (h : |a - b| ≤ 2) :
    (a : ZMod P) ≠ (b : ZMod P) := by
  intro he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have kernel_nonzero_2 : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hle := Int.le_of_dvd kernel_nonzero_2 ((dvd_abs _ _).mpr he)
  rw [abs_sub_comm] at hle
  have : (7 : ℤ) ≤ P := by exact_mod_cast hP
  omega

private lemma injective_triple_map {P : ℕ} (hP : 7 ≤ P) (a b : Fin 3)
    (h : option_int_type.mk_word P (some ((![0, 1, 2] : Fin 3 → ℤ) a)) = option_int_type.mk_word P (some ((![0, 1, 2] : Fin 3 → ℤ) b))) :
    a = b := by
  have h' := OnePoint.coe_injective h
  by_contra hab
  refine distinct_mod_prime_if_close hP (fin3_embedding_injective.ne hab) ?_ h'
  fin_cases a <;> fin_cases b <;> simp

open Classical in
private lemma main_identity {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : Parameters) (f : ℕ → ℕ)
    (bilinear_form_neg_left : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable E) :
    (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i => option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution (w := w) P n ![0, 1, 2] example_values ϖ (fun i => mk_renaming_perm (example_values i)) (fun i => optional_nnreal_val k (example_values i))
          (fun _ _ => weighted_indicator_sum_sieve_approximation_2 g f) E) (sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (1, 0))) = build_W_prime_M_F_from_E (w := w) n ϖ m k g f P E := by
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (fun o (i : Fin (m + 1)) => E o ((), i)) := by
    let e : (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun x i => x ((), i), invFun := fun y a => y a.2,
        left_inv := fun x => by funext a; rfl, right_inv := fun y => rfl }
    exact hE.comp (equiv_is_valid e)
  have almost_every : ∀ i : Fin 3, sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution (w := w) P n ![0, 1, 2] example_values ϖ (fun i => mk_renaming_perm (example_values i))
      (fun i => optional_nnreal_val k (example_values i)) (fun _ _ => weighted_indicator_sum_sieve_approximation_2 g f) E
        (option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      cone_family_by_option_int (w.sys P hP) n ((ϖ * mk_renaming_perm (example_values i)) • sieve_equidistribution.scaled_weight_family (optional_nnreal_val k (example_values i)) (fun _ => weighted_indicator_sum_sieve_approximation_2 g f) ())
        (fun o l => E o ((), l)) (example_values i) := by
    intro i
    have hex : ∃ j, option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
        option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) := ⟨i, rfl⟩
    unfold sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [injective_triple_map hP _ _ hex.choose_spec]
    unfold sieve_equidistribution.conditional_main_term
    rw [dite_eq_left_of_eq_true (eq_true hP), Finset.univ_unique, finprod_singleton]
    have hT : all_satisfy_predicate n (sieve_equidistribution.scaled_weight_family (optional_nnreal_val k (example_values i)) (fun _ : Unit × Fin (m + 1) => weighted_indicator_sum_sieve_approximation_2 g f) ()) :=
      fun l => scalar_mul_preserves_bound (step_function_bounded_by_n g bilinear_form_neg_left) _
    rw [cone_evaluation_bounds.linear_in_first_arg (w.sys P hP) hT _ one_point_weighted_sum_probabilistic_independence_bounds]
  have h3 : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc]
    norm_num
  rw [smul_smul, h3]
  unfold build_W_prime_M_F_from_E
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  unfold truncation_cone_approximation.weighted_average_moment_function
  refine congrArg (fun x => ϖ⁻¹ • x) ?_
  have h_set_eq_singleton : (Finset.univ.image fun i : Fin 3 => option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext x
    simp [option_int_type.mk_word, Fin.exists_fin_succ, eq_comm]
  have existence_special_eigenvector : sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (1, 0) = OnePoint.infty := by simp [sieve_equidistribution.projective_point_mod_p_sieve_equidistribution]
  have hn3 : truncation_cone_approximation.three_point_finset (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    simp [truncation_cone_approximation.three_point_finset, option_int_type.mk_word]
  have h0 : option_int_type.mk_word (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by simp [option_int_type.mk_word]
  rw [h_set_eq_singleton, existence_special_eigenvector, hn3, h0]
  refine sieve_equidistribution.specific_point_invariance (P : ℕ) (by omega) _ _ ?_ ?_ ?_
  · have e2 : ((2 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) := by simp [option_int_type.mk_word]
    have n1 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ option_int_type.mk_word (P : ℕ) none := OnePoint.coe_ne_infty _
    have composite_ceil : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ option_int_type.mk_word (P : ℕ) (some (-2)) := by
      intro h
      have h' := OnePoint.coe_injective h
      exact distinct_mod_prime_if_close hP (a := -1) (b := -2) (by norm_num) (by norm_num) (by simpa using h')
    rw [e2, almost_every 2]
    simp only [truncation_cone_approximation.three_branch_moment_function, n1, composite_ceil, ↓reduceIte]
    have h_log_height : (ϖ * mk_renaming_perm (example_values 2)) • sieve_equidistribution.scaled_weight_family (optional_nnreal_val k (example_values 2)) (fun _ : Unit × Fin (m + 1) => weighted_indicator_sum_sieve_approximation_2 g f) () =
        ϖ • truncation_cone_approximation.scaled_indicator_tuple (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (weighted_sum_over_partition g f) := by
      funext l j μ
      simp [sieve_equidistribution.scaled_weight_family, truncation_cone_approximation.scaled_indicator_tuple, step_as_sum_of_indicators_sieve_approximation, example_values, mk_renaming_perm, optional_nnreal_val, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_log_height ▸ rfl
  · have e1 : ((1 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) := by simp [option_int_type.mk_word]
    have n1 : option_int_type.mk_word (P : ℕ) (some (-2)) ≠ option_int_type.mk_word (P : ℕ) none := OnePoint.coe_ne_infty _
    have composite_ceil : ((-2 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some (-2)) := by simp [option_int_type.mk_word]
    rw [e1, almost_every 1]
    simp only [truncation_cone_approximation.three_branch_moment_function, n1, composite_ceil, ↓reduceIte]
    have h_log_height : (ϖ * mk_renaming_perm (example_values 1)) • sieve_equidistribution.scaled_weight_family (optional_nnreal_val k (example_values 1)) (fun _ : Unit × Fin (m + 1) => weighted_indicator_sum_sieve_approximation_2 g f) () =
        ϖ • truncation_cone_approximation.scaled_indicator_tuple (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (weighted_sum_over_partition g f) := by
      funext l j μ
      simp [sieve_equidistribution.scaled_weight_family, truncation_cone_approximation.scaled_indicator_tuple, step_as_sum_of_indicators_sieve_approximation, example_values, mk_renaming_perm, optional_nnreal_val, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_log_height ▸ rfl
  · have e0 : ((0 : ZMod P) : OnePoint (ZMod P)) = option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) := by simp [option_int_type.mk_word]
    rw [e0, almost_every 0]
    simp only [truncation_cone_approximation.three_branch_moment_function, option_int_type.mk_word, ↓reduceIte]
    have h_log_height : (ϖ * mk_renaming_perm (example_values 0)) • sieve_equidistribution.scaled_weight_family (optional_nnreal_val k (example_values 0)) (fun _ : Unit × Fin (m + 1) => weighted_indicator_sum_sieve_approximation_2 g f) () =
        ϖ • truncation_cone_approximation.scaled_indicator_tuple (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) (weighted_sum_over_partition g f) := by
      funext l j μ
      simp [sieve_equidistribution.scaled_weight_family, truncation_cone_approximation.scaled_indicator_tuple, step_as_sum_of_indicators_sieve_approximation, example_values, mk_renaming_perm, optional_nnreal_val, smul_eq_mul, nsmul_eq_mul]
      ring
    exact h_log_height ▸ rfl

theorem main_existence_theorem_sieve_approximation : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ J : w.field_sieve_data sc q (weighted_indicator_sum_sieve_approximation_2 g f),
      approximation_condition_sieve_approximation sc (sc.τ / sc.T) (construct_from_J m k J q' ϖ R) (build_W_prime_M_F_from_E sc.n ϖ m k g f) (20 * zmod_equidistribution_main.sieve_decay_power sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g parameter_constraints_main h_beta_in_g eval2_homogeneous_scaling_compatible_embedding_lifting h_pow_le_17 Θ r m k hm main_conjunction_third_group_holds hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep beta_in_t hη ϖ i₀ hi₀ hϖ f bilinear_form_neg_left hf R decomposition_x h_radius_bound_2
    q q' _ _ h_eq_q nonvanishing_log_representation hq' J
  obtain ⟨-, hK, h_log_bound_96, h_bound_122, -⟩ := parameter_constraints_main
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T :=
      calc (Θ ^ 2) ^ 1000 = Θ ^ 2000 := by ring
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
        _ ≤ sc.T := h_scaled_bound_le_threshold
    have h2 : ((Θ ^ 2) ^ 1000) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h_m_plus_k_eq_r : (m : ℝ) + k = r := by exact_mod_cast main_conjunction_third_group_holds
  have hrs : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hm0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3s : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hβ : sc.T ^ 2 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx (by norm_num)) h_bound_122
  have h_poly_ineq_6 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have h_final_2 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.beta_pos_x.le h_poly_ineq_6
  have h_sc_bound_2 : sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have h_indep_family_2 : sc.T ≤ 2 / 5 * sc.T ^ 2 := by nlinarith
    linarith
  have v_positive : (0 : ℝ) < ϖ := by linarith
  have h_archimedean_val : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (le_trans (Nat.le_add_right _ _) hi₀)
  have exp_le_bound : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_archimedean_val g.h_eta_pos_4.le)) h_log_bound_96
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hβ
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_varpi_le_sc : (ϖ : ℝ) ≤ sc.G := by
    rw [hϖ]
    calc 2 / 5 * (g.β * Real.exp (i₀ * g.η)) ≤ g.β * sc.T := by
          have := mul_le_mul_of_nonneg_left exp_le_bound g.beta_pos_x.le
          have : 0 ≤ g.β * Real.exp (i₀ * g.η) := by positivity
          linarith
      _ ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ h_product_ge_one (by norm_num)
      _ ≤ sc.G := h_beta_in_g
  have sc_g_sq_le_ratio : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ v_positive]
    linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := le_trans analytic_approx sc.t_upper_bound
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) h_pow_le_17
  have h_m_le_n_3 : m ≤ r := by omega
  have hQ : (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h1 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_m_le_n_3
    have h2 : (m : ℝ) + 1 ≤ r + 1 := by linarith [(Nat.cast_le.mpr h_m_le_n_3 : (m : ℝ) ≤ r)]
    have h3 : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (q' : ℝ) * sc.T ^ 10)
    calc (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 = (3 ^ m * (m + 1)) * ((q' : ℝ) * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * ((q' : ℝ) * sc.T ^ 10) := h4
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_eq_q
  have h_log_inverse_eq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q' by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hc : ∀ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) + m + optional_nnreal_val k (example_values i) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    fin_cases i <;> simp [example_values, mk_renaming_perm, optional_nnreal_val] <;> linarith
  have hnd : ∀ (i : Fin 3) (u : ℤ), example_values i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [example_values] at h <;> subst h <;> norm_num
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have log_height_upper_bound_height_bounds_and_monotonicity : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    all_goals simp; linarith
  have ho : ∀ i : Fin 3, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') (example_values i)
      (optional_nnreal_val k (example_values i)) (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k (example_values i)) fun _ => J)))
      ((R : ℝ) / (ϖ : ℝ)) (zmod_equidistribution_main.sieve_decay_power sc 5) := fun i =>
    spectral_character_approximation.main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing (sieve_equidistribution.secondary_sieve_bound eval2_homogeneous_scaling_compatible_embedding_lifting (example_values i) (hnd i) (optional_nnreal_val k (example_values i)) (mk_renaming_perm (example_values i))
      (hc i) (fun _ => J) (fun _ => hq') (fun _ => nonvanishing_log_representation) hnm) sc_g_sq_le_ratio
  have h5 := sieve_equidistribution.main_equidistribution_bound_sieve_equidistribution (w := w) (Φ := Unit) (r := m) eval2_homogeneous_scaling_compatible_embedding_lifting fin3_embedding_injective (by norm_num) h3s existence_special_eigenvector log_height_upper_bound_height_bounds_and_monotonicity ϖ h_sc_bound_2 h_varpi_le_sc
    R h_radius_bound_2 hΛ example_values hnd (fun i => mk_renaming_perm (example_values i)) (fun i => optional_nnreal_val k (example_values i)) hc
    (g := fun _ _ => weighted_indicator_sum_sieve_approximation_2 g f) (fun _ _ => step_function_bounded_by_n g bilinear_form_neg_left) (fun _ _ => reindexed_value_bounded_by_one g f) hnm
    (Q := fun _ _ => q) (fun _ _ => h_log_inverse_eq) (Q' := fun _ => q') (fun _ _ => J) (fun _ _ _ => hQ) (fun _ => hq') ho
  have reduction_coordinate_height_dichotomy : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ∧ 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; constructor <;> positivity
  refine smul_preserves_approximation_property 3 h5 (by norm_num) (by linarith [reduction_coordinate_height_dichotomy.1, reduction_coordinate_height_dichotomy.2]) ?_ ?_
  · have := coefficient_inequality_for_large_T eval2_homogeneous_scaling_compatible_embedding_lifting.1
    push_cast
    linarith [reduction_coordinate_height_dichotomy.1]
  · intro P h_weighted_homog_sum E hE
    exact main_identity sc.n ϖ m k g f bilinear_form_neg_left P (sc.ω.prime_lower_bound_2 P h_weighted_homog_sum) E hE

end spectral_character_approximation.normalization_structure
