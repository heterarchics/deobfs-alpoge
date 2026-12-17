module
public import Proofs.zmod_tuple_bijections
public import Proofs.three_point_sieve
public import Proofs.approximate_linear_combination
public import Proofs.error_bound_adjustment
public import Proofs.rational_approximation_construction
public import Proofs.pairwise_independence_sum
public import Proofs.weighted_prime_exception_bound
public import Proofs.cone_construction_properties
public import Proofs.rational_approx_predicate
public import Proofs.modular_polynomial_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.modular_polynomial_evaluation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem main_approximation_distance_bound {sc : sieve_parameter_context} {κ m : ℕ} (hm1 : 1 ≤ m) {q : is_norm_on_R2 κ m → ℕ} [∀ α, NeZero (q α)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) a) (X : ∀ α, product_finite_type → ZMod (q α)) (hX : ∀ α, uniform_random_variable (X α))
    (wt : is_norm_on_R2 κ m → ℝ≥0) (hwt : ∀ α, (wt α : ℝ) ≤ m) {τ' : ℝ} (hτ : sc.τ ≤ τ') (hτ1 : 2 * τ' ≤ 1)
    (hN : (Fintype.card (is_norm_on_R2 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2) (subgroup_index_finite : (m : ℝ) ≤ sc.G)
    (mem_map_witness : (m : ℝ) * sc.e ≤ 1) :
    sc.ω.weight_exception_sum_bound ((Fintype.card (is_norm_on_R2 κ m) + 1) * sc.e) fun P =>
      ∀ E' : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n), (∀ α, exceptional_set_density_prop τ' (E' α) (lift_vec_to_O (X α))) →
        dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => wt α • (J α).Y (X α)))
          (span_of_finset_pairwise Finset.univ fun α => wt α • w.parallel_set P sc.n a (E' α)) ≤
        20 * (Fintype.card (is_norm_on_R2 κ m) + 1) * (m * sc.e) + sc.e +
          Fintype.card (is_norm_on_R2 κ m) * (m * (sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T)) := by
  classical
  set N := Fintype.card (is_norm_on_R2 κ m) with card_def_x
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hY : 1 ≤ sc.Y := by
    have h1 := (sc.scaled_component_has P₀ hP₀).2
    have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P₀ hP₀
    linarith
  have hq : ∀ α, ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q α ≤ sc.τ := by
    intro α P hP
    have pos_power_term : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_card_bound_8 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by linarith) (sc.scaled_component_has P hP).2 _
    have h2 := (J α).hat
    rw [div_le_iff₀ pos_power_term]
    have : 0 ≤ sc.Y ^ sc.n := by positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_card_bound_8 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    have h1 := Real.log_le_log (by linarith) (sc.scaled_component_has P hP).2
    have h2 := sc.log_bound_34
    have h3 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have h_construction : ∀ α, ∃ J' : w.approximation_structure_field_sieve_construction sc.ω (q α) sc.n a sc.G sc.G (sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    (J α).toapproximation_structure_field_sieve_construction.shift_error_bound w (J α).iterative_join (J α).le_one hτ hτ1 (hq α) hh
  choose J' hJ' using h_construction
  have h_matrix_eq_2 := sc.ω.weight_condition_finset_sum Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop τ' E (lift_vec_to_O (X α)) →
      dist (w.A.field_map P ((J α).Y (X α))) (w.parallel_set P sc.n a E) ≤ sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T)
    (fun α _ => by
      have h := (J' α).names (X α) (hX α)
      rw [hJ' α] at h
      exact h)
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he0 := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := by
    refine sc.linear_log_cubic_bound.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_mul_le_mul_6 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have happ : ∀ α ∈ (Finset.univ : Finset (is_norm_on_R2 κ m)),
      w.approximation_sequence (wt α • (J α).Y (X α)) (m * sc.G) (m * sc.G) (m * sc.e) := by
    intro α _
    have h := main_construction_data_additive_combinatorics_sieve.approximation_sequence.smul (w := w) ((J α).approx (X α) (hX α)) (wt α)
    exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h (mul_le_mul_of_nonneg_right (hwt α) (by linarith))
      (mul_le_mul_of_nonneg_right (hwt α) (by linarith)) (mul_le_mul_of_nonneg_right (hwt α) he0.le)
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ 3 * sc.G ^ 2 := by push_cast; exact hN
  have hsum := w.approximate_linear_combination_bound Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
    (fun α => wt α • (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := m * sc.G) (B₀ := m * sc.G) (e₀ := m * sc.e)
    (e₁ := sc.e) (S := ((N + 1 : ℕ) : ℝ) * (m * sc.G + 2))
    (fun α _ => approximation_data_field_sieve_construction.mean_zero_smul (wt α) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (X α) (hX α)) happ (fun _ _ => le_rfl)
    (by nlinarith) (by nlinarith) (mul_pos (by linarith) he0) mem_map_witness he0 rfl
    (log_counting_bound_modular_polynomial_evaluation_bounds (by push_cast; linarith) hN' h_mul_le_mul_6 subgroup_index_finite mem_map_witness (by linarith) he0 he1 sc.scale_bound)
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h_matrix_eq_2 hsum.2) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← card_def_x]
    linarith
  · rintro P _ ⟨hn, hs⟩ E' h_k_exists_2
    simp only [one_smul] at hs
    calc dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => wt α • (J α).Y (X α)))
          (span_of_finset_pairwise Finset.univ fun α => wt α • w.parallel_set P sc.n a (E' α))
        ≤ dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => wt α • (J α).Y (X α)))
            (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P (wt α • (J α).Y (X α))) +
          dist (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P (wt α • (J α).Y (X α)))
            (span_of_finset_pairwise Finset.univ fun α => wt α • w.parallel_set P sc.n a (E' α)) := dist_triangle _ _ _
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ α, dist (w.A.field_map P (wt α • (J α).Y (X α))) (wt α • w.parallel_set P sc.n a (E' α)) :=
          add_le_add hs (dist_weighted_avg_le_sum_dist _ _ _)
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ _α : is_norm_on_R2 κ m, (m : ℝ) * (sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T) := by
          gcongr with α
          rw [operator_smul_commutes, normed_smul_metric_space.dist_smul_nnreal]
          exact mul_le_mul (hwt α) (hn α (Finset.mem_univ _) (E' α) (h_k_exists_2 α)) dist_nonneg (by linarith)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← card_def_x]
          push_cast
          ring

theorem coefficient_extraction_eq {κ m M : ℕ} [NeZero M] (b : ℤ) (Z : is_norm_on_R2 κ m → ZMod M) (k : Fin κ) (i : Fin (m + 1)) :
    binomial_power_matrix (b : ZMod M) (fun l => Z (k, l)) i = zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => M) b Z (k, i) := by
  classical
  simp only [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct, zmod_polynomial_update]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (m + 1) => i < l)]
  have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => ¬ i < l),
      ((l : ℕ).choose i : ZMod M) * (b : ZMod M) ^ ((l : ℕ) - i) * Z (k, l) = Z (k, i) := by
    rw [Finset.sum_eq_single_of_mem i (by simp)]
    · simp
    · intro l hl kernel_nonzero_2
      have hli : (l : ℕ) < i := by
        have := (Finset.mem_filter.mp hl).2
        have : l < i := lt_of_le_of_ne (not_lt.mp this) kernel_nonzero_2
        exact this
      simp [Nat.choose_eq_zero_of_lt hli]
  rw [h2, add_comm]
  congr 1
  push_cast
  simp

theorem nat_sub_smul_cast_eq {m : ℕ} (i : Fin (m + 1)) (a : ℕ → ℝ → ℝ≥0) :
    ((m : ℕ) - (i : ℕ)) • a = ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • a := by
  funext j μ
  simp [nsmul_eq_mul]

variable {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

theorem exists_small_set_containing_evals {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    {E' : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ n)} (h_k_exists_2 : uniform_random_variable fun o α => E' α o) :
    ∃ 𝒦 : Set (w.core P).W'.M.F, convex_hull_like_set 𝒦 ∧ (∀ α, mollifier_function_construction (w.sys P h7) n a (E' α) ∈ 𝒦) ∧
      ∀ y ∈ 𝒦, is_nonpositive_on_special_set y :=
  exists_normed_set_containing_family (independent_implies h_k_exists_2) fun α =>
    ⟨(Cone.cone_construction_is_cone (w.sys P h7) ha).apply_satisfies _ (fiberwise_independent h_k_exists_2 α),
      (Cone.cone_construction_is_cone (w.sys P h7) ha).eqv.span_implies (fiberwise_independent h_k_exists_2 α)⟩

theorem weighted_sum_eq_coefficient_decomposition {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (b : ℤ)
    (E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ n))
    (h_k_exists_2 : uniform_random_variable fun o α => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α)
    {𝒦 : Set (w.core P).W'.M.F} (hK : convex_hull_like_set 𝒦)
    (hmem : ∀ α, mollifier_function_construction (w.sys P h7) n a
      (fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) ∈ 𝒦) :
    (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
      cone_family_by_option_int (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b)) =
    span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • mollifier_function_construction (w.sys P h7) n a
      (fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) := by
  have log_height_bound : ∀ (k : Fin κ) (i : Fin (m + 1)),
      mollifier_function_construction (w.sys P h7) n (((m : ℕ) - (i : ℕ)) • a) (fun o => binomial_power_matrix (b : ZMod ((P : ℕ) ^ n))
        (fun l => E (k, l) o) i) =
      ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • mollifier_function_construction (w.sys P h7) n a
        (fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
    intro k i
    have boolean_component_weight : (fun o => binomial_power_matrix (b : ZMod ((P : ℕ) ^ n)) (fun l => E (k, l) o) i) =
        fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i) := by
      funext o; exact coefficient_extraction_eq b (fun β => E β o) k i
    rw [boolean_component_weight, nat_sub_smul_cast_eq i a]
    exact Cone.cone_construction_smul (w.sys P h7) ha _ ((indep_pi_iff.1 h_k_exists_2).1 (k, i))
  calc (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
      cone_family_by_option_int (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b))
      = span_of_finset_pairwise Finset.univ fun k : Fin κ => span_of_finset_pairwise Finset.univ fun i : Fin (m + 1) =>
          ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • mollifier_function_construction (w.sys P h7) n a
            (fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
        refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
        simp only [cone_family_by_option_int, cone_with_integer_shift, Cone.cone_module_from_family]
        exact finset_sum_congr_modular_pair_constructions fun i _ => log_height_bound k i
    _ = _ := by
        have H_product_rule := hK.finset_sum_fubini (σ := Fin κ) (τ := Fin (m + 1))
          (w := fun q : Fin κ × Fin (m + 1) => ((m : ℝ≥0) - ((q.2 : ℕ) : ℝ≥0)) • mollifier_function_construction (w.sys P h7) n a
            (fun o => zmod_polynomial_update (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) q))
          (fun q => hK.smul _ _ (hmem q))
        exact H_product_rule.symm

theorem reversed_index_weighted_sum_decomposition {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ n))
    (trunc_error_bound : ∀ α, uniform_random_variable (E α)) {𝒦 : Set (w.core P).W'.M.F} (hK : convex_hull_like_set 𝒦)
    (hmem : ∀ α : is_norm_on_R2 κ m, mollifier_function_construction (w.sys P h7) n a (E (α.1, Fin.rev α.2)) ∈ 𝒦) :
    (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
      cone_family_by_option_int (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none) =
    span_of_finset_pairwise Finset.univ fun α : is_norm_on_R2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
      mollifier_function_construction (w.sys P h7) n a (E (α.1, Fin.rev α.2)) := by
  classical
  set u : is_norm_on_R2 κ m → (w.core P).W'.M.F := fun α => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
    mollifier_function_construction (w.sys P h7) n a (E (α.1, Fin.rev α.2)) with h_u_exists_2
  have hu : ∀ α, u α ∈ 𝒦 := fun α => hK.smul _ _ (hmem α)
  have log_height_bound : ∀ (k : Fin κ) (i : Fin (m + 1)),
      mollifier_function_construction (w.sys P h7) n (((m : ℕ) - ((Fin.rev i : Fin (m + 1)) : ℕ)) • a) (fun o => E (k, i) o) =
        u (k, Fin.rev i) := by
    intro k i
    simp only [h_u_exists_2, Fin.rev_rev]
    rw [nat_sub_smul_cast_eq (Fin.rev i) a]
    exact Cone.cone_construction_smul (w.sys P h7) ha _ (trunc_error_bound (k, i))
  set e : Fin κ × Fin (m + 1) → is_norm_on_R2 κ m := fun q => (q.1, Fin.rev q.2) with e_def
  have he : ∀ x ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))), ∀ y ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))),
      e x = e y → x = y := by
    intro x _ y _ h
    simp only [e_def, Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.1 h.2
  have h_zero_locus_prop : (Finset.univ : Finset (Fin κ × Fin (m + 1))).image e = Finset.univ :=
    Finset.image_univ_of_surjective fun q => ⟨(q.1, Fin.rev q.2), by simp [e_def]⟩
  calc (span_of_finset_pairwise Finset.univ fun k : Fin κ =>
      cone_family_by_option_int (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none)
      = span_of_finset_pairwise Finset.univ fun k : Fin κ => span_of_finset_pairwise Finset.univ fun i : Fin (m + 1) => u (k, Fin.rev i) := by
        refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
        simp only [cone_family_by_option_int, cone_reversed_coefficients, Cone.cone_module_from_family, Function.comp]
        exact finset_sum_congr_modular_pair_constructions fun i _ => log_height_bound k i
    _ = span_of_finset_pairwise Finset.univ fun q : Fin κ × Fin (m + 1) => u (e q) :=
        (hK.finset_sum_fubini (σ := Fin κ) (τ := Fin (m + 1)) (w := fun q => u (e q)) fun q => hu _).symm
    _ = span_of_finset_pairwise ((Finset.univ : Finset (Fin κ × Fin (m + 1))).image e) u :=
        injective_reindex_sum hK u hu e Finset.univ he
    _ = span_of_finset_pairwise Finset.univ u := by rw [h_zero_locus_prop]

end spectral_character_approximation.modular_polynomial_evaluation_bounds
