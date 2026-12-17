module
public import Proofs.field_sieve_construction
public import Proofs.galois_approximation
public import Proofs.density_parameter_bound
public import Proofs.covering_contraction
public import Proofs.foldr_distance_concentration
public import Proofs.product_support_restriction
public import Proofs.rational_expression_bounds
public import Proofs.field_sieve_approximation_2
public import Proofs.submodule_measure_validity
public import Proofs.galois_valuation_combining

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

private theorem rational_approximation_base_case_good_reduction_element_construction {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.approximation_sequence (0 : w.W.M.F) R B e := by
  have hr : step_function_threshold_probabilistic_independence_bounds (0 : w.W.M.F) 0 := ⟨(zero_approximation one_pos).2.1, (zero_approximation one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).is_rat_of, (Ext.IsRat.is_rat_of (submodule_measure_validity.zero_is_valid_vertex _) hr).mono ?_ ?_, ?_⟩
  · simp [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]; linarith
  · rw [submodule_measure_validity.functional_zero]; linarith
  · have top_val_eq : entropy_decomposition_determinant.top_val (w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact w.W.mass
    rw [symmetry_extension.dist_eq_abs_val top_val_eq, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, abs_zero];   exact he

private theorem span_empty_finset_vanishes {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (u : σ → X) :
    span_of_finset_pairwise (∅ : Finset σ) u = 0 := by
  unfold span_of_finset_pairwise
  simp

private theorem vanishing_sum_when_coefficients_zero {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (n : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable fun ω α => E α ω) (ha0 : ∀ α, a α = 0) :
    (span_of_finset_pairwise Finset.univ fun α => w.omega_is_good.parallel_set P n (a α) (E α)) = 0 := by
  rw [← w.sum_extension_by_zero_padding P n a ha E hE (∅ : Finset σ) id (fun i hi => absurd hi (Finset.notMem_empty i))
    fun α _ => ha0 α]
  exact span_empty_finset_vanishes _

private theorem good_reduction_element_zero_coefficients {ν : Type} [Fintype ν] [DecidableEq ν] {sc : sieve_parameter_context}
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hs : ∀ i, decreasing_truncated_sequence_prop sc.n (a i)) (ha : ∀ i, a i = 0)
    (V : ν → product_finite_type → 𝓞 L) : w.good_reduction_element sc a V 0 := by
  classical
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  refine ⟨step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, rational_approximation_base_case_good_reduction_element_construction w (by linarith) (by linarith) sc.chain_edge_lengths_positive.le, ?_⟩
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.zero_of_all (ω := sc.ω) fun P _ => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  have hb := vanishing_sum_when_coefficients_zero w P sc.n a hs E (by convert hE.1) ha
  rw [w.projection_preserves_zero]
  calc dist (0 : (w.A.res P).M.F) _ = dist (0 : (w.A.res P).M.F) 0 := by congr 1
    _ = 0 := dist_self _
    _ ≤ sc.e := sc.chain_edge_lengths_positive.le

private theorem foldr_filter_bool_eq {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (l : List σ)
    (u : σ → X) (q : σ → Bool) (hu : ∀ i ∈ l, q i = false → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = ((l.filter q).map u).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih' := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
    cases hq : q i
    · simp [List.filter_cons, hq, hu i List.mem_cons_self hq, ih']
    · simp [List.filter_cons, hq, ih']

private theorem foldr_dist_triangle_ineq {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} (l : List σ)
    (u v : σ → X) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

private theorem filter_sum_eq_conditional_sum {σ : Type} (l : List σ) (q : σ → Bool) (g : σ → ℝ) :
    ((l.filter q).map g).sum = (l.map fun i => if q i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases hq : q i <;> simp [List.filter_cons, hq, ih]

private theorem filter_length_eq_card {σ : Type} [DecidableEq σ] (s : Finset σ) (q : σ → Bool) :
    (s.toList.filter q).length = (s.filter fun i => q i).card := by
  have hnd := (Finset.nodup_toList s).filter q
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem sum_affine_transform {σ : Type} (l : List σ) (g : σ → ℝ) (c d : ℝ) :
    (l.map fun i => g i * c + d).sum = (l.map g).sum * c + l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring


open Classical in
def truncated_sum_operator {sc' : sieve_parameter_context} {ν : Type} {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc' i.1.2 (reindexed_Q i.1.1) (a i.1)) (γ : ν) (X : product_finite_type → vec_mod_q w.D (reindexed_Q γ)) : w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun τ' => if h : (γ, τ') ∈ restrict_theta_to_j then (J ⟨(γ, τ'), h⟩).Y X else 0

set_option maxHeartbeats 800000 in
theorem truncation_approximation_bound_field_sieve_construction {sc sc' : sieve_parameter_context} (hω : w.tendsto_to_zero_transverse_tendsto sc.ω) {ν : Type} [Fintype ν] [DecidableEq ν]
    {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (restrict_theta_to_j : Finset (ν × (L ≃ₐ[ℚ] L)))
    (ha0 : ∀ i ∉ restrict_theta_to_j, a i = 0) (hs : ∀ i, decreasing_truncated_sequence_prop sc.n (a i))
    (J : ∀ i : restrict_theta_to_j, w.field_sieve_data sc' i.1.2 (reindexed_Q i.1.1) (a i.1)) (log_deriv_eq_one : sc'.ω = sc.ω) (hn : sc'.n = sc.n)
    (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hε : restrict_theta_to_j.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * restrict_theta_to_j.card * sc'.e ≤ sc.e) (const_fn_bound : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (restrict_theta_to_j.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.supported_by_K_only * (restrict_theta_to_j.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G)
    (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (hX : ∀ γ, uniform_random_variable (X γ)) :
    w.good_reduction_element sc a (fun γ => w.twisted_module_map 1 (X γ)) (span_of_finset_pairwise Finset.univ fun γ => w.truncated_sum_operator restrict_theta_to_j J γ (X γ))  := by
  classical
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h_fourth_component_10, n1_bound, h_transfer_4, hT', h_iterate_le, he'0, h_e_prime, tau_nonneg_3, tau_inr_one, h_lambda_nonneg_2⟩ := sc'
  simp only at log_deriv_eq_one hn hτ hε he const_fn_bound hG
  subst log_deriv_eq_one hn hτ
  obtain ⟨N, card_def_x⟩ : ∃ N, N = restrict_theta_to_j.card := ⟨_, rfl⟩
  rw [← card_def_x] at hε he hN hG
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have he1 := sc.linear_log_cubic_bound
  have hΛ := sc.scale_bound
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have one_le_pow_bound : (1 : ℝ) ≤ G' := by linarith
  have h_e_le_one : e' ≤ 1 := h_e_prime.trans (by rw [div_le_one (by linarith)]; linarith)
  let y : ν → (L ≃ₐ[ℚ] L) → w.W.M.F := fun γ τ' =>
    if h : (γ, τ') ∈ restrict_theta_to_j then (J ⟨(γ, τ'), h⟩).Y (X γ) else 0
  let approximation_step_frobenius_approximation_convergence : ν → List (L ≃ₐ[ℚ] L) := fun γ =>
    (Finset.univ : Finset (L ≃ₐ[ℚ] L)).toList.filter fun τ' => decide ((γ, τ') ∈ restrict_theta_to_j)
  let nm : List ν := (Finset.univ : Finset ν).toList.filter fun γ => decide (∃ τ', (γ, τ') ∈ restrict_theta_to_j)
  let truncated_sum_map : ν → w.W.M.F := fun γ => w.truncated_sum_operator restrict_theta_to_j J γ (X γ)
  have restrict_theta : ∀ γ τ', τ' ∈ approximation_step_frobenius_approximation_convergence γ → (γ, τ') ∈ restrict_theta_to_j := fun γ τ' h => by simpa [approximation_step_frobenius_approximation_convergence] using h
  have h_empty_when_unrestricted : ∀ γ, (¬ ∃ τ', (γ, τ') ∈ restrict_theta_to_j) → approximation_step_frobenius_approximation_convergence γ = [] := fun γ hγ =>
    List.filter_eq_nil_iff.2 fun τ' _ h => hγ ⟨τ', by simpa using h⟩
  have hxy : ∀ γ, truncated_sum_map γ = span_of_finset_pairwise Finset.univ (y γ) := by
    intro γ
    show w.truncated_sum_operator restrict_theta_to_j J γ (X γ) = _
    unfold main_construction_data_additive_combinatorics_sieve.truncated_sum_operator
    congr 1
    funext τ'
    simp only [y]
  have opaque_X_property_from_group_data : ∀ γ, truncated_sum_map γ = ((approximation_step_frobenius_approximation_convergence γ).map (y γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    rw [hxy γ]
    show ((Finset.univ.toList.map (y γ)).foldr (· ⊞₂ ·) 0) = _
    exact foldr_filter_bool_eq _ _ _ fun τ' _ h => dif_neg (by simpa using h)
  have hout : (span_of_finset_pairwise Finset.univ fun γ => w.truncated_sum_operator restrict_theta_to_j J γ (X γ)) = (nm.map truncated_sum_map).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map truncated_sum_map).foldr (· ⊞₂ ·) 0) = _
    exact foldr_filter_bool_eq _ _ _ fun γ _ hγ => by
      rw [opaque_X_property_from_group_data γ, h_empty_when_unrestricted γ (by simpa using hγ)]; rfl
  have h_sieve_weight_2 : ∀ γ, (truncated_sum_map γ).step_mean = 0 := fun γ => by
    rw [hxy γ]
    refine w.sum_vanishes _ _ fun τ' _ => ?_
    by_cases h : (γ, τ') ∈ restrict_theta_to_j
    · simp only [y, dif_pos h]; exact ((J _).apply_satisfies _ (hX γ)).step_mean
    · simp only [y, dif_neg h]; exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  have h_step_mean_zero_15 : (span_of_finset_pairwise Finset.univ fun γ => w.truncated_sum_operator restrict_theta_to_j J γ (X γ)).step_mean = 0 :=
    w.sum_vanishes _ _ fun γ _ => h_sieve_weight_2 γ
  rcases Nat.eq_zero_or_pos N with valuation_bound_submodule_2 | hN1
  · have w_mem : restrict_theta_to_j = ∅ := Finset.card_eq_zero.1 (card_def_x ▸ valuation_bound_submodule_2)
    have hnm : nm = [] := List.filter_eq_nil_iff.2 fun γ _ h => by
      obtain ⟨τ', hτ'⟩ := of_decide_eq_true h
      simp [w_mem] at hτ'
    rw [hout, hnm]
    exact good_reduction_element_zero_coefficients w a hs (fun α => ha0 α (by simp [w_mem])) _
  have term_cyqaoq : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have n_pos : (0 : ℝ) < N := by linarith
  obtain ⟨obtain_result_9, obtained_component, h_nonvanishing, h_fourth_component_12, h_last_component_41⟩ :=
    concentration_distance_and_product_bounds.log_substituted_bounds_by_Lambda moller_column_decomposition hdc term_cyqaoq hT h_ideal_gen_prop hep he1 hΛ one_le_pow_bound he'0 h_e_le_one const_fn_bound hN hG
  have almost_every : ∀ γ, (approximation_step_frobenius_approximation_convergence γ).length ≤ N := by
    intro γ
    rw [filter_length_eq_card, card_def_x]
    refine Finset.card_le_card_of_injOn (fun τ' => (γ, τ')) ?_ ?_
    · intro τ' hτ'; simpa using hτ'
    · intro a _ b _ h; exact (Prod.mk.inj h).2
  have hnm : nm.length ≤ N := by
    rw [filter_length_eq_card, card_def_x]
    calc _ ≤ (restrict_theta_to_j.image Prod.fst).card := Finset.card_le_card (by
          intro γ hγ
          obtain ⟨τ', h⟩ := of_decide_eq_true (Finset.mem_filter.1 hγ).2
          exact Finset.mem_image.2 ⟨(γ, τ'), h, rfl⟩)
      _ ≤ restrict_theta_to_j.card := Finset.card_image_le
  have hsum : (nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).length : ℝ)).sum ≤ N := by
    rw [filter_sum_eq_conditional_sum, Finset.sum_map_toList]
    calc _ ≤ ∑ γ, ((approximation_step_frobenius_approximation_convergence γ).length : ℝ) := Finset.sum_le_sum fun γ _ => by
          split_ifs <;> first | exact le_rfl | positivity
      _ = ∑ γ, ∑ τ' : L ≃ₐ[ℚ] L, (if (γ, τ') ∈ restrict_theta_to_j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [filter_length_eq_card, Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun τ' _ => ?_
          by_cases h : (γ, τ') ∈ restrict_theta_to_j <;> simp [h]
      _ = ∑ i : ν × (L ≃ₐ[ℚ] L), (if i ∈ restrict_theta_to_j then (1 : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]
      _ = N := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, card_def_x]
  have h_length_bound_3 : (nm.length : ℝ) ≤ N := by exact_mod_cast hnm
  have hinner : ∀ γ, w.approximation_sequence (truncated_sum_map γ) (2 * (N * (G' + 2)))
      (N * G' + w.supported_by_K_only * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
      ((approximation_step_frobenius_approximation_convergence γ).length * e' + 20 * N * (e' / N)) ∧
      sc.ω.weight_exception_sum_bound (sc.e / (4 * N)) fun P => dist (w.residual_map P (truncated_sum_map γ))
        (((approximation_step_frobenius_approximation_convergence γ).map fun τ' => w.residual_map P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
          2 * ((approximation_step_frobenius_approximation_convergence γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N) := by
    intro γ
    obtain ⟨h1, h2⟩ := concentration_distance_and_product_bounds.concentration_and_distance_bound w (approximation_step_frobenius_approximation_convergence γ) (almost_every γ) hN1 (y γ) (fun _ => e') sc.ω hω
      (R₀ := G') (B₀ := G') (e₀ := e' / N) (e₁ := sc.e / (4 * N)) (S := N * (G' + 2))
      (fun τ' h => by simp only [y, dif_pos (restrict_theta γ τ' h)]; exact ((J _).apply_satisfies _ (hX γ)).step_mean)
      (fun τ' h => by simp only [y, dif_pos (restrict_theta γ τ' h)]; exact (J _).approx _ (hX γ))
      one_le_pow_bound (by linarith) (div_pos he'0 n_pos) (by rw [div_le_one n_pos]; linarith) (by positivity) rfl obtained_component
    have hs : ((approximation_step_frobenius_approximation_convergence γ).map fun _ => e').sum = (approximation_step_frobenius_approximation_convergence γ).length * e' := by simp
    rw [hs] at h1 h2
    rw [opaque_X_property_from_group_data γ]
    exact ⟨h1, h2⟩
  let f : ν → ℝ := fun γ => ((approximation_step_frobenius_approximation_convergence γ).length : ℝ) * e' + 20 * N * (e' / N)
  obtain ⟨h_is_open_2, finite_prod_swap⟩ := concentration_distance_and_product_bounds.concentration_and_distance_bound w nm hnm hN1 truncated_sum_map f sc.ω hω
    (R₀ := 2 * (N * (G' + 2)))
    (B₀ := N * G' + w.supported_by_K_only * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
    (e₀ := e') (e₁ := sc.e / 4) (S := N * (2 * (N * (G' + 2)) + 2))
    (fun γ _ => h_sieve_weight_2 γ) (fun γ _ => (hinner γ).1) (by nlinarith) obtain_result_9 he'0 h_e_le_one (by positivity) rfl h_nonvanishing
  have h_pow_le_pow_48 : 20 * (N : ℝ) * (e' / N) = 20 * e' := by field_simp
  have h_f_property_2 : (nm.map f).sum =
      (nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).length : ℝ)).sum * e' + nm.length * (20 * N * (e' / N)) :=
    sum_affine_transform nm _ e' _
  have submatrix_from_rows : (nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).length : ℝ)).sum * e' ≤ N * e' :=
    mul_le_mul_of_nonneg_right hsum he'0.le
  have mem_map_witness : (nm.length : ℝ) * e' ≤ N * e' := mul_le_mul_of_nonneg_right h_length_bound_3 he'0.le
  have hNe : 0 ≤ (N : ℝ) * e' := by positivity
  have hq : (nm.length : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 := by
    calc _ ≤ (N : ℝ) * (sc.e / (4 * N)) := mul_le_mul_of_nonneg_right h_length_bound_3 (by positivity)
      _ = sc.e / 4 := by field_simp
  refine ⟨h_step_mean_zero_15, ?_, ?_⟩
  · rw [hout]
    refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h_is_open_2 (by linarith) h_last_component_41 ?_
    rw [h_f_property_2, h_pow_le_pow_48]
    nlinarith
  have h_matrix_eq_2 := prime_weight_structure.weight_condition_finset_sum (ω := sc.ω) (Finset.univ : Finset restrict_theta_to_j) (fun _ => e')
    (fun i P => ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (fun o => lift_vec_to_O (w.basis_poly_term i.1.2) (X i.1.1 o)) →
        dist (w.residual_map P ((J i).Y (X i.1.1))) (w.omega_is_good.parallel_set P sc.n (a i.1) E) ≤ e')
    fun i _ => (J i).names (X i.1.1) (hX _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← card_def_x] at h_matrix_eq_2
  have h_weight_sum := prime_weight_structure.weight_condition_finset_sum (ω := sc.ω) nm.toFinset (fun _ => sc.e / (4 * N))
    (fun γ P => dist (w.residual_map P (truncated_sum_map γ)) (((approximation_step_frobenius_approximation_convergence γ).map fun τ' => w.residual_map P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
      2 * ((approximation_step_frobenius_approximation_convergence γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N))
    fun γ _ => (hinner γ).2
  simp only [Finset.sum_const, nsmul_eq_mul] at h_weight_sum
  have h_card_subtype_le : (nm.toFinset.card : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le nm) (by positivity)) hq
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω)
    (prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.and_complexity (ω := sc.ω) h_matrix_eq_2 h_weight_sum) finite_prod_swap) (by linarith) ?_
  rintro P _ ⟨⟨hn, hi⟩, hm⟩ E hE
  have fiberwise_indep : ∀ i, uniform_random_variable (E i) := fun i => additive_combinatorics_sieve.fiberwise_independent (by convert hE.1) i
  let c : ν → (L ≃ₐ[ℚ] L) → (w.A.res P).M.F := fun γ τ' =>
    if (γ, τ') ∈ restrict_theta_to_j then w.omega_is_good.parallel_set P sc.n (a (γ, τ')) (E (γ, τ')) else 0
  have hcin : ∀ γ, (span_of_finset_pairwise Finset.univ (c γ)) = ((approximation_step_frobenius_approximation_convergence γ).map (c γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    show ((Finset.univ.toList.map (c γ)).foldr (· ⊞₂ ·) 0) = _
    exact foldr_filter_bool_eq _ _ _ fun τ' _ h => if_neg (by simpa using h)
  have h_c_zero_outside : (span_of_finset_pairwise Finset.univ fun γ => ((approximation_step_frobenius_approximation_convergence γ).map (c γ)).foldr (· ⊞₂ ·) 0) =
      (nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map _).foldr (· ⊞₂ ·) 0) = _
    exact foldr_filter_bool_eq _ _ _ fun γ _ hγ => by rw [h_empty_when_unrestricted γ (by simpa using hγ)]; rfl
  have derivation_valuation_transfer_from_hypotheses := concentration_distance_and_product_bounds.product_expansion_with_support_restriction w P sc.n a hs E (by convert hE.1) restrict_theta_to_j ha0
  have hcone : (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P sc.n (a i) (E i)) =
      (nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    rw [← h_c_zero_outside, ← derivation_valuation_transfer_from_hypotheses]
    congr 1
    funext γ
    rw [← hcin γ]
    rfl
  rw [hout]
  suffices dist_bound_6 : dist (w.residual_map P ((nm.map truncated_sum_map).foldr (· ⊞₂ ·) 0))
      ((nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤ sc.e by
    calc _ = dist (w.residual_map P ((nm.map truncated_sum_map).foldr (· ⊞₂ ·) 0))
          ((nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) := by
          congr 1
      _ ≤ sc.e := dist_bound_6
  have h_theta_restrict : ∀ γ τ', ∀ hl : (γ, τ') ∈ restrict_theta_to_j,
      dist (w.residual_map P ((J ⟨(γ, τ'), hl⟩).Y (X γ))) (w.omega_is_good.parallel_set P sc.n (a (γ, τ')) (E (γ, τ'))) ≤ e' := by
    intro γ τ' hl
    refine hn ⟨(γ, τ'), hl⟩ (Finset.mem_univ _) (E (γ, τ')) ⟨fiberwise_indep (γ, τ'), ?_⟩
    have h1 := hE.2 γ τ'
    convert h1 using 4 with o
    exact congrArg (w.sieve_map_definition P sc.n) (w.galois_action_equivariance τ' (X γ) o)
  have log_height_bound : ∀ γ ∈ nm, ∀ τ' ∈ approximation_step_frobenius_approximation_convergence γ, dist (w.residual_map P (y γ τ')) (c γ τ') ≤ e' := by
    intro γ _ τ' hτ'
    have hl := restrict_theta γ τ' hτ'
    have hy : y γ τ' = (J ⟨(γ, τ'), hl⟩).Y (X γ) := dif_pos hl
    have hc : c γ τ' = w.omega_is_good.parallel_set P sc.n (a (γ, τ')) (E (γ, τ')) := if_pos hl
    rw [hy, hc]
    exact h_theta_restrict γ τ' hl
  have hB : dist ((nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).map fun τ' => w.residual_map P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).length : ℝ)).sum * e' + nm.length * 0 := by
    rw [← sum_affine_transform]
    refine (foldr_dist_triangle_ineq _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    refine (foldr_dist_triangle_ineq _ _ _).trans ?_
    calc ((approximation_step_frobenius_approximation_convergence γ).map fun τ' => dist (w.residual_map P (y γ τ')) (c γ τ')).sum ≤ ((approximation_step_frobenius_approximation_convergence γ).map fun _ => e').sum :=
          List.sum_le_sum fun τ' hτ' => log_height_bound γ hγ τ' hτ'
      _ = ((approximation_step_frobenius_approximation_convergence γ).length : ℝ) * e' + 0 := by simp
  have hA : dist ((nm.map fun γ => w.residual_map P (truncated_sum_map γ)).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).map fun τ' => w.residual_map P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N)) := by
    rw [← sum_affine_transform]
    refine (foldr_dist_triangle_ineq _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    have := hi γ (List.mem_toFinset.2 hγ)
    rw [h_pow_le_pow_48] at this
    linarith
  calc _ ≤ _ := dist_triangle4 _ ((nm.map fun γ => w.residual_map P (truncated_sum_map γ)).foldr (· ⊞₂ ·) 0)
        ((nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).map fun τ' => w.residual_map P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) _
    _ ≤ (2 * (nm.map f).sum + 20 * N * e' + sc.e / 4) +
        ((nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N))) +
        ((nm.map fun γ => ((approximation_step_frobenius_approximation_convergence γ).length : ℝ)).sum * e' + nm.length * 0) := add_le_add (add_le_add hm hA) hB
    _ ≤ sc.e := by
        rw [h_f_property_2, h_pow_le_pow_48]
        nlinarith

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
