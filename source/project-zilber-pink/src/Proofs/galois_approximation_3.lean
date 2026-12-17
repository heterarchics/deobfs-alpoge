module
public import Proofs.projection_module_properties
public import Proofs.field_sieve_construction
public import Proofs.covering_contraction_bounds
public import Proofs.combined_jacobian_sieve
public import Proofs.density_parameter_bound
public import Proofs.galois_valuation_product

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context}

private theorem mismatch_count_triangle_inequality {β γ : Type} (E : saturation_set → β) (f : γ → β) (V V' : saturation_set → γ) :
    probability_x (fun o => E o ≠ f (V' o)) ≤ probability_x (fun o => E o ≠ f (V o)) + probability_x (fun o => V o ≠ V' o) := by
  unfold probability_x
  calc e7_structure.real {o | E o ≠ f (V' o)} ≤ e7_structure.real ({o | E o ≠ f (V o)} ∪ {o | V o ≠ V' o}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro o ho
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc ho
        exact ho (by rw [hc.1, hc.2])
    _ ≤ e7_structure.real {o | E o ≠ f (V o)} + e7_structure.real {o | V o ≠ V' o} := measureReal_union_le _ _

open Classical in
private theorem main_construction_data_additive_combinatorics_sieve.mod_p_surjectivity_from_approximation {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n)} {V : ν → saturation_set → 𝓞 L} (h : w.evasion_condition_field_sieve_construction_2 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : proper_analytic_action_data (E i) :=
  additive_combinatorics_sieve.fiberwise_independent h.1 i

open Classical in
private theorem main_construction_data_additive_combinatorics_sieve.mod_p_surjectivity_galois_twist {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n)} {V : ν → saturation_set → 𝓞 L} (h : w.evasion_condition_field_sieve_construction_2 P n ε E V) (g : equiv_relabeling_as_monodromy_matrix) :
    proper_analytic_action_data fun o i => loc_action g⁻¹ (E i) o :=
  h.1.loc_action g⁻¹

theorem main_construction_data_additive_combinatorics_sieve.main_approximation_theorem_field_galois_approximation_3 {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → ν × (L ≃ₐ[ℚ] L)) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0)
    (ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α)) {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.approximation_structure_field_sieve_construction sc.ω (e i).2 (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.monotone_predicate_le sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, saturation_set → uniform_ball w.D (q i)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i ∈ s, proper_analytic_action_data (Z i)) (V : ν → saturation_set → 𝓞 L)
    (hV : ∀ i ∈ s, V (e i).1 = w.twisted_module_map 1 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10)
    (coroot_commutes_with_other_e : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (log_ratio_bound_2 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 50 * w.supported_by_K_only * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.good_reduction_element sc a V (span_of_finset_pairwise s fun i => (J i).Y (Z i)) := by
  rename_i h_frobenius_defect_eq _
  clear h_frobenius_defect_eq
  classical
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.degree_bound_under_map_over_morphism.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hc1 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have term_hjesdr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_pos_n : (0 : ℝ) < N := by linarith
  have h_g0_pos : (0 : ℝ) < G₀ := by linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have e_le_n_e : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le term_hjesdr
  have h_one_le_half_div : e₀ ≤ 1 := by linarith
  obtain ⟨S, h_s_def_3⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_s_def_3]; positivity
  have det_diophantine : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [h_s_def_3]
    linarith
  have h_iter_le : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [h_s_def_3]; positivity
  have l_pos : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, h_s_def_3]
    have h := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ G₀ + 2) (by positivity : (0 : ℝ) ≤ N)
    linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_mem_cast : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log h_pos_n hN'
        _ = sc.T := Real.log_exp _
    have reduction_coordinate_height_dichotomy : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h_iter_le
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) h_pos_n).ne' (div_pos h_g0_pos he₀).ne',
            Real.log_mul (by norm_num) h_pos_n.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨auxiliary_structure_hypotheses_transcendence_flatness_framework, hessian_def⟩ : ∃ auxiliary_structure_hypotheses_transcendence_flatness_framework : ℝ, auxiliary_structure_hypotheses_transcendence_flatness_framework = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hessian_def] at l_pos hL
  obtain ⟨rational_bounded_by, height_axiom⟩ : ∃ rational_bounded_by : ℝ, rational_bounded_by = N * G₀ + w.supported_by_K_only * N * S * auxiliary_structure_hypotheses_transcendence_flatness_framework := ⟨_, rfl⟩
  have sl_condition : S * auxiliary_structure_hypotheses_transcendence_flatness_framework ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul det_diophantine hL l_pos (by positivity)
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  have height_nonneg_2 : 0 ≤ rational_bounded_by := by
    rw [height_axiom]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ w.supported_by_K_only * (N : ℝ) * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework) := mul_nonneg (by positivity) (mul_nonneg hS0 l_pos)
    nlinarith
  have h_meet_step : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le term_hjesdr (by linarith)
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ N ^ 2 * sc.T * G₀ := by positivity
  have hA : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left h_meet_step (by positivity : (0 : ℝ) ≤ N * G₀)
    calc (N : ℝ) * G₀ = N * G₀ * 1 := by ring
      _ ≤ N * G₀ * (N * sc.T) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have hB : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ := le_trans (one_le_mul_of_one_le_of_one_le term_hjesdr hG₀) hA
  have c_le_x : N ^ 2 * sc.T * G₀ ≤ w.supported_by_K_only * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_left h_log_height_nonneg_3 hc1
  have h_continuous_on_3 : 50 * (w.supported_by_K_only * (N ^ 2 * sc.T * G₀)) ≤ sc.G := by
    have e : 50 * (w.supported_by_K_only * (N ^ 2 * sc.T * G₀)) = 50 * w.supported_by_K_only * (N : ℝ) ^ 2 * sc.T * G₀ := by ring
    rw [e]; exact hG
  have h_def_eq_2 : rational_bounded_by ≤ sc.G := by
    have h1 : w.supported_by_K_only * (N : ℝ) * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework) ≤ w.supported_by_K_only * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left sl_condition (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ w.supported_by_K_only * (N ^ 2 * sc.T * G₀) := hA.trans c_le_x
    have h5 : w.supported_by_K_only * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * (w.supported_by_K_only * (N ^ 2 * sc.T * G₀)) := by ring
    have reduction_coordinate_height_dichotomy : w.supported_by_K_only * N * S * auxiliary_structure_hypotheses_transcendence_flatness_framework = w.supported_by_K_only * N * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework) := by ring
    rw [height_axiom, reduction_coordinate_height_dichotomy]
    linarith
  have h_s_upper_bound : 2 * S ≤ sc.G := by linarith
  have h_product_lower_bound : (1 : ℝ) ≤ N * sc.T * G₀ := one_le_mul_of_one_le_of_one_le h_meet_step hG₀
  have hNX : (N : ℝ) ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left h_product_lower_bound (by positivity : (0 : ℝ) ≤ N)
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * (N * sc.T * G₀) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have three_n_le_gn : (N : ℝ) ≤ sc.G := by linarith
  have power_series_homogenized_eval : w.supported_by_K_only ≤ w.supported_by_K_only * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_right hc0 hB
  have d_hyp : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans h_ideal_gen_prop
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * rational_bounded_by) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.scale_bound
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_pow_le_one_3 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have gamma_fourteen_nonneg : (64 : ℝ) ≤ sc.G ^ 14 :=
      calc (64 : ℝ) ≤ 100 ^ 14 := by norm_num
        _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have h_scaled_bound_9 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) three_n_le_gn 3
    have h_s_le_sc_g : S ≤ sc.G := by linarith
    have h_mul_le_2 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_s_le_sc_g h_scaled_bound_9 (by positivity) (by linarith)
    have h_witness_62 : S * N ^ 3 * rational_bounded_by ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_mul_le_2 h_def_eq_2 height_nonneg_2 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * rational_bounded_by := mul_nonneg (mul_nonneg hS0 (by positivity)) height_nonneg_2
    have card_height_bound : (Fintype.card w.D : ℝ) * (S * N ^ 3 * rational_bounded_by) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul d_hyp h_witness_62 hX (by linarith)
    have hX' : 0 ≤ (Fintype.card w.D : ℝ) * (S * N ^ 3 * rational_bounded_by) := mul_nonneg (by positivity) hX
    have z_sub_x_ne_zero : (Fintype.card w.D : ℝ) * (S * N ^ 3 * rational_bounded_by) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 :=
      mul_le_mul card_height_bound h_pow_le_one_3 (by positivity) (by positivity)
    have gram_det_to_integrality : 0 ≤ sc.G ^ 6 := by positivity
    have h_size_bound := mul_le_mul_of_nonneg_right gamma_fourteen_nonneg gram_det_to_integrality
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * rational_bounded_by) * (8 * sc.e ^ 17) =
        64 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * rational_bounded_by) * sc.e ^ 17) := by ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 = sc.G ^ 6 := by ring
    have g_inverse_lipschitz : sc.G ^ 14 * sc.G ^ 6 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at z_sub_x_ne_zero
    rw [g_inverse_lipschitz] at h_size_bound
    linarith
  have h_lambda_nonneg_3 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.supported_by_K_only * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← hessian_def, ← height_axiom]; exact hΛ
  obtain ⟨lt_max_right, finite_prod_swap⟩ := w.approximate_linear_combination_bound s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J i).valid_implies_well_formed _ (one_point_weighted_sum_probabilistic_independence_bounds i hi)).step_mean) (fun i hi => (J i).approx _ (one_point_weighted_sum_probabilistic_independence_bounds i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_one_le_half_div (by positivity) h_s_def_3 h_lambda_nonneg_3
  simp only [one_smul] at lt_max_right finite_prod_swap
  rw [← hessian_def, ← height_axiom] at lt_max_right
  refine ⟨w.sum_vanishes s _ fun i hi => ((J i).valid_implies_well_formed _ (one_point_weighted_sum_probabilistic_independence_bounds i hi)).step_mean,
    main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w lt_max_right h_s_upper_bound h_def_eq_2 (by linarith), ?_⟩
  have h_matrix_eq_2 := prime_weight_structure.weight_condition_finset_sum (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (fun o => inv_apply_2 (w.ext_galois_basis (e i).2) (Z i o)) →
      dist (w.truncated_composition_in_kernel P ((J i).Y (Z i))) (w.omega_is_good.span_membership_set P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (one_point_weighted_sum_probabilistic_independence_bounds i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_matrix_eq_2
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have h_second_component_4 : (s.card : ℝ) * ε₀ ≤ N * ε₀ := mul_le_mul_of_nonneg_right hsN hε₀
  have h_log_cubed_eq_3 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by linarith
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) h_matrix_eq_2 finite_prod_swap) h_log_cubed_eq_3 ?_
  rintro P _ ⟨hn, hm⟩ E hE
  have fiberwise_indep := w.mod_p_surjectivity_from_approximation hE
  have hci := w.sum_extension_by_zero_padding P sc.n a ha E hE.1 s e he ha0
  have apply_extension : ∀ i ∈ s, probability_x (fun o => E (e i) o ≠ w.gamma_existence_2 P sc.n (inv_apply_2 (w.ext_galois_basis (e i).2) (Z i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e i).1 (e i).2
    rw [hV i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.gamma_existence_2 P sc.n) (w.galois_action_equivariance (e i).2 (Z i) o)
  calc dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise s fun i => (J i).Y (Z i))) (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i))
      = dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise s fun i => (J i).Y (Z i)))
          (span_of_finset_pairwise s fun i => w.omega_is_good.span_membership_set P sc.n (a (e i)) (E (e i))) :=
        congrArg (fun z => dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise s fun i => (J i).Y (Z i))) z) hci.symm
    _ ≤ dist (w.truncated_composition_in_kernel P (span_of_finset_pairwise s fun i => (J i).Y (Z i))) (span_of_finset_pairwise s fun i => w.truncated_composition_in_kernel P ((J i).Y (Z i))) +
          dist (span_of_finset_pairwise s fun i => w.truncated_composition_in_kernel P ((J i).Y (Z i)))
            (span_of_finset_pairwise s fun i => w.omega_is_good.span_membership_set P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.truncated_composition_in_kernel P ((J i).Y (Z i))) (w.omega_is_good.span_membership_set P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (dist_weighted_avg_le_sum_dist _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        exact hn i hi (E (e i)) ⟨fiberwise_indep (e i), apply_extension i hi⟩
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have orthogonal_bracket_yields_scalar : (s.card : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hsN he₀.le
        linarith

theorem main_construction_data_additive_combinatorics_sieve.good_reduction_element.g {ν : Type} [Fintype ν] [DecidableEq ν] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → saturation_set → 𝓞 L} {x : w.W.M.F} (h : w.good_reduction_element sc a V x) (hω : w.monotone_predicate_le sc.ω)
    (ha : ∀ i, decreasing_truncated_sequence_prop sc.n (a i)) (hV : ∀ α, Loc (V α)) (g : equiv_relabeling_as_monodromy_matrix) :
    w.good_reduction_element sc a (fun α => loc_action g (V α)) (g • x) := by
  rename_i h_frobenius_defect_eq
  clear h_frobenius_defect_eq
  classical
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, main_construction_data_additive_combinatorics_sieve.IsRat.g w hy g, ?_⟩, ?_⟩
  · rw [(group_action_preserves_components g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) hM le_rfl ?_
    intro P h_weighted_homog_sum hQ E hE
    have hP : P ∈ w.multiplicative_submultiplicative := hω h_weighted_homog_sum
    have fiberwise_indep : ∀ i, proper_analytic_action_data (E i) := w.mod_p_surjectivity_from_approximation hE
    set E' : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n) := fun i => loc_action g⁻¹ (E i) with term_pqkfpc
    have h_witt_in_filter : ∀ i, loc_action g (E' i) = E i := fun i => independent_family_measure.rename_involutive g (E i)
    have h_evasion_condition : w.evasion_condition_field_sieve_construction_2 P sc.n sc.τ E' V := by
      refine ⟨w.mod_p_surjectivity_galois_twist hE g, fun α τ' => ?_⟩
      have hloc : Loc (fun o => E' (α, τ') o ≠ w.gamma_existence_2 P sc.n (τ' • V α o)) :=
        (Loc.pair_height_add ((fiberwise_indep (α, τ')).1.loc_action g⁻¹) ((hV α).comp fun v : 𝓞 L => w.gamma_existence_2 P sc.n (τ' • v))).comp
          fun p => p.1 ≠ p.2
      rw [← prob_action_invariant g hloc]
      have e1 : loc_action g (fun o => E' (α, τ') o ≠ w.gamma_existence_2 P sc.n (τ' • V α o)) =
          fun o => loc_action g (E' (α, τ')) o ≠ w.gamma_existence_2 P sc.n (τ' • loc_action g (V α) o) := rfl
      rw [e1, h_witt_in_filter (α, τ')]
      exact hE.2 α τ'
    have h1 := hQ E' h_evasion_condition
    have hcone : ∀ i, w.omega_is_good.span_membership_set P sc.n (a i) (E i) = g • w.omega_is_good.span_membership_set P sc.n (a i) (E' i) := by
      intro i
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set]
      split_ifs with h7
      · rw [← (w.omega_is_good.core P).map_preserves_group_smul g,
          (additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.omega_is_good.sys P h7) (ha i)).eqv g (E' i) ((fiberwise_indep i).loc_action g⁻¹), h_witt_in_filter i]
      · exact (smul_zero_eq_zero_indexed_family_kernel_3 g).symm
    have height_product_bound_height_invariance_and_dependence : (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i)) =
        g • span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E' i) := by
      rw [smul_finite_sum]; simp only [hcone]
    rw [w.projection_is_module_homogeneous hP g x]
    calc dist (g • w.truncated_composition_in_kernel P x) (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i))
        = dist (g • w.truncated_composition_in_kernel P x) (g • span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E' i)) :=
          congrArg (fun z => dist (g • w.truncated_composition_in_kernel P x) z) height_product_bound_height_invariance_and_dependence
      _ = dist (w.truncated_composition_in_kernel P x) (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E' i)) :=
          _root_.dist_smul g _ _
      _ ≤ sc.e := h1

theorem main_construction_data_additive_combinatorics_sieve.good_reduction_element.limit_is_lipschitz {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {V V' : ν → saturation_set → 𝓞 L} {x x' : w.W.M.F}
    (h : w.good_reduction_element sc a V x) (h' : w.good_reduction_element sc a V' x') (hω : w.monotone_predicate_le sc.ω) (hc : w.supported_by_K_only ≤ sc.T)
    (h_exp_v_ge_one : ∀ α, probability_x (fun o => V α o ≠ V' α o) ≤ sc.τ / 2)
    (exists_good_approximation : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n), w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E V) :
    dist x x' ≤ 20 * sc.e := by
  rename_i h_frobenius_defect_eq
  clear h_frobenius_defect_eq
  classical
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.tau_positive
  have he := sc.chain_edge_lengths_positive
  have key : sc.ω.weight_exception_sum_bound (1 / 10 + 1 / 10) fun P => dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P x') ≤ 2 * sc.e := by
    refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, trunc_error_bound_2, h_proper_analytic_20⟩ := exists_good_approximation P hP
    have h1 := hx E ⟨trunc_error_bound_2, fun α τ' => (h_proper_analytic_20 α τ').trans (by linarith)⟩
    have h2 := hx' E ⟨trunc_error_bound_2, fun α τ' =>
      (mismatch_count_triangle_inequality (E (α, τ')) (fun v => w.gamma_existence_2 P sc.n (τ' • v)) (V α) (V' α)).trans
        (by linarith [h_proper_analytic_20 α τ', h_exp_v_ge_one α])⟩
    calc dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P x')
        ≤ dist (w.truncated_composition_in_kernel P x) (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i)) +
            dist (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i)) (w.truncated_composition_in_kernel P x') :=
          dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 ((dist_comm _ _).trans_le h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.sc_T_lower_bound; have := sc.t_upper_bound; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.dist_bound_via_covering hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω hω key
    (by have := sc_ratio_lt_four_fifths w sc hc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
