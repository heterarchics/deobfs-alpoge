module
public import Proofs.spectral_frame_parameters
public import Proofs.rational_approximation_projection
public import Proofs.additive_comb_sieve
public import Proofs.weighted_prime_exception_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_metric_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem product_metric_dist_bound_crt_reconstruction_and_entropy {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem exists_lift_to_prime_power (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := v_mod_p_reduction (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := by positivity
  have h_find_spec : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 (sc.scaled_component_has P hP).2 _
  have height_product_bound_height_invariance_and_dependence := J.hat
  have hτ := sc.tau_positive_2
  rw [div_le_iff₀ hq]
  nlinarith

theorem dist_bound_for_most_primes (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) {R B e₁ τ₁ ε₁ : ℝ} (K : w.approximation_structure_field_sieve_construction sc.ω q sc.n a R B e₁ τ₁ ε₁)
    {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) (hτ : sc.τ ≤ τ₁) :
    sc.ω.weight_exception_sum_bound (sc.e + ε₁) fun P =>
      dist (w.A.field_map P (J.Y X)) (w.A.field_map P (K.Y X)) ≤ sc.e + e₁ := by
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (J.names X hX) (K.names X hX)) le_rfl ?_
  rintro P hP ⟨h1, h2⟩
  obtain ⟨E, hE⟩ := exists_lift_to_prime_power w J hX hP
  calc dist (w.A.field_map P (J.Y X)) (w.A.field_map P (K.Y X))
      ≤ dist (w.A.field_map P (J.Y X)) (w.parallel_set P sc.n a E) + dist (w.A.field_map P (K.Y X)) (w.parallel_set P sc.n a E) :=
        dist_triangle_right _ _ _
    _ ≤ sc.e + e₁ := add_le_add (h1 E hE) (h2 E (hE.mono hτ))

theorem scaled_ratio_bound {G e e₁ B Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100)
    (hB : B ≤ G) (he : e ≤ e₁ ^ 2) (hΛ : (G / e) ^ 20 ≤ Λ) :
    (G + B + 2000 * (G + 2) * (2 * (G + 2) / e)) / (e₁ ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 10 := by
  set M := G / e with matrix_def_proof
  have hM : 10 ^ 4 ≤ M := by rw [matrix_def_proof, le_div_iff₀ he0]; nlinarith
  have h_comap_aeval : G = M * e := by rw [matrix_def_proof, div_mul_cancel₀ _ he0.ne']
  have pow_10_le_m_17 : (10 : ℝ) ^ 8 ≤ M ^ 17 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 17))
  have omega1_relation : 0 ≤ M := by linarith
  have key : 64 * 10 ^ 5 * G ^ 3 ≤ e ^ 2 * Λ := by
    have h1 : 64 * 10 ^ 5 * G ^ 3 = (M ^ 3 * e ^ 2) * (64 * 10 ^ 5 * e) := by rw [h_comap_aeval]; ring
    have h2 : (M ^ 3 * e ^ 2) * (64 * 10 ^ 5 * e) ≤ (M ^ 3 * e ^ 2) * M ^ 17 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 3 * e ^ 2) * M ^ 17 = e ^ 2 * M ^ 20 := by ring
    have h4 : e ^ 2 * M ^ 20 ≤ e ^ 2 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hG' : 0 < G + 2 := by linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_e1_nonneg : 0 < e₁ ^ 2 := lt_of_lt_of_le he0 he
  have h_poly_ineq_5 : (G + 2) ^ 3 ≤ 8 * G ^ 3 := by nlinarith [sq_nonneg G, sq_nonneg (G + 2)]
  have hden : 8 * 10 ^ 5 * (G + 2) ^ 3 ≤ e * (e₁ ^ 2 * Λ) := by
    have : e * e ≤ e * e₁ ^ 2 := mul_le_mul_of_nonneg_left he he0.le
    nlinarith
  have hq : (G + 2) ^ 2 ≤ (G + 2) ^ 2 / e := le_div_self (by positivity) he0 (by linarith)
  have hnum : G + B + 2000 * (G + 2) * (2 * (G + 2) / e) ≤ 10 ^ 4 * ((G + 2) ^ 2 / e) := by
    have h1 : 2000 * (G + 2) * (2 * (G + 2) / e) = 4000 * ((G + 2) ^ 2 / e) := by ring
    nlinarith
  have hpos : 0 < e₁ ^ 2 / (8 * (G + 2)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 10 ^ 4 * ((G + 2) ^ 2 / e) ≤ 1 / 10 * (e₁ ^ 2 / (8 * (G + 2)) * Λ) := by
    have hL : 10 ^ 4 * ((G + 2) ^ 2 / e) = 8 * 10 ^ 5 * (G + 2) ^ 3 / (80 * (G + 2) * e) := by
      first | (field_simp; ring) | field_simp
    have h_size_bound_5 : 1 / 10 * (e₁ ^ 2 / (8 * (G + 2)) * Λ) = e * (e₁ ^ 2 * Λ) / (80 * (G + 2) * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, h_size_bound_5]
    exact div_le_div_of_nonneg_right hden (by positivity)
  linarith

theorem dist_bound_six_e1 (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) {R B e₁ τ₁ ε₁ : ℝ} (K : w.approximation_structure_field_sieve_construction sc.ω q sc.n a R B e₁ τ₁ ε₁)
    {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) (hτ : sc.τ ≤ τ₁) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he₁ : 0 < e₁) (he : sc.e ≤ e₁ ^ 2) (h_e1_le_one : e₁ ≤ 1 / 10) (hε₁ : ε₁ ≤ 1 / 4) :
    dist (J.Y X) (K.Y X) ≤ 6 * e₁ := by
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have hG : 100 ≤ sc.G := hT.trans sc.t_upper_bound
  have he1 : sc.e ≤ 1 / 100 :=
    sc.linear_log_cubic_bound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hK : 0 < e₁ ^ 2 / (8 * (sc.G + 2)) := by positivity
  have h_log_cubed_eq_2 := scaled_ratio_bound hG he0 he1 hB he sc.scale_bound
  have hε : sc.e + ε₁ + (sc.G + B + 2000 * (sc.G + 2) * (2 * (sc.G + 2) / sc.e)) /
      (e₁ ^ 2 / (8 * (sc.G + 2)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.dist_bound_via_covering (J.approx X hX) (K.approx X hX) he0 (by linarith) (by linarith) hK sc.ω
    (dist_bound_for_most_primes w J K hX hτ) hε
  have hsq : Real.sqrt (8 * (sc.G + 2) * (e₁ ^ 2 / (8 * (sc.G + 2)))) = e₁ := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (sc.G + 2) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he₁.le
  rw [hsq] at hd
  have : e₁ ^ 2 ≤ e₁ / 10 := by nlinarith
  linarith

end spectral_character_approximation.product_metric_distance_bounds
