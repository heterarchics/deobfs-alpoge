import Proofs.diophantine_approximation_estimates

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz inv_sq scaled_lambda ratio_mod_p eventually_iff_forall_good bound_by_million)
open bounded_height_framework_2.E.lattice_approximation_construction (lifted_structure_exists existence_dense_combinatorial_family)

namespace power_sqrt_inequalities

theorem bounded_by_m_plus_one {J t : ℝ} {n k : ℕ} (left_kernel_of_one_minus_eps : 1 ≤ J) (hk : k ≤ n) (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg left_kernel_of_one_minus_eps]) hk) (by norm_num)).trans h

theorem sqrt_4x_le_x_over_tau_plus_tau {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem elementary_log_bound {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * inverse_fifth_root t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * inverse_fifth_root t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold inverse_fifth_root; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem admissible_D_bound {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [sqrt_4x_le_x_over_tau_plus_tau ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end power_sqrt_inequalities

open power_sqrt_inequalities in
theorem main_sieve_conclusion_main_result_estimates (sizes : inductive_fibre_approximation_main_result_estimates_2) {A : adelic_structure} (d : entropy_structure A) (h : d.good_curve_structure 2000) (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n η Λ → Prop}
    (construct_jacket_instance : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 → (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n η Λ, (𝒥.variance_and_distance_property ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S : dense_embedding_data (p := p) (A.res p) n l η,
        lattice_approximation_construction.lifted_structure_exists S ∧ ∀ (j : Fin n) E, proper_analytic_action_data E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.map_2 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t) (left_kernel_of_one_minus_eps : t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J)
    (not_indep_x : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : schanuel_constants_2.house_bound_automorphism d Q n 10 2 (exponent_bound_formula_main_result_estimates n) (exponent_bound_formula_main_result_estimates n * 530) J t := by
  have hb : 1 ≤ exponent_bound_formula_main_result_estimates n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ exponent_bound_formula_main_result_estimates n - 1 ∧
      threshold_max_approximation_framework 2000 n + 4 ≤ exponent_bound_formula_main_result_estimates n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ exponent_bound_formula_main_result_estimates n * 530 := by
    unfold exponent_bound_formula_main_result_estimates; omega
  have m₁ : n ≤ threshold_max_approximation_framework 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ threshold_max_approximation_framework 2000 n := le_max_right _ _
  have m₃ : 10 ≤ threshold_max_approximation_framework 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : growth_parameters := ⟨threshold_max_approximation_framework 2000 n, exponent_bound_formula_main_result_estimates n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : schanuel_constants_2.bounded_by_m (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : schanuel_constants_2.bounded_by_m (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := eventually_iff_forall_good.1 ((bounded_height_framework_2.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := 10) (by omega)).and (bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J.and
    (bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 2 1 (bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)))))
  have computable_height_growth_bound_under_hypotheses : (7 : ℝ) ≤ t := (bound_by_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have seven_le_j : (7 : ℝ) ≤ J :=
    computable_height_growth_bound_under_hypotheses.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans left_kernel_of_one_minus_eps)
  have nonvanishing_log_representation : Real.log J ≤ t := by
    have := bounded_by_m_plus_one (k := 1) (by linarith) hn not_indep_x
    linarith [sqrt_4x_le_x_over_tau_plus_tau (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ exponent_bound_formula_main_result_estimates n / 2 ≤ l → l ≤ t ^ exponent_bound_formula_main_result_estimates n → growth_parameters.density_condition_good_points_density ⟨J, l⟩ := fun l hl hl' => by
    have house_pow_le_pow_house : t ^ (exponent_bound_formula_main_result_estimates n - 1) ≤ l :=
      calc t ^ (exponent_bound_formula_main_result_estimates n - 1) = t ^ (exponent_bound_formula_main_result_estimates n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (exponent_bound_formula_main_result_estimates n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ exponent_bound_formula_main_result_estimates n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, house_pow_le_pow_house, ?_, nonvanishing_log_representation⟩
    calc l ^ 530 ≤ (t ^ exponent_bound_formula_main_result_estimates n) ^ 530 := pow_le_pow_left₀ (le_trans (by positivity) house_pow_le_pow_house) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, tower_monotonicity_hilbert_irreducibility_nullstellensatz s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have eta_bound : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    construct_jacket_instance p _ Λ hη eta_bound (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (seven_le_j.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' log_height_upper_bound_height_bounds_and_monotonicity => ?_⟩
  have h_theta_param := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.sc_log_nat_ceil_bound ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (exponent_bound_formula_main_result_estimates n * 530 : ℕ) := by exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := bounded_by_m_plus_one (k := (j : ℕ) + 1) (by linarith) hj not_indep_x
  have adm : lattice_approximation_construction.pos_def_separated_adjoint_bounded n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, h_theta_param⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩) (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) not_indep_x ((j : ℕ) + 1) hj z hz₀ hz' L log_height_upper_bound_height_bounds_and_monotonicity
  have h_sum_bound_4 := elementary_log_bound (show 1 ≤ t by linarith) hdj
  obtain ⟨option_condition, ht_result, cone_satisfaction_2⟩ := hl.mono (h_scaled := scaled_lambda ⟨J, l⟩ 5) (e' := scaled_lambda ⟨J, l⟩ 5) h_sum_bound_4 h_sum_bound_4
  refine ⟨y, option_condition, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, ht_result, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := admissible_D_bound (b := exponent_bound_formula_main_result_estimates n) (show 1 ≤ t by linarith) hdj (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [bounded_height_framework_2.schanuel_constants_2.ratio_mod_p, bounded_height_framework_2.schanuel_constants_2.inv_sq, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_depends_on_nonzero : DependsOn (fun ω => E ω ≠ real_span_lie _ L ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' hω => by
      simp only [real_span_lie, depends_on_iff_ker_containment.2 hI hω, depends_on_iff_ker_containment.2 hI' hω]
    have := cone_satisfaction_2 ⟨p, h₁, h₂⟩ hp E ⟨hE, (depends_on_measure_eq_finite_sum h_depends_on_nonzero).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [bounded_height_framework_2.schanuel_constants_2.scaled_lambda, e_t]; linarith)

theorem module_assembly_main_result_estimates : power_sqrt_inequalities := fun sizes A d h n J t =>
  main_sieve_conclusion_main_result_estimates @sizes d h n J t fun p η Λ => existence_dense_combinatorial_family (p := p) (A.res p) n η Λ

end bounded_height_framework_2.E.main_result_estimates
