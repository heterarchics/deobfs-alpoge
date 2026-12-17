import Proofs.matrix_mixing_variance
import Proofs.dense_covering_construction
import Proofs.inductive_density_step
import Proofs.lattice_approx_construction_2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz inv_sq scaled_lambda ratio_mod_p eventually_iff_forall_good g_lift_monotone bound_by_million)

variable (num : base_point_existence_lattice_approximation_construction_3) (zero : base_level_approximation) (succ : level_induction_step) (small : diagonal_level_solution)
include num zero succ small

section step_finite_decomposition
variable [K : growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n : ℕ} [schanuel_constants_2.bounded_by_m (n : ℝ)] [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]
theorem sieve_bound_existence_lattice_approximation_construction (hA : d.good_curve_structure C) (hn : 1 ≤ n) (implies_hecke_eigenvec_and_sl2_triple_3 : (108 * n + 72) * (n + 1) + 9 ≤ K.al) {j a c : ℕ} (hj : j ≤ n)
    (ha : a ≤ 9 * n + 5) (hc : 256 ≤ c) : eventually_rational_approximation_property_probabilistic_independence_bounds_3 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, lifted_structure_exists (𝒮 p)) j a c := by
  have h_expr_le_k : (12 * (9 * n + 5) + 12) * (n + 1) + 9 ≤ K.al := by rwa [show 12 * (9 * n + 5) + 12 = 108 * n + 72 by ring]
  filter_upwards [eventually_iff_forall_good.2 fun _ h => h, g_lift_monotone ha hc, bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J] with s hs m pos 𝒮 h_reversed_hasse V hV sz
  have e : ((s.s_eq_lam : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have adm : pos_def_separated_adjoint_bounded n (9 * n + 5) s := ⟨hn, by omega, h_expr_le_k, hs⟩
  have low : ∀ p, ∃ (D : dense_data_structure (𝒮 p).W) (L : step_finite_decomposition D (inv_sq s) s.s_eq_lam), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by
    rw [e]; exact h_reversed_hasse p
  choose D L link using low
  let T : truncation_data (9 * n + 5) 𝒮 := ⟨D, L, fun p => (sorted_enumeration_exists (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → level_k_approximation_exists d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  obtain ⟨y, hy, hl⟩ := small T hA adm j hj (all j j le_rfl hj) V hV sz
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem sieve_eventually_bounding (hA : d.good_curve_structure C) (hn : 1 ≤ n) (C₁ : ℝ) [schanuel_constants_2.bounded_by_m C₁] (implies_hecke_eigenvec_and_sl2_triple_3 : (108 * n + 72) * (n + 1) + 9 ≤ K.al)
    {c : ℕ} (hc : 530 + 224 * n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ j : Fin n,
    ∀ 𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s, (∀ p, lifted_structure_exists (𝒮 p)) → ∀ z : ℝ, 10 * s.sc_log_nat_ceil_bound n 10 ≤ z → z ≤ C₁ * s.J →
      bounded_height_framework_2.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (scaled_lambda s 5) (ratio_mod_p s * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  have sigma_tendsto_at_top : 108 * n + 72 ≤ K.al := by nlinarith
  have all : ∀ j ≤ n, ∀ a, a + 9 * j ≤ 9 * n + 5 →
      eventually_density_property_C1 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, lifted_structure_exists (𝒮 p)) C₁ j a (256 + 224 * j) := fun j => by
    induction j with
    | zero =>
      exact fun _ a _ => Filter.Eventually.mono
        ((bounded_height_framework_2.schanuel_constants_2.sieve_base_level_zero hA le_rfl C₁ a).mono (Nat.zero_le _)) fun s h 𝒮 _ => h 𝒮
    | succ j ih =>
      intro hj a' ha
      obtain ⟨a, a_prime_decomposition, h⟩ := inductive_step_density_j_to_j_plus_1 (𝒢 := fun _ 𝒮 => ∀ p, lifted_structure_exists (𝒮 p)) hA le_rfl C₁ hj a' (by omega)
      obtain ⟨c, aeval_tower_composition_algebra_tower_analytic_eval, hc⟩ := h (256 + 224 * j) (by omega)
      rw [show 256 + 224 * (j + 1) = c by omega]
      exact hc (sieve_bound_existence_lattice_approximation_construction num zero succ small hA hn implies_hecke_eigenvec_and_sl2_triple_3 hj (by omega) (by omega)) (ih (by omega) a (by omega))
  refine eventually_all.2 fun j => ?_
  filter_upwards [all (j + 1) j.2 5 (by omega), g_lift_monotone (le_refl 5) (show 256 + 224 * ((j : ℕ) + 1) ≤ c by omega)]
    with s H m 𝒮 h_reversed_hasse z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 h_reversed_hasse z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
end step_finite_decomposition

theorem sieve_parametrized_bound {A : adelic_structure} (d : entropy_structure A) {C : ℝ} (h : d.good_curve_structure C) {n m b c : ℕ} {C₁ J t : ℝ} (hn : 1 ≤ n)
    (extended_model : n ≤ m) (analytic_range_cont : 10 ≤ m) (h_c1_le_m : C₁ ≤ m) (floor_scaled_decay : C ≤ m) (hb : (108 * n + 72) * (n + 1) + m + 10 ≤ b) (hc : 530 + 224 * n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (h_j_bound_4 : t ^ (b * c) ≤ J) (nonvanishing_log_representation : Real.log J ≤ t) :
    bounded_height_framework_2.schanuel_constants_2.house_bound_automorphism d (fun p _ _ _ 𝒥 => module_map_teichmuller.approximation_bound_property_module_map_teichmuller (p := p) 𝒥) n 10 C₁ b
      (max (b * c) (10 * ((n + 4) * 10 + 21))) J t := by
  let K : growth_parameters := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : schanuel_constants_2.bounded_by_m (n : ℝ) := ⟨Nat.cast_le.2 extended_model⟩
  have : schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 analytic_range_cont⟩
  have : schanuel_constants_2.bounded_by_m C₁ := ⟨h_c1_le_m⟩
  have : schanuel_constants_2.bounded_by_m C := ⟨floor_scaled_decay⟩
  have all := eventually_iff_forall_good.1 ((sieve_eventually_bounding num zero succ small h hn C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((bounded_height_framework_2.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := 10) (by omega)).and (bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J.and (bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 2 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))))))
  have computable_height_growth_bound_under_hypotheses : (7 : ℝ) ≤ t := (bound_by_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have left_kernel_of_one_minus_eps : (7 : ℝ) ≤ J :=
    computable_height_growth_bound_under_hypotheses.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans h_j_bound_4)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → growth_parameters.density_condition_good_points_density ⟨J, l⟩ := fun l hl hl' => by
    have house_pow_le_pow_house : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, house_pow_le_pow_house, ?_, nonvanishing_log_representation⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) house_pow_le_pow_house) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT h_j_bound_4 computable_height_growth_bound_under_hypotheses
  have e_t : ∀ s : Sc, tower_monotonicity_hilbert_irreducibility_nullstellensatz s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have eta_bound : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    existence_dense_combinatorial_family (p := p) (A.res p) n _ Λ hη eta_bound (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (left_kernel_of_one_minus_eps.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' log_height_upper_bound_height_bounds_and_monotonicity => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.sc_log_nat_ceil_bound ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * 10 + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  obtain ⟨y, hy, option_condition, ht_result, cone_satisfaction_2⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) (fun p => hL p.1 p.2.1 p.2.2 l) z hz₀ hz' L log_height_upper_bound_height_bounds_and_monotonicity
  refine ⟨y, option_condition, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, ht_result, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * 10 + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [bounded_height_framework_2.schanuel_constants_2.ratio_mod_p, bounded_height_framework_2.schanuel_constants_2.inv_sq, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have not_indep_x : DependsOn (fun ω => E ω ≠ real_span_lie _ L ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' hω => by
      simp only [real_span_lie, depends_on_iff_ker_containment.2 hI hω, depends_on_iff_ker_containment.2 hI' hω]
    have := cone_satisfaction_2 ⟨p, h₁, h₂⟩ hp E ⟨hE, (depends_on_measure_eq_finite_sum not_indep_x).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [bounded_height_framework_2.schanuel_constants_2.scaled_lambda, e_t]; linarith)

theorem main_result_lattice_approximation_construction_3 : main_hypothesis_statement_lattice_approximation_construction := by
  intro A d h n J t hn hT left_kernel_of_one_minus_eps nonvanishing_log_representation
  have m₁ : n ≤ threshold_max_approximation_framework 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ threshold_max_approximation_framework 2000 n := le_max_right _ _
  have H := sieve_parametrized_bound num zero succ small d h (C₁ := 2) (b := def_lattice_approximation_construction_2 n) (c := def_lattice_approximation_construction_3 n) hn m₁ (by omega)
    (by exact_mod_cast (show 2 ≤ threshold_max_approximation_framework 2000 n by omega)) (by exact_mod_cast m₂) le_rfl le_rfl hT left_kernel_of_one_minus_eps nonvanishing_log_representation
  have e : 10 * ((n + 4) * 10 + 21) ≤ def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n :=
    le_trans (by unfold def_lattice_approximation_construction_3; omega) (Nat.mul_le_mul_right _ (show 2 ≤ def_lattice_approximation_construction_2 n by unfold def_lattice_approximation_construction_2; omega))
  rwa [max_eq_left e] at H

end bounded_height_framework_2.E.lattice_approximation_construction
