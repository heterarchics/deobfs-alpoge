import Proofs.diophantine_approximation_estimates

open Filter
open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz scaled_lambda)
open bounded_height_framework_2.E.lattice_approximation_construction (lifted_structure_exists pos_def_separated_adjoint_bounded truncation_data level_k_approximation_exists)

namespace main_implication_seven

variable [K : growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n : ℕ} {s : Sc} [schanuel_constants_2.bounded_by_m (n : ℝ)]
  [schanuel_constants_2.bounded_by_m ((10 : ℕ) : ℝ)] [schanuel_constants_2.bounded_by_m C]

theorem lift_degree_bound_power_series_coeff_one_3 (num : lattice_approximation_construction.base_point_existence_lattice_approximation_construction_3) (zero : lattice_approximation_construction.base_level_approximation) (succ : lattice_approximation_construction.level_induction_step)
    (small : lattice_approximation_construction.diagonal_level_solution) (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n 10 s) (hA : d.good_curve_structure C) (adm : pos_def_separated_adjoint_bounded n 6 s)
    (h_reversed_hasse : ∀ p, lifted_structure_exists (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : product_finite_type → ℤ) (hV : parameter_size_constraints_complexity_degree_bounds s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (ex n j)) :
    ∃ y, IsRat d y (tower_monotonicity_hilbert_irreducibility_nullstellensatz s + 1) (s.lam ^ 256) ∧ bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (scaled_lambda s 6) (scaled_lambda s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := bounded_height_framework_2.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J s adm.ok
  have e : ((s.s_eq_lam : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : dense_data_structure (𝒮 p).W) (L : step_finite_decomposition D (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.s_eq_lam), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
    fun p => by rw [e]; exact h_reversed_hasse p
  choose D L link using low
  let T : truncation_data 6 𝒮 := ⟨D, L, fun p => (sorted_enumeration_exists (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → level_k_approximation_exists d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end main_implication_seven

theorem main_implication_seven_instance : main_implication_seven := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm h_reversed_hasse j hj z hz hz'
  have facts := bounded_height_framework_2.schanuel_constants_2.eventually_iff_forall_good.1 ((bounded_height_framework_2.schanuel_constants_2.induced_hom (n := n) hA (le_refl 10)).and
    ((bounded_height_framework_2.schanuel_constants_2.eventually_implies n (C₀ := 10) (by omega)).and ((bounded_height_framework_2.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := 10) (by omega)).and
    ((bounded_height_framework_2.schanuel_constants_2.eventually_lam_one_le 1 6 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (by have := adm.exponent; omega)).and
    (bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone.and (bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)))))))) s adm.ok
  obtain ⟨pred_trace, implies_sieve_eventually, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, left_kernel_of_one_minus_eps⟩ := facts
  have hL := satisfies_probabilistic_independence_bounds_5 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.lift_to_extended_index n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) left_kernel_of_one_minus_eps])) (one_le_pow₀ left_kernel_of_one_minus_eps)) hbase
  have size : Real.exp z ≤ s.weight_function_sieve_bilinear_intersection_axioms n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.sc_log_nat_ceil_bound n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.lift_to_extended_index n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.sc_log_nat_ceil_bound, Real.exp_log (by linarith)]
      _ ≤ (s.lift_to_extended_index n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := main_implication_seven.lift_degree_bound_power_series_coeff_one_3 num zero succ small 𝒮 hA adm h_reversed_hasse hj _ (implies_sieve_eventually z _ hz hL)
    fun ω => (exp_bound_probabilistic_independence_bounds (by linarith) 0 ω).trans size
  exact pred_trace 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.S_G_is j hj).eqv, (𝒮 p).T.g_monotone_in_gamma j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end bounded_height_framework_2.E.main_result_estimates
