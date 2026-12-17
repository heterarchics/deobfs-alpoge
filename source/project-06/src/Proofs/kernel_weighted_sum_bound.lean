import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.ultrafilter_data (indicator_nonneg_real canonical_choice)
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)
open Function

namespace kernel_weighted_sum_bounds

section Extend
variable {A : masking_structure} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem sum_extend_injective_reindex {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]

theorem kernel_invariant_under_injective_map {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    inner_product_of_up_maps_formula σ' n κ (Prod.map f id p) (Prod.map f id q) = inner_product_of_up_maps_formula σ n κ p q := by
  simp only [inner_product_of_up_maps_formula, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]

theorem extend_weight_decomposition (S : algebraic_cocycle_data A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    atom_collection S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, inner_product_of_up_maps_formula σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold atom_collection
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact sum_extend_injective_reindex hF w _

theorem extend_weight_preserves_quantity (S : algebraic_cocycle_data A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    kernel_induced_distance S (Function.extend (Prod.map f id) w 0) 0 = kernel_induced_distance S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [kernel_induced_distance, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [extend_weight_decomposition S hf]
  unfold atom_collection
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := sum_extend_injective_reindex hF w fun y => inner_product_of_up_maps_formula σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (inner_product_of_up_maps_formula σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [kernel_invariant_under_injective_map hf]
  ring

end Extend

section witt_vector_bound
variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem K_expansion (K : growth_data_sorting_network_permutation_bounds A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.weighted_sum_sieve_parameters_and_approximation z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold growth_data_sorting_network_permutation_bounds.weighted_sum_sieve_parameters_and_approximation measure_minkowski_constructions.top_val
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem kernel_bound_m_kappa_z {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (norm_nonneg_z : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.kappa_nonneg
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.sum_lo_sq_times.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.q_positive.le
  exact mul_le_mul h1 hz norm_nonneg_z (mul_nonneg hK.q_positive.le (by positivity))

theorem weight_kernel_upper_bound {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.parameter_constraints_scaled_element_existence) (R : dependency_structure K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : partition_block dep → ℝ≥0) (p : almost_commutes_with_matrix dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * weight_function_sieve_bilinear_intersection_axioms K dep (lift_to_extended_index K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, inner_product_of_up_maps_formula (extended_index_type_sieve_bilinear_intersection_axioms K dep) n K.S.κ (Prod.map (lift_to_extended_index K dep τ) id p) y * (coefficient_zero_on_inr K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.kappa_nonneg
  have left_kernel_of_one_minus_eps := hK.j_positive.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg left_kernel_of_one_minus_eps (hK.q_pow_pos 12).le
  have h_div_le_self : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (hK.q_pow_pos 12) (hK.q_pow_monotone (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (hK.q_pow_pos 13) (hK.q_pow_monotone (by norm_num))
  have nonneg_l : 0 ≤ ℓ := by linarith
  have h_sum_nonneg_6 : 0 ≤ ∑ y, inner_product_of_up_maps_formula (extended_index_type_sieve_bilinear_intersection_axioms K dep) n K.S.κ (Prod.map (lift_to_extended_index K dep τ) id p) y * (coefficient_zero_on_inr K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (coefficient_zero_on_inr K dep τ y).2
    unfold inner_product_of_up_maps_formula
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.partition_block.snd_2 β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have h_w_nonneg : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.n_le_q
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * weight_function_sieve_bilinear_intersection_axioms K dep (lift_to_extended_index K dep τ (β, b)) ≤
      ℓ * ∑ y, inner_product_of_up_maps_formula (extended_index_type_sieve_bilinear_intersection_axioms K dep) n K.S.κ (Prod.map (lift_to_extended_index K dep τ) id ((β, b), j)) y * (coefficient_zero_on_inr K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, inner_product_of_up_maps_formula (extended_index_type_sieve_bilinear_intersection_axioms K dep) n K.S.κ
            (Prod.map (lift_to_extended_index K dep τ) id ((β, b), j)) y * (coefficient_zero_on_inr K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc h_w_nonneg
      _ = _ := by ring
  cases b with
  | true =>
    have h_weight_eq_2 : weight_function_sieve_bilinear_intersection_axioms K dep (lift_to_extended_index K dep τ (β, true)) = K.growth_rate_param := rfl
    rw [h_weight_eq_2]
    have hz : K.growth_rate_param ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.root_in_subfield.2.2.1
      have := hK.root_in_subfield.2.1
      linarith
    have := kernel_bound_m_kappa_z hK hm0 hm (zero_le_one.trans hK.root_in_subfield.1) hz
    have := mul_nonneg nonneg_l h_sum_nonneg_6
    linarith
  | false =>
    have h_r_le_r_prime := R.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)
    have log_height_upper_bound_height_bounds_and_monotonicity : weight_function_sieve_bilinear_intersection_axioms K dep (lift_to_extended_index K dep τ (β, false)) = K.bound_value + (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) * K.L :=
      R.weight_formula β _ h_r_le_r_prime.2.1
    rw [log_height_upper_bound_height_bounds_and_monotonicity]
    set r : ℝ := (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have log_height_bound_2 : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, inner_product_of_up_maps_formula (extended_index_type_sieve_bilinear_intersection_axioms K dep) n K.S.κ (Prod.map (lift_to_extended_index K dep τ) id ((β, false), j)) y * (coefficient_zero_on_inr K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => inner_product_of_up_maps_formula (extended_index_type_sieve_bilinear_intersection_axioms K dep) n K.S.κ
        (Prod.map (lift_to_extended_index K dep τ) id ((β, false), j)) y * (coefficient_zero_on_inr K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (coefficient_zero_on_inr K dep τ y).2
          unfold inner_product_of_up_maps_formula
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (lift_to_extended_index K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.opaque_zero_le, inner_product_of_up_maps_formula, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, indicator_nonneg_real, hj, hr]
      push_cast
      ring
    have h_scaled_bound_2 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, inner_product_of_up_maps_formula (extended_index_type_sieve_bilinear_intersection_axioms K dep) n K.S.κ (Prod.map (lift_to_extended_index K dep τ) id ((β, false), j)) y * (coefficient_zero_on_inr K dep τ y : ℝ) :=
      mul_le_mul hℓ log_height_bound_2 (mul_nonneg (mul_nonneg hm0 hκ) hr0) nonneg_l
    have norm_nonneg_z : 0 ≤ K.bound_value + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.root_in_subfield.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.root_in_subfield.2.2.2.2.2) (Nat.cast_nonneg _)
      have := hK.root_in_subfield.1
      have := mul_nonneg hr0 (div_nonneg left_kernel_of_one_minus_eps (hK.q_pow_pos 60).le)
      linarith
    have hz : K.bound_value + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.root_in_subfield.2.2.2.2.1
      have norm_inv_two_real_le_one : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast h_r_le_r_prime.2.1
        have := hK.q_pow_ge_one 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right norm_inv_two_real_le_one (div_nonneg left_kernel_of_one_minus_eps (hK.q_pow_pos 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.power_shift_identity K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.scaled_power_inequality_parameter_bounds_inequalities left_kernel_of_one_minus_eps (by norm_num)
      linarith
    have hc := kernel_bound_m_kappa_z hK hm0 hm norm_nonneg_z hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.bound_value + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.bound_value + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end witt_vector_bound

end kernel_weighted_sum_bounds

open kernel_weighted_sum_bounds in
theorem implication_c_holds_main_implication_chain_2 : implication_c := by
  intro _ h_intro_79 h_option_equiv_eq A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := h_intro_79 K dep τ hK hS
  have hG := (h_option_equiv_eq K dep τ hK hS).weight_bound_2 N s t hst
  have hF : Injective (Prod.map (lift_to_extended_index K dep τ) (id : Fin n → Fin n)) := R.fin3_embedding_injective.prodMap injective_id
  refine ⟨Function.extend (Prod.map (lift_to_extended_index K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [extend_weight_preserves_quantity K.S R.fin3_embedding_injective]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.q_positive hK.lam_pos_parameter_bounds_inequalities
    nlinarith
  · rw [extend_weight_decomposition K.S R.fin3_embedding_injective]
    have hκ := K.S.kappa_nonneg
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.q_positive.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.j_positive.le (hK.q_pow_pos 12).le))
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.weighted_sum_sieve_parameters_and_approximation (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ) (G.wt dep s t) =
        ∑ p : almost_commutes_with_matrix dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * weight_function_sieve_bilinear_intersection_axioms K dep (lift_to_extended_index K dep τ p.1))) := by
      rw [K_expansion, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : almost_commutes_with_matrix dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, inner_product_of_up_maps_formula (extended_index_type_sieve_bilinear_intersection_axioms K dep) n K.S.κ (Prod.map (lift_to_extended_index K dep τ) id p) y * (coefficient_zero_on_inr K dep τ y : ℝ) =
        ∑ p : almost_commutes_with_matrix dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, inner_product_of_up_maps_formula (extended_index_type_sieve_bilinear_intersection_axioms K dep) n K.S.κ (Prod.map (lift_to_extended_index K dep τ) id p) y * (coefficient_zero_on_inr K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (weight_kernel_upper_bound hK R hℓ s t p) valuation_bound_submodule_2
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : almost_commutes_with_matrix dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.scaled_lambda 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : almost_commutes_with_matrix dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg valuation_bound_submodule_2 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.scaled_lambda 10 * K.lam * K.J) := by
            rw [hK.power_shift_identity K.J (a := 2) (i := 10) (j := 12) rfl, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.w_def_as_lam_over_Q_pow]
            ring
    rw [mul_sub, h1, h2]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
