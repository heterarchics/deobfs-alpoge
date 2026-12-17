import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.ultrafilter_data (indicator_at_offset canonical_choice)
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block is_norm_on_R2)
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

theorem extend_weight_sum_decomposition_kernel_weighted_sum_bounds_3 (S : algebraic_cocycle_data A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
    atom_collection S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, inner_product_of_up_maps_formula σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold atom_collection
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact sum_extend_injective_reindex hF w _

theorem extend_weight_preserves_quantity (S : algebraic_cocycle_data A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    weighted_distance S (Function.extend (Prod.map f id) w 0) 0 = weighted_distance S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [weighted_distance, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [extend_weight_sum_decomposition_kernel_weighted_sum_bounds_3 S hf]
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

theorem kernel_weighted_sum_expansion (K : growth_data_sorting_network_permutation_bounds A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.degree_weight_finsupp z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold growth_data_sorting_network_permutation_bounds.degree_weight_finsupp measure_minkowski_constructions.top_val
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem mass_bound_inequality {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (norm_nonneg_z : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.kappa_nonneg
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.sum_lo_sq_times.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.Q_pos.le
  exact mul_le_mul h1 hz norm_nonneg_z (mul_nonneg hK.Q_pos.le (by positivity))

theorem integral_perturbation_bound {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.parameter_bounds_structure)
    (R : decomposition_structure_properties K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : partition_block dep → ℝ≥0) (p : is_norm_on_R2 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * S_bound K dep (pair_def K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, inner_product_of_up_maps_formula (connected_decomposition_group_action K dep) n K.S.κ (Prod.map (pair_def K dep τ) id p) y * (index_two K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.kappa_nonneg
  have left_kernel_of_one_minus_eps := hK.j_positive.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg left_kernel_of_one_minus_eps (hK.q_pow_pos 12).le
  have h_div_le_self : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (hK.q_pow_pos 12) (hK.pow_Q_monotone (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (hK.q_pow_pos 13) (hK.pow_Q_monotone (by norm_num))
  have nonneg_l : 0 ≤ ℓ := by linarith
  have h_sum_nonneg_3 : 0 ≤ ∑ y, inner_product_of_up_maps_formula (connected_decomposition_group_action K dep) n K.S.κ (Prod.map (pair_def K dep τ) id p) y *
      (index_two K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (index_two K dep τ y).2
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
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * S_bound K dep (pair_def K dep τ (β, b)) ≤
      ℓ * ∑ y, inner_product_of_up_maps_formula (connected_decomposition_group_action K dep) n K.S.κ (Prod.map (pair_def K dep τ) id ((β, b), j)) y *
          (index_two K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, inner_product_of_up_maps_formula (connected_decomposition_group_action K dep) n K.S.κ
            (Prod.map (pair_def K dep τ) id ((β, b), j)) y * (index_two K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc h_w_nonneg
      _ = _ := by ring
  cases b with
  | true =>
    have h_weight_eq : S_bound K dep (pair_def K dep τ (β, true)) = K.growth_rate_param := rfl
    rw [h_weight_eq]
    have hz : K.growth_rate_param ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.root_in_subfield.2.2.1
      have := hK.root_in_subfield.2.1
      linarith
    have := mass_bound_inequality hK hm0 hm (zero_le_one.trans hK.root_in_subfield.1) hz
    have := mul_nonneg nonneg_l h_sum_nonneg_3
    linarith
  | false =>
    have h_r_le_r_prime := R.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)
    have log_height_upper_bound_height_bounds_and_monotonicity : S_bound K dep (pair_def K dep τ (β, false)) = K.bound_value + (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) * K.L :=
      R.weight_formula β _ h_r_le_r_prime.2.1
    rw [log_height_upper_bound_height_bounds_and_monotonicity]
    set r : ℝ := (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have log_height_bound : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, inner_product_of_up_maps_formula (connected_decomposition_group_action K dep) n K.S.κ (Prod.map (pair_def K dep τ) id ((β, false), j)) y *
            (index_two K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => inner_product_of_up_maps_formula (connected_decomposition_group_action K dep) n K.S.κ
        (Prod.map (pair_def K dep τ) id ((β, false), j)) y * (index_two K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (index_two K dep τ y).2
          unfold inner_product_of_up_maps_formula
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (pair_def K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.opaque_zero_le, inner_product_of_up_maps_formula, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, indicator_at_offset, hj, hr]
      push_cast
      ring
    have h_scaled_bound : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, inner_product_of_up_maps_formula (connected_decomposition_group_action K dep) n K.S.κ (Prod.map (pair_def K dep τ) id ((β, false), j)) y *
            (index_two K dep τ y : ℝ) :=
      mul_le_mul hℓ log_height_bound (mul_nonneg (mul_nonneg hm0 hκ) hr0) nonneg_l
    have norm_nonneg_z : 0 ≤ K.bound_value + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.root_in_subfield.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.root_in_subfield.2.2.2.2.2)
          (Nat.cast_nonneg _)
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
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.pow_Q_shift_div K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.div_pow_Q_antitone left_kernel_of_one_minus_eps (by norm_num)
      linarith
    have hc := mass_bound_inequality hK hm0 hm norm_nonneg_z hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.bound_value + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.bound_value + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end witt_vector_bound

end kernel_weighted_sum_bounds

open kernel_weighted_sum_bounds in
theorem main_existence_from_quadratic_form_bound : implication_c := by
  intro _ h_intro_44 h_option_equiv_eq A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := h_intro_44 K dep τ hK hS
  have hG := (h_option_equiv_eq K dep τ hK hS).weight_bound_4 N s t hst
  have hF : Injective (Prod.map (pair_def K dep τ) (id : Fin n → Fin n)) :=
      R.fin3_embedding_injective.prodMap injective_id
  refine ⟨Function.extend (Prod.map (pair_def K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [extend_weight_preserves_quantity K.S R.fin3_embedding_injective]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.Q_pos hK.sieve_lambda_positive
    nlinarith
  · rw [extend_weight_sum_decomposition_kernel_weighted_sum_bounds_3 K.S R.fin3_embedding_injective]
    have hκ := K.S.kappa_nonneg
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.Q_pos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.j_positive.le (hK.q_pow_pos 12).le))
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.degree_weight_finsupp (S_bound K dep ∘ pair_def K dep τ) (G.wt dep s t) =
        ∑ p : is_norm_on_R2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * S_bound K dep (pair_def K dep τ p.1))) := by
      rw [kernel_weighted_sum_expansion, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : is_norm_on_R2 dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, inner_product_of_up_maps_formula (connected_decomposition_group_action K dep) n K.S.κ (Prod.map (pair_def K dep τ) id p) y * (index_two K dep τ y : ℝ) =
        ∑ p : is_norm_on_R2 dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, inner_product_of_up_maps_formula (connected_decomposition_group_action K dep) n K.S.κ (Prod.map (pair_def K dep τ) id p) y * (index_two K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (integral_perturbation_bound hK R hℓ s t p) valuation_bound_submodule_2
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : is_norm_on_R2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.scaled_lambda 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : is_norm_on_R2 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg valuation_bound_submodule_2 hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.scaled_lambda 10 * K.lam * K.J) := by
            rw [hK.pow_Q_shift_div K.J (a := 2) (i := 10) (j := 12) rfl, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]
            ring
    rw [mul_sub, h1, h2]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem addition_preserves_step_function_norm {L : Type*} [valued_complete_lattice L] (u w : step_function_structure_entropy_decomposition_determinant L) : u.shift_by_neg_mean ⊞₂ w.shift_by_neg_mean = (u ⊞₂ w).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute,
    normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

private theorem sqrt_inequality_main_estimates_and_descent {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have corollary_Q : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem implication_n_holds_main_estimates_and_descent_2 : implication_n := by
  intro filtration_from_base weight_bound_from_filtration prop_d_main_chain h_sieve_axioms prop_i_approx_dist A n ι _ _ K dep τ hK hS R q m hg ω hω nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat x hx
  have hR := filtration_from_base K dep τ hK hS
  have hG := weight_bound_from_filtration K dep τ hK hS
  have L := prop_d_main_chain K hK R.F (K.prodLift_x (is_norm_on_R2 dep))
  have flat_case_split : K.S.good_tuple_structure_truncated_gauge_approximation R.F ((10 : ℕ) * K.π) :=
    ((h_sieve_axioms K hK).2 R.F (S_bound K dep ∘ pair_def K dep τ) R.transcendence_basis hR.card.2.2).1
      (fun α => (hR.size (pair_def K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.circuit_decomposition_def R.F (K.prodLift_x (is_norm_on_R2 dep)) (sc_nnreal K dep τ ω) (R.Θ ω) (K.scaled_lambda 60) 100 1 := R.lie_algebra_data_field ω
  have h_alpha_coord_eq := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have h_power_ineq : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.hundred_times_pow_Q_le_pow_Q_nat (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.q_pow_ge_one_nat 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have h_recurrence_step : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.hundred_times_pow_Q_le_pow_Q_nat (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have h_flat_case_result := prop_i_approx_dist K hK R.F _ _ _ _ _ _ _ 100 10 _ _ flat_case_split hΘ h_alpha_coord_eq (by norm_num) (by norm_num) h_power_ineq
  have standard_derivative_on_ratfunc := prop_i_approx_dist K hK R.F _ _ _ _ _ _ _ 10 10 _ _ flat_case_split hx hx (by norm_num) (by norm_num) h_recurrence_step
  have h_total_degree_bound := prop_i_approx_dist K hK R.F _ _ _ _ _ _ _ 100 100 _ _ flat_case_split hΘ hΘ (by norm_num) (by norm_num) q0
  have omega_bound : ∀ β : partition_block dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.partition_block.fst_2 β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.partition_block.fst_2 β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have prod_X_over_list := (hG.weight_bound_4 1 0 (fun β => ω (G.partition_block.fst_2 β)) omega_bound).1
  simp only [Nat.cast_one, one_smul, one_mul] at prod_X_over_list
  have h_g_prop := hG.weight_bound_condition_2 ω hω
  have hg_omega := hG.kernel_distance_bound ω
  have hQ := hK.q_at_least_100
  have is_homogeneous := hK.lam_at_least_1
  have left_kernel_of_one_minus_eps := hK.j_positive
  have l_pos := hK.L_pos
  have antitone_bound := (hK.w_antitone (Nat.zero_le 60)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
  have h_antitone_le := (hK.w_antitone (Nat.zero_le 50)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
  have antitone_at_37 := (hK.w_antitone (Nat.zero_le 37)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
  have h_lam_nonneg : 0 ≤ K.lam := hK.sieve_lambda_positive.le
  have h_lam_bound_3 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_lam_nonneg
  have h_lam_bound : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this h_lam_nonneg
  have box_theta_transform : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ h_lam_nonneg
  have denominator_bound_bound_expression_positivity : ((K.Q ^ 13 : ℕ) : ℝ) * K.scaled_lambda 50 = K.scaled_lambda 37 := by
    rw [Nat.cast_pow]; exact hK.pow_Q_shift rfl
  have hnx : norm_from_origin x.shift_by_neg_mean ≤ K.Q * K.lam := by
    have := (abs_le.1 standard_derivative_on_ratfunc.2.2.1).2
    linarith
  have hnt : norm_from_origin (R.Θ ω).shift_by_neg_mean ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 h_total_degree_bound.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 h_flat_case_result.1).2
    linarith
  have hdc : dist (R.Θ ω).shift_by_neg_mean (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).shift_by_neg_mean ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (show entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 from A.top_val) _ _).trans hD
  have h_descent_approx : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).shift_by_neg_mean = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean := step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps _ _
  rw [h_descent_approx] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have nonvanishing_log_representation : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have m_log_q_le_k : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.root_in_subfield.1))
  have h_lo := hg.lo
  have lqlam_eq_j : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.scaled_lambda 11 * K.J := by
    simp only [growth_data_sorting_network_permutation_bounds.L, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]; field_simp
  have h_l_times_q_pow : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.q_pow_thirteen_times_l_equals_j
  have scaled_lambda_antitone : K.scaled_lambda 11 ≤ K.scaled_lambda 10 := hK.w_antitone (by norm_num)
  have h_k_pos_ten := hK.w_pos 10
  have h_w_pos := hK.w_pos 11
  have triangular_map : norm_from_origin (R.Θ ω).shift_by_neg_mean ≤ (K.Q : ℝ) ^ 13 * norm_from_origin x.shift_by_neg_mean + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : norm_from_origin (R.Θ ω).shift_by_neg_mean ≤ dist (R.Θ ω).shift_by_neg_mean (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) +
        norm_from_origin (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) := dist_triangle _ _ _
    rw [normed_smul_metric_space.norm_smul_normed_cone_structure, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.step_matrix_sub q m ω) (R.scaled_y0 q m) ≤ m * norm_from_origin (R.Θ ω).shift_by_neg_mean := by
      unfold construction_data_main_estimates_and_descent.step_matrix_sub construction_data_main_estimates_and_descent.scaled_y0
      rw [normed_smul_metric_space.smul_sup_2]
      refine ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans_eq ?_
      rw [← addition_preserves_step_function_norm, dist_comm, normed_smul_metric_space.dist_self_add_eq_norm, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd nonvanishing_log_representation.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * norm_from_origin (R.Θ ω).shift_by_neg_mean ≤ K.L * norm_from_origin (R.Θ ω).shift_by_neg_mean :=
      mul_le_mul_of_nonneg_right m_log_q_le_k (norm_nonneg_normed_cone_structure_2 _)
    have h₃ := mul_le_mul_of_nonneg_left triangular_map l_pos.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * norm_from_origin x.shift_by_neg_mean + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * norm_from_origin x.shift_by_neg_mean + 8 / 10 * (K.scaled_lambda 11 * K.J) := by
      rw [← lqlam_eq_j, ← h_l_times_q_pow]; ring
    have h₅ : K.scaled_lambda 11 * K.J ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right scaled_lambda_antitone left_kernel_of_one_minus_eps.le
    have h₆ : 0 ≤ K.scaled_lambda 11 * K.J := by positivity
    linarith
  ·
    unfold construction_data_main_estimates_and_descent.step_matrix_sub construction_data_main_estimates_and_descent.scaled_y0
    rw [normed_smul_metric_space.smul_sup_2]
    have g1 := K.S.f_is_additive.twist.upper_set q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.bregman_smul_right, NNReal.coe_natCast] at g1
    have my : K.good_sequence_condition_witness_weighted_valuation 1 R.y₀ := R.lie_algebra_data.1
    have mΘ : K.good_sequence_condition_witness_weighted_valuation 1 (R.Θ ω) := (R.lie_algebra_data_field ω).1
    have g2 := K.S.f_is_additive.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.q_lower_bound]) _)
    rw [NNReal.coe_natCast] at g2
    have h_cast_pow_eq : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.Sub_scaled q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.bilinear_form_difference_local_relation_admissible_filter q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * norm_from_origin (R.Θ ω).shift_by_neg_mean ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [h_cast_pow_eq] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * norm_from_origin (R.Θ ω).shift_by_neg_mean ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * norm_from_origin (R.Θ ω).shift_by_neg_mean ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := sqrt_inequality_main_estimates_and_descent hK.Q_pos hm1 (norm_nonneg_normed_cone_structure_2 _) hcd
    have threshold_k : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [growth_data_sorting_network_permutation_bounds.L]; field_simp
    have beta_r_times_V_b1_eq_M1_c_minus_a : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.scaled_lambda 11 * K.J) := by
      simp only [growth_data_sorting_network_permutation_bounds.L, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]; field_simp
    have h_scaled_bound_4 : K.J / (K.Q : ℝ) ^ 43 ≤ K.scaled_lambda 11 * K.J := by
      have h₁ : K.scaled_lambda 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right is_homogeneous (by positivity)
      have h₃ : K.scaled_lambda 43 * K.J ≤ K.scaled_lambda 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.w_antitone (by norm_num)) left_kernel_of_one_minus_eps.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12 := by
      have := norm_nonneg_normed_cone_structure_2 (R.Θ ω).shift_by_neg_mean
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.scaled_lambda 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right m_log_q_le_k hS1
      have h₂ : norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ l_pos.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have norm_sq_le_bound := norm_nonneg_normed_cone_structure_2 v.shift_by_neg_mean
    set cd := A.B.bilinear_form_difference_local_relation_admissible_filter q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with h_c_def_4
    have h_log_bound_16 : Real.log (q : ℕ) * (norm_from_origin v.shift_by_neg_mean * √(2 * cd)) ≤
        norm_from_origin v.shift_by_neg_mean * (28 / 10 * (K.scaled_lambda 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg nonvanishing_log_representation.le norm_sq_le_bound)
      have h₂ := mul_le_mul_of_nonneg_left hS2 norm_sq_le_bound
      calc Real.log (q : ℕ) * (norm_from_origin v.shift_by_neg_mean * √(2 * cd))
          = Real.log (q : ℕ) * norm_from_origin v.shift_by_neg_mean * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * norm_from_origin v.shift_by_neg_mean *
            (m * (2 / (K.Q : ℝ) ^ 30 + norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12)) := h₁
        _ = norm_from_origin v.shift_by_neg_mean * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + norm_from_origin (R.Θ ω).shift_by_neg_mean / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := normed_smul_metric_space.bregman_one_sided_lipschitz v.shift_by_neg_mean (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).shift_by_neg_mean (R.Θ ω).shift_by_neg_mean
    rw [h_descent_approx, normed_smul_metric_space.bregman_smul_right, cN] at hip
    have h_dist_bound_2 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) (R.Θ ω).shift_by_neg_mean ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (norm_from_origin v.shift_by_neg_mean * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shift_by_neg_mean) (R.Θ ω).shift_by_neg_mean) ≤
        norm_from_origin v.shift_by_neg_mean * (8 / 10 * (K.scaled_lambda 11 * K.J)) := by
      have h₁ := mul_le_mul m_log_q_le_k (mul_le_mul_of_nonneg_left h_dist_bound_2 norm_sq_le_bound) (mul_nonneg norm_sq_le_bound dist_nonneg)
        l_pos.le
      calc _ ≤ K.L * (norm_from_origin v.shift_by_neg_mean * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = norm_from_origin v.shift_by_neg_mean * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [lqlam_eq_j]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← h_l_times_q_pow]; exact mul_le_mul_of_nonneg_right m_log_q_le_k (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right h_lo (pow_pos hK.Q_pos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [growth_data_sorting_network_permutation_bounds.L]; field_simp
      linarith
    have kernel_div_bound : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos left_kernel_of_one_minus_eps (pow_pos hK.Q_pos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have h_inner_le_norm := normed_smul_metric_space.inner_le_norm_mul_norm_normed_cone_structure_2 v.shift_by_neg_mean x.shift_by_neg_mean
    have I_cubed_eq_neg_I : -(norm_from_origin v.shift_by_neg_mean * (K.scaled_lambda 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean| ≤
          K.J / (K.Q : ℝ) ^ 47 * (norm_from_origin v.shift_by_neg_mean * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (h_inner_le_norm.trans (mul_le_mul_of_nonneg_left hnx norm_sq_le_bound)) (abs_nonneg _)
          kernel_div_bound.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (norm_from_origin v.shift_by_neg_mean * (K.Q * K.lam)) =
          norm_from_origin v.shift_by_neg_mean * (K.scaled_lambda 46 * K.J) := by
        rw [growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.w_def_as_lam_over_Q_pow]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean)
      linarith
    have hE : K.scaled_lambda 46 * K.J + 36 / 10 * (K.scaled_lambda 11 * K.J) ≤ K.scaled_lambda 10 * K.J := by
      have h₁ : K.scaled_lambda 46 * K.J ≤ K.scaled_lambda 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.w_antitone (by norm_num)) left_kernel_of_one_minus_eps.le
      have h₂ : 100 * K.scaled_lambda 11 * K.J ≤ K.scaled_lambda 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.w_strict_shrink (by norm_num)) left_kernel_of_one_minus_eps.le
      have h₃ : 0 ≤ K.scaled_lambda 11 * K.J := by positivity
      linarith
    have h_k_exists := mul_le_mul_of_nonneg_left hE norm_sq_le_bound
    have modular_existence_of_good_triple := mul_le_mul_of_nonneg_left g1 nonvanishing_log_representation.le
    have h_mul_le_2 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
