import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process entropy_decomposition_matrix_word_quotient_entropy_3)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

namespace lift_log_shift_step

variable {𝒜 : Type}

def scaled_valuation_on_sum_type (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem scaled_valuation_is_valuation (u : ℕ) : surjective_pair_condition (scaled_valuation_on_sum_type (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [scaled_valuation_on_sum_type, Pi.add_apply]
    ring
  · funext α
    simp [scaled_valuation_on_sum_type]

theorem scaled_valuation_multiset_identity [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    compatible_weight_transfer (scaled_valuation_on_sum_type u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨scaled_valuation_is_valuation u, fun _ v => ?_⟩
  simp only [four_point_cayley_matrix, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, scaled_valuation_on_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem weighted_sum_nonneg_implies_zero_bound_main_implication_chain_2 {β : Type} [Fintype β] {V : β → integer_valued_function} {w : β → ℝ} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (h : entropy_decomposition_matrix_word_quotient_entropy_3 V w I) : realizes_L V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, divergence_self_zero])⟩

end lift_log_shift_step

open lift_log_shift_step in
theorem main_implication_chain_result_main_estimates_and_descent_3 : implication_chain_to_sieve_bilinear_intersection_axioms_11 := by
  intro embedding_bounds_implies_sieve_2 approx_implies_alias carry_property_2 doubling_alias finish A n L hL 𝒜 _ _ z z₁ w a u D c h_theta_param hu hz hlift
    Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨-, -, -, -, -, -, -, opaque_property_e_holds, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    encoding_monotone_in_cost_proof, -, -, -, composition_of_relations_via_group_element_holds⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have house_pow_le_pow_house : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast h_theta_param.card
  have exp_nilpotent_intertiner : Real.exp (-L.x) ≤ Real.exp (n * L.S.linear_poly_t - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.normalized_squared_norm.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h_norm_sq_bound_2 := hL.normalized_squared_norm.2.2.1
  have card_ge_two : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.linear_poly_t - L.x)).le
  have h_j_bound_2 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) :=
          mul_le_mul h1 exp_nilpotent_intertiner (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := h_norm_sq_bound_2
  have h_exp_bound_21 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π := by
    refine le_trans ?_ h_norm_sq_bound_2
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have left_kernel_of_one_minus_eps : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h; positivity
  have hε : 0 ≤ L.ε := by unfold auxiliary_structure_sieve_bilinear_intersection_axioms.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.sieve_constant.2.2.1
  obtain ⟨V, I, -, hV⟩ := opaque_property_e_holds (∅ : Finset pair_index_type_entropy_decomposition_determinant) z₂
  have hVc : realizes_L V z₂ 0 := weighted_sum_nonneg_implies_zero_bound_main_implication_chain_2 hV
  obtain ⟨y, hy, h_representable⟩ := hlift V hVc
  have height_product_bound_height_invariance_and_dependence := doubling_alias V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : primrec_fst_of_tuple (fun v α => v (.inl α) + u * v (.inr α)) V = primrec_fst_of_tuple (scaled_valuation_on_sum_type u) V := rfl
  rw [happ] at height_product_bound_height_invariance_and_dependence
  obtain ⟨g, hg⟩ := composition_of_relations_via_group_element_holds _ Z z _ 0 height_product_bound_height_invariance_and_dependence one_point_weighted_sum_probabilistic_independence_bounds
  have hoff : bounded_prime_predicate (transformed_process g (primrec_fst_of_tuple (scaled_valuation_on_sum_type u) V)) Z L.π := by
    unfold bounded_prime_predicate at hg ⊢
    linarith
  have weighted_monomial_function : L.S.compatible_family_truncated_gauge_approximation V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (carry_property_2 V z₂ L.x hVc).1 L.S h_theta_param.tower_one_lower_bound P hP
    exact ⟨E, encoding_monotone_in_cost_proof _ V E _ _ hE h_exp_bound_21⟩
  have hrep : L.S.multiplicative_homomorphism_structure V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (embedding_bounds_implies_sieve_2 L.S).mono h_representable le_rfl fun P hP hq => ?_
    exact (approx_implies_alias L.S P V _ a y _ _ hP hq).Z_satisfies_relation y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.normalized_squared_norm.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', h_witness_26⟩ :=
    finish L hL V Z (scaled_valuation_on_sum_type u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep weighted_monomial_function (fun α => hVc.1 α) hoff (scaled_valuation_multiset_identity u w)
    (by have := h_theta_param.card; rw [Fintype.card_sum] at this; omega) h_theta_param.sum
  refine ⟨y', hy', (embedding_bounds_implies_sieve_2 L.S).mono h_witness_26 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (approx_implies_alias L.S P Z _ a y' _ _ hP hq).Z_satisfies_relation y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
