module

public import Proofs.exponential_bound_transformed_pair
public import Proofs.kernel_product_embedding

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.cost_structure
variable {H : weighted_labeling_data} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem box_sum_three_term_comm (A B C : cost_structure H K) : (A ⊞ B ⊞ C).approximation_data_structure_inner_product_convergence (B ⊞ A ⊞ C) :=
  .approx_intro (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem Le.iterate {A B C : cost_structure H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (power_two_le_n (Fin n) A ⊞ C) (power_two_le_n (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (approximation_data_structure_inner_product_convergence.Le_add_right (A := power_two_le_n (Fin 0) A) (B := power_two_le_n (Fin 0) B) (.approx_intro (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : Le F h s G (c ^ n * c) (A ⊞ power_two_le_n (Fin n) A ⊞ C) (B ⊞ power_two_le_n (Fin n) B ⊞ C) :=
      (((ih.le_add_left_2 A hn hG).Le_of_dominating_right (box_sum_three_term_comm _ _ _) hn hG).trans (h₁.le_add_left_2 _ hc hG) hn).Le_of_dominating_right
        (box_sum_three_term_comm _ _ _) hn' hG
    rw [pow_succ]
    refine ((product_structure_embedding A _ (finSuccEquiv n).injective).Le_add_right C).Le_of_dominating_left ?_ hG
    refine ((option_j_embedding_left A).Le_add_right C).Le_of_dominating_left ((approx_add_assoc_left _ _ _).Le_of_dominating_left ?_ hG) hG
    refine Le.Le_of_dominating_right ?_ ((product_structure_embedding B _ (finSuccEquiv n).symm.injective).Le_add_right C) hn' hG
    exact (step.Le_of_dominating_right (approx_add_assoc_right _ _ _) hn' hG).Le_of_dominating_right ((option_j_embedding_right B).Le_add_right C) hn' hG

variable [Nonempty K] {Y : cost_structure H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem step_right_continuous (k₀ : K) (hY : (int_valuation H K).approximation_data_structure_inner_product_convergence Y) (hg : Y.ex F h h h ≤ (Y.sub_2 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (exp_pi_r_log2_over_g R G ^ 2) (int_valuation H K ⊞ (Y.sub_2 J).extend_by_finite_type K) ((Y.sub_2 J ⊞ (scaled_base_point H k₀ g).extend_by_finite_type K) ⊞ (Y.sub_2 J).extend_by_finite_type K) := by
  have hc : 0 ≤ exp_pi_r_log2_over_g R G ^ 2 := sq_nonneg _
  have h0 : (Y.flat_instance_construction h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((ex_lower_bound_by_cardinality F hh hh.le).trans (hY.ex_upper_bound_probabilistic_independence_bounds_2 F hh)).trans_eq (ite_eq_left e))
  have boolean_component_weight : Y.ex F h h h ≤ (Y.sub_2 J ⊞ scaled_base_point H k₀ g).ex F h h h :=
    hg.trans (ex_single_point_evaluation F k₀ g hh ▸ exterior_measure_sum_superadditive F (Y.sub_2 J) (scaled_base_point H k₀ g) hh le_rfl)
  have h1 : Le F h s G (exp_pi_r_log2_over_g R G ^ 2) (Y.extend_by_finite_type K) ((scaled_base_point H k₀ g).extend_by_finite_type K ⊞ (Y.sub_2 J).extend_by_finite_type K) :=
    ((le_comparison_under_bound F h0 boolean_component_weight hG hh hR hd).Le_of_dominating_right (extend_preserves_join_inequality _ _) hc hG).Le_of_dominating_right (approx_add_comm _ _) hc hG
  have h2 := (iterated_frobenius Y J hG).trans (h1.Le_add_right (Y.sub_2 J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.Le_add_right _).Le_of_dominating_left ((h2.Le_of_dominating_right (approx_add_comm _ _) hc hG).Le_of_dominating_right (approx_add_assoc_right _ _ _) hc hG) hG

theorem module_morphism_id (hY : (int_valuation H K).approximation_data_structure_inner_product_convergence Y) (hg : Y.ex F h h h ≤ (Y.sub_2 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (exp_pi_r_log2_over_g R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.sub_2 J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.sub_2 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h_min_spec : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.height_upper_bound_flat_instance_coproduct_construction hh.le hs hR hd).trans hG
  have key := (step_right_continuous (s := s) k₀ hY hg h_min_spec hh hR hd).iterate (sq_nonneg _) h_min_spec (n + 1) ((Y.sub_2 J).extend_by_finite_type K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (power_two_le_n (Fin (n + 1)) (int_valuation H K)).ex F h s G := by
    rw [ex_scaling_by_cardinality F _ h_min_spec hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (ex_lower_bound_by_cardinality F h_min_spec (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := ex_submultiplicative_bound (K := K) F (Y.sub_2 J) h_min_spec hs
  have hp := ex_submultiplicative_bound (K := K) F (scaled_base_point H k₀ g) h_min_spec hs
  rw [ex_single_point_evaluation F k₀ g h_min_spec] at hp
  have hX := (exterior_measure_sum_subadditive F (Y.sub_2 J) ((scaled_base_point H k₀ g).extend_by_finite_type K) h_min_spec hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← ex_scaling_by_cardinality F _ h_min_spec hh.le, hcard] at hC
  refine low.trans ((((approx_le_add_right _ _).ex_upper_bound_probabilistic_independence_bounds_2 F h_min_spec).trans ((approx_le_add_right _ _).ex_upper_bound_probabilistic_independence_bounds_2 F h_min_spec)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (exterior_measure_sum_subadditive F _ _ h_min_spec hV).trans ((add_le_add (exterior_measure_sum_subadditive F _ _ h_min_spec hV) le_rfl).trans ?_)
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.cost_structure
