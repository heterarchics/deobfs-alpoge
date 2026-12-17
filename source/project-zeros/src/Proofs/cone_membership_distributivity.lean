module
public import Proofs.weight_function_validity
public import Proofs.limiting_density_stabilization
public import Proofs.inner_product_boxplus_ops
public import Proofs.inner_product_normed_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (B : admissible_data_probabilistic_independence_bounds p M)

theorem cone_membership_via_cover {y : M.F} (hy : ∀ γ, measurable_bdd_above_on_Ico p γ → nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y) (σ : ℝ → OnePoint (ZMod p)) :
    bounded_pairwise_condition (approx_set_construction B σ) y := by
  intro q hq
  have h_le_two_s_minus_t := (approx_set_is_approx B σ).top_relation q hq
  rcases hq with ⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩
  · have height_zero_one_bound_2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
    obtain ⟨hV, hV'⟩ := v_vprime_decomposition_lipschitz_homomorphism_fiber_function B ha height_zero_one_bound_2
    refine additive_on_inverse_pair h_le_two_s_minus_t ?_ ?_
    · change 0 ≤ inner_product_form y (V B a)
      rw [hV]
      exact nonneg_addition_preserves_nonneg (hy a ha _).1 (hy a ha _).1
    · change 0 ≤ inner_product_form y (V' B a)
      rw [hV']
      exact nonneg_addition_preserves_nonneg (hy a ha _).2 (hy a ha _).2
  · exact additive_on_inverse_pair h_le_two_s_minus_t (hy b hb t).1 (hy b hb (one_point_swap_infinity_and_zero t)).2

theorem cone_eval_membership {b : ℝ → ℝ≥0} (hb : measurable_bdd_above_on_Ico p b) (v : OnePoint (ZMod p)) :
    integral_step_def B b v ∈ special_inverse_set (approx_set_construction B fun _ => v) :=
  (approx_set_is_approx B _).above_mem_C (n' := hyp B b (one_point_swap_infinity_and_zero v)) (Or.inr ⟨b, v, hb, fun _ _ => rfl, rfl⟩)

theorem cone_volume_membership {a : ℝ → ℝ≥0} (ha : measurable_bdd_above_on_Ico p a) (σ : ℝ → OnePoint (ZMod p)) :
    V B a ∈ special_inverse_set (approx_set_construction B σ) :=
  (approx_set_is_approx B σ).above_mem_C (n' := V' B a) (Or.inl ⟨a, ha, rfl⟩)

theorem block_2 {a b d c : ℝ → ℝ≥0} (ha : measurable_bdd_above_on_Ico p a) (hb : measurable_bdd_above_on_Ico p b) (hd : measurable_bdd_above_on_Ico p d)
    (hc : measurable_bdd_above_on_Ico p c) (ω β : ℝ≥0) {y : M.F} (hy : ∀ γ, measurable_bdd_above_on_Ico p γ → nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y) (v : OnePoint (ZMod p)) :
    (integral_step_def B (ω • a + d) v ⊞₂ V B (β • b + c)) ⊞₂ y =
      (ω • integral_step_def B a v ⊞₂ β • V B b) ⊞₂ ((integral_step_def B d v ⊞₂ V B c) ⊞₂ y) := by
  have hC := (approx_set_is_approx B (fun _ => v)).is_cone_projection_closure
  have h1 : integral_step_def B (ω • a + d) v = ω • integral_step_def B a v ⊞₂ integral_step_def B d v := by
    show B.F (ω • a + d) (one_point_to_finsupp v) = ω • B.F a (one_point_to_finsupp v) ⊞₂ B.F d (one_point_to_finsupp v)
    rw [B.f_map_add (ha.smul ω) hd (one_point_embedding_nonzero v), B.f_map_smul ha ω (one_point_embedding_nonzero v)]
  have h2 : V B (β • b + c) = β • V B b ⊞₂ V B c := by
    rw [V_add B (hb.smul β) hc, V_smul_scalar B hb β]
  have x1 : ω • integral_step_def B a v ∈ special_inverse_set (approx_set_construction B fun _ => v) := hC.smul ω _ (cone_eval_membership B ha v)
  have c0_prime_bound : integral_step_def B d v ∈ special_inverse_set (approx_set_construction B fun _ => v) := cone_eval_membership B hd v
  have derivation_pair_in_closure : β • V B b ∈ special_inverse_set (approx_set_construction B fun _ => v) := hC.smul β _ (cone_volume_membership B hb _)
  have total_scale : V B c ∈ special_inverse_set (approx_set_construction B fun _ => v) := cone_volume_membership B hc _
  rw [h1, h2]
  have h4 : ω • integral_step_def B a v ⊞₂ integral_step_def B d v ⊞₂ (β • V B b ⊞₂ V B c) =
      ω • integral_step_def B a v ⊞₂ β • V B b ⊞₂ (integral_step_def B d v ⊞₂ V B c) := by
    rw [hC.associativity_x x1 c0_prime_bound (hC.box _ derivation_pair_in_closure _ total_scale), ← hC.associativity_x c0_prime_bound derivation_pair_in_closure total_scale, op_commutativity (integral_step_def B d v) (β • V B b),
      hC.associativity_x derivation_pair_in_closure c0_prime_bound total_scale, ← hC.associativity_x x1 derivation_pair_in_closure (hC.box _ c0_prime_bound _ total_scale)]
  rw [h4]
  exact special_inverse_set.associativity_x (hC.box _ x1 _ derivation_pair_in_closure) (special_inverse_set.phi_from_scaled (hC.box _ c0_prime_bound _ total_scale)) (cone_membership_via_cover B hy _)

theorem cone_orthogonality_preservation {γ d c : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hd : measurable_bdd_above_on_Ico p d) (hc : measurable_bdd_above_on_Ico p c)
    (h_d_card_le : ∀ μ, γ μ * d μ = 0) (h_coeff_vanishes : ∀ μ, γ μ * c μ = 0) {y : M.F} (hy : ∀ γ, measurable_bdd_above_on_Ico p γ → nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ y)
    (v : OnePoint (ZMod p)) : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 B γ ((integral_step_def B d v ⊞₂ V B c) ⊞₂ y) := by
  have height_zero_one_bound_2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have moller_character_formula : ∀ μ, d μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact h_d_card_le μ
  have hc0 : ∀ μ, c μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact h_coeff_vanishes μ
  refine nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3.box (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3.box (nonneg_pairing_v_element hd hγ moller_character_formula v) ?_) (hy γ hγ)
  rw [(v_vprime_decomposition_lipschitz_homomorphism_fiber_function B hc height_zero_one_bound_2).1]
  exact nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3.box (nonneg_pairing_v_element hc hγ hc0 _) (nonneg_pairing_v_element hc hγ hc0 _)

theorem cone_sum_zero_function (N : Finset (OnePoint (ZMod p))) : limiting_density N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((density_upper_bound_probabilistic_independence_bounds N _).trans (by simp)) (by positivity)

end additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
