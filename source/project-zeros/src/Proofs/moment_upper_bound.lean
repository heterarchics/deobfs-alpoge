module

public import Proofs.binomial_cone_transform
public import Proofs.cone_approximation_bounds_3
public import Proofs.cone_eval_mod_p
public import Proofs.mollifier_step_functions
public import Proofs.modular_approximation_bounds
public import Proofs.cone_module_rational_approx
public import Proofs.cone_algebra_closure
public import Proofs.cone_construction_properties
public import Proofs.binomial_triangular_matrix
public import Proofs.scaled_construction_bounds
public import Proofs.measure_scaled_identity
public import Proofs.elementary_shear_lattice
public import Proofs.fiber_uniform_random
public import Proofs.scaled_convex_hull

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.moment_inequality_stabilizer

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

open Classical in
theorem higher_moments_upper_bound (S : zeta_measure_structure D) (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b β)) (hc : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ open_interval_one_to_p p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K modular_forms_units_bounds : 𝔅 → mono_data r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (remainder_containment : ∀ β i j μ, modular_forms_units_bounds β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (h_one_le_nu : ν (OnePoint.some 1) = 1) (h_nu_bound_2 : ν (OnePoint.some 2) = 2)
    (h_growth_bound_2 : ν (OnePoint.some 3) = 3) (s : ℤ) (β : 𝔅) :
    norm_from_origin (cone_with_integer_shift S n ((3 * a) • modular_forms_units_bounds β) (fun ω => Z ω β) s) ^ 2 ≤ inner_product_form (fibonacci_map_zmod_p p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
                     (fun v => span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) (cone_with_integer_shift S n ((3 * a) • modular_forms_units_bounds β) (fun ω => Z ω β) s) := by
  classical
  have contrapositive_vanishing_witt_vector : K = fun β => weight_function_linear r (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => hK β i j μ
  have h_units_bounds : modular_forms_units_bounds = fun β => weight_function_adjusted r a (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => remainder_containment β i j μ
  subst contrapositive_vanishing_witt_vector h_units_bounds
  obtain ⟨N, hN⟩ : ∃ N : Finset (OnePoint (ZMod p)), N = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} :=
    ⟨_, rfl⟩
  rw [← hN]
  have opaque_proposition_trivial_proof : ∀ β', all_satisfy_predicate n (a • weight_function_linear r (b β') (c β')) := fun β' =>
    spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_convex_hull_decomposition.scaled_convex_hull_membership a (hb β') (hc β')
  have hσ : all_satisfy_predicate n ((3 * a) • weight_function_adjusted r a (b β) (c β)) :=
    spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_convex_hull_decomposition.ternary_scaled_combination_property ha (hb β) (hc β) (hb01 β) fun j μ h => (hbs β j μ h).2
  have h_cov_result : nondecreasing_with_shifted_j p ((3 * a) • weight_function_adjusted r a (b β) (c β)) :=
    scaled_construction_property_preservation.scaled_triple_construction_property r ha (hb β) (hb01 β) (fun j μ h => (hbs β j μ h).2) (hcb β)
  have h_analytic_action_5 : uniform_random_variable fun ω => Z ω β := scaled_construction_property_preservation.fiberwise_independent one_point_weighted_sum_probabilistic_independence_bounds β
  have hlift : ∀ v : OnePoint (ZMod p), ∃ w : option_int_type, w.mk_word p = v := by
    intro v
    induction v using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe k => exact ⟨some ((k.val : ℕ) : ℤ), by simp only [option_int_type.mk_word, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  choose lift hlift using hlift
  obtain ⟨ℓ, h_lift_sum⟩ : ∃ ℓ : OnePoint (ZMod p) → option_int_type, ℓ = fun v => if v ∈ N then some (ν v) else lift v :=
    ⟨_, rfl⟩
  obtain ⟨y, h_y_def_2⟩ : ∃ y : OnePoint (ZMod p) → mono_data r,
      y = fun v => if v ∈ N then a • weight_function_linear r (b β) (c β) else 0 := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then
      span_of_finset_pairwise (Finset.univ.erase β) (fun β' => cone_with_integer_shift S n (a • weight_function_linear r (b β') (c β')) (fun ω => Z ω β') (ν v))
      else span_of_finset_pairwise Finset.univ (fun β' => cone_with_integer_shift S n (a • weight_function_linear r (b β') (c β')) (fun ω => Z ω β') (ν v)) :=
    ⟨_, rfl⟩
  have hℓ : ∀ v, (ℓ v).mk_word p = v := by
    intro v
    rw [h_lift_sum]
    dsimp only
    split_ifs with boolean_component_weight
    · rw [hN] at boolean_component_weight
      simp only [Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
      rcases boolean_component_weight with rfl | rfl | rfl
      · rw [h_one_le_nu]; simp [option_int_type.mk_word]
      · rw [h_nu_bound_2]; simp [option_int_type.mk_word]
      · rw [h_growth_bound_2]; simp [option_int_type.mk_word]
    · exact hlift v
  have hy : ∀ v, all_satisfy_predicate n (y v) := by
    intro v
    rw [h_y_def_2]
    dsimp only
    split_ifs
    · exact opaque_proposition_trivial_proof β
    · exact scaled_construction_property_preservation.zero_function_satisfies_property n r
  have primitive_recursive_primitive_recursive_approximation_3 : ∀ v, modulus_growth_condition_sieve_constructions p (y v) := by
    intro v
    rw [h_y_def_2]
    dsimp only
    split_ifs
    · exact scaled_construction_property_preservation.scaled_construction_satisfies_property_p r a (b β) (c β)
    · exact scaled_construction_property_preservation.zero_satisfies_modulus_growth_condition r
  have sieve_nonzero_cond : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', ((3 * a) • weight_function_adjusted r a (b β) (c β)) i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    rw [h_y_def_2]
    dsimp only
    split_ifs
    · exact scaled_construction_property_preservation.scaled_construction_succ_bound r a (hb01 β) (fun j μ h => (hbs β j μ h).2.1) i l μ
    · simp
  have hu : ∀ v, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (u v) := by
    intro v
    rw [hu_def]
    dsimp only
    split_ifs
    · exact scaled_construction_property_preservation.finite_sum_has_property S one_point_weighted_sum_probabilistic_independence_bounds _ opaque_proposition_trivial_proof _ _
    · exact scaled_construction_property_preservation.finite_sum_has_property S one_point_weighted_sum_probabilistic_independence_bounds _ opaque_proposition_trivial_proof _ _
  have key := spectral_character_approximation.cone_evaluation_bounds.sum_lower_bound_approximation_cone_evaluation_bounds_3 S hW hn h_analytic_action_5 hσ h_cov_result N y (fun _ => (0 : mono_data r)) hy
    (fun _ => scaled_construction_property_preservation.zero_function_satisfies_property n r) (fun _ => scaled_construction_property_preservation.zero_satisfies_modulus_growth_condition r) sieve_nonzero_cond ℓ lift hℓ hlift
    (fun v _ => primitive_recursive_primitive_recursive_approximation_3 v) u hu (some s)
  have h_sum_elim_eq : (fun v => cone_family_by_option_int S n (y v) (fun ω => Z ω β) (ℓ v) ⊞₂
      cone_family_by_option_int S n ((fun _ => (0 : mono_data r)) v) (fun ω => Z ω β) (lift v) ⊞₂ u v) =
      fun v => span_of_finset_pairwise Finset.univ fun β' => cone_with_integer_shift S n (a • weight_function_linear r (b β') (c β')) (fun ω => Z ω β') (ν v) := by
    funext v
    rw [h_y_def_2, h_lift_sum, hu_def]
    dsimp only
    rw [scaled_construction_property_preservation.zero_polynomial_vanishes S _ h_analytic_action_5, op_zero_right]
    split_ifs with boolean_component_weight
    · exact (scaled_construction_property_preservation.finite_sum_split S one_point_weighted_sum_probabilistic_independence_bounds _ opaque_proposition_trivial_proof β (ν v)).symm
    · rw [scaled_construction_property_preservation.zero_polynomial_vanishes S _ h_analytic_action_5, midpoint_zero_left]
  have kernel_nonzero_2 : ∀ x z : ℕ, x < p → z < p → x ≠ z → ((x : ℕ) : ZMod p) ≠ (z : ZMod p) := by
    intro x z hx hz hxz h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] at h
    exact hxz h
  have h3 : N.card = 3 := by
    rw [hN]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h
      have := kernel_nonzero_2 1 2 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := kernel_nonzero_2 1 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := kernel_nonzero_2 2 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
  have hsum : ∑ v ∈ N, (cone_pairing_sum p n (y v) ((3 * a) • weight_function_adjusted r a (b β) (c β)) +
      cone_pairing_sum_reversed p n (0 : mono_data r) ((3 * a) • weight_function_adjusted r a (b β) (c β))) =
      3 * cone_pairing_sum p n (a • weight_function_linear r (b β) (c β)) ((3 * a) • weight_function_adjusted r a (b β) (c β)) := by
    have hcg : ∀ v ∈ N, cone_pairing_sum p n (y v) ((3 * a) • weight_function_adjusted r a (b β) (c β)) +
        cone_pairing_sum_reversed p n (0 : mono_data r) ((3 * a) • weight_function_adjusted r a (b β) (c β)) =
        cone_pairing_sum p n (a • weight_function_linear r (b β) (c β)) ((3 * a) • weight_function_adjusted r a (b β) (c β)) := by
      intro v boolean_component_weight
      rw [h_y_def_2]
      dsimp only
      rw [if_pos boolean_component_weight, scaled_construction_property_preservation.cone_pairing_sum_reversed_at_zero_is_zero, add_zero]
    rw [Finset.sum_congr rfl hcg, Finset.sum_const, h3, nsmul_eq_mul]
    norm_num
  have hL : norm_from_origin (cone_with_integer_shift S n ((3 * a) • weight_function_adjusted r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 =
      ∑ v ∈ N, (cone_pairing_sum p n (y v) ((3 * a) • weight_function_adjusted r a (b β) (c β)) +
        cone_pairing_sum_reversed p n (0 : mono_data r) ((3 * a) • weight_function_adjusted r a (b β) (c β))) -
        weighted_cone_sum_cone_evaluation_bounds_3 p n ((3 * a) • weight_function_adjusted r a (b β) (c β)) := by
    rw [hsum, scaled_construction_property_preservation.triple_scaled_identity ha (hb β) (hc β) (hb01 β) (hbs β)]
    rw [← spectral_character_approximation.cone_evaluation_bounds.cross_eval_same_residue S hσ hσ h_analytic_action_5 (some s)]
    show _ = inner_product_form (cone_with_integer_shift S n _ (fun ω => Z ω β) s) (cone_with_integer_shift S n _ (fun ω => Z ω β) s)
    unfold inner_product_form
    rw [dist_self]
    ring
  calc _ = _ := hL
    _ ≤ _ := key
    _ = _ := by rw [h_sum_elim_eq]; rfl

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.moment_inequality_stabilizer

