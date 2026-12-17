module
public import Proofs.binomial_cone_transform
public import Proofs.gamma_bound_majorant
public import Proofs.teichmuller_rep_linear_map
public import Proofs.separated_section
public import Proofs.conditional_hash_evaluation
public import Proofs.cone_sequence_construction
public import Proofs.finite_product_relation
public import Proofs.scaling_cone_decomposition
public import Proofs.cone_separation_identity
public import Proofs.normed_cone_bilinear_form
public import Proofs.vanishing_separation_property
public import Proofs.open_subset_separation_property

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}

def embedding_zmod_evaluation (ι : ℕ ↪ ℕ) (r : ℕ) : product_finite_type → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0) ω

def construction_cone_evaluation_bounds_3 (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (ℓ : OnePoint (ZMod p) → option_int_type)
    (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : W.M.F :=
  cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (embedding_zmod_evaluation ι r) (ℓ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) s)) ⊞₂
    ((r : ℝ≥0) / 2) • S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → option_int_type}

omit [W.IsDense] in
theorem zero_maps_to_zero_cone_evaluation_bounds_3 : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  simp [onepoint_embedding_zmodp_to_k]

omit [W.IsDense] in
theorem embedding_one : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by
  simp [onepoint_embedding_zmodp_to_k]

omit [W.IsDense] in
theorem embedding_infinity : onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl

omit [W.IsDense] in
theorem eval_at_one_point_commutes_with_lift (s : OnePoint (ZMod p)) :
    construction_cone_evaluation_bounds_3 S U lam ι r ℓ (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) = cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ s) := by
  unfold construction_cone_evaluation_bounds_3
  rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective s]
  rfl

theorem constructed_object_satisfies_property_cone_evaluation_bounds_3 (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) : separated_section_structure p (construction_cone_evaluation_bounds_3 S U lam ι r ℓ) := by
  classical
  have hb := cone_separation_and_measure.open_subset_x (r := r) hW hUo hUI
  refine ⟨fun s s' h => ?_, fun s => ?_⟩
  · rw [eval_at_one_point_commutes_with_lift, eval_at_one_point_commutes_with_lift]
    exact cone_separation_and_measure.cone_separation_property_cone_separation_and_measure S hW hUo hUI h_theta_param_2 (by rw [hℓ, hℓ]; exact h)
  · have hN : ({((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)), OnePoint.infty} :
          Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) =
        ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
          Finset (OnePoint (ZMod p))).map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) := by
      simp [Finset.map_insert, zero_maps_to_zero_cone_evaluation_bounds_3, embedding_one, embedding_infinity]
    rw [hN, eval_at_one_point_commutes_with_lift]
    rw [sum_congr_probabilistic_independence_bounds (p := p) (z := construction_cone_evaluation_bounds_3 S U lam ι r ℓ)
      (z' := fun w => cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w)))
      (h := fun w hw => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
        rw [eval_at_one_point_commutes_with_lift, Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective v])]
    have h_le_two_s_minus_t := (S.triple_property_of_approximation (ι := ι) h_theta_param_2 0 (r + 1)).1.symm
    have e := sum_add_smul_eq (p := p)
      (N := ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p))
      (z := fun w => cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (cone_separation_and_measure.index_split ι r) (ℓ (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w)))
      (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) h_le_two_s_minus_t (fun w _ => cone_separation_and_measure.open_set_relation_iteration S hW hUo hUI h_theta_param_2 _)
      (fun _ => (r : ℝ≥0) / 2)
    refine e.trans ?_
    have height_zero_one_bound_2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
    have h0 : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h1 : ((1 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h2 := conditional_hash_evaluation_formula S hW le_rfl (cone_separation_and_measure.construction_cone_separation_and_measure_2 (ι := ι)) hUo hUI h_theta_param_2 hb cone_separation_and_measure.construction_cone_separation_and_measure_3
      cone_separation_and_measure.nnreal_construction cone_separation_and_measure.vanishes_outside_U height_zero_one_bound_2 h0 h1 ℓ hℓ s
    have main_result_with_hypotheses_padic_matrix_lie_algebra : conditional_hash_construction S U (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (cone_separation_and_measure.index_split ι r) ((0 : ZMod p) : OnePoint (ZMod p))
        ((1 : ZMod p) : OnePoint (ZMod p)) ℓ = fun v => cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (cone_separation_and_measure.index_split ι r) (ℓ v) := by
      funext v; unfold conditional_hash_construction; split_ifs <;> rfl
    rw [main_result_with_hypotheses_padic_matrix_lie_algebra] at h2
    have hc : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp
    show fibonacci_map_zmod_p p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
      (fun v => cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (cone_separation_and_measure.index_split ι r) (ℓ v)) s ⊞₂ _ = _
    rw [h2, Finset.card_singleton, Nat.cast_one, one_smul]
    simp only [Finset.sum_const, Finset.card_map, hc, nsmul_eq_mul, Nat.cast_ofNat]
    exact cone_separation_and_measure.shift_pt_simp S hW hUo hUI h_theta_param_2 _

theorem norm_squared_identity_cone_evaluation_bounds_3 (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) (s : OnePoint (ZMod p)) :
    norm_from_origin (construction_cone_evaluation_bounds_3 S U lam ι r ℓ (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)) ^ 2 = (∑ i, density_x r i ^ 2) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  rw [eval_at_one_point_commutes_with_lift]
  exact cone_separation_and_measure.squared_norm_general_construction S hW hUo hUI h_theta_param_2 _

theorem pairwise_separation_implies_membership (hℓ : ∀ v, (ℓ v).mk_word p = v) {y : W.M.F}
    (hk : ∀ u v : OnePoint (ZMod p), u ≠ v →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ u)) (cone_separation_and_measure.def_height_bounds_and_constructions_3 S U lam ι r (ℓ v)) y) :
    triple_collinearity (construction_cone_evaluation_bounds_3 S U lam ι r ℓ) y := by
  unfold triple_collinearity
  rw [← zero_maps_to_zero_cone_evaluation_bounds_3, ← embedding_one, ← embedding_infinity, eval_at_one_point_commutes_with_lift, eval_at_one_point_commutes_with_lift, eval_at_one_point_commutes_with_lift]
  exact ⟨hk _ _ (by simp), hk _ _ (by simp), hk _ _ (by simp)⟩

theorem vanishing_coefficient_membership (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {a : mono_data r} (ha : all_satisfy_predicate 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0)
    (v : option_int_type) : triple_collinearity (construction_cone_evaluation_bounds_3 S U lam ι r ℓ) (cone_family_by_option_int S 1 a (embedding_zmod_evaluation ι r) v) :=
  pairwise_separation_implies_membership S hℓ fun u w h =>
    cone_separation_and_measure.separation_under_vanishing_condition S hW hUo hUI h_theta_param_2 (by rw [hℓ, hℓ]; exact h) ha haU v

theorem neighborhood_membership (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {y : W.M.F} (hy : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).twisted_all_steps_in_complement W y) :
    triple_collinearity (construction_cone_evaluation_bounds_3 S U lam ι r ℓ) y :=
  pairwise_separation_implies_membership S hℓ fun u w h =>
    cone_separation_and_measure.separation_under_open_subset S hW hUo hUI h_theta_param_2 (by rw [hℓ, hℓ]; exact h) hy

end spectral_character_approximation.cone_evaluation_bounds
