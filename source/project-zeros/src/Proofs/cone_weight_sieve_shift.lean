module

public import Proofs.binomial_cone_transform
public import Proofs.gamma_bound_majorant
public import Proofs.cone_eval_mod_p
public import Proofs.transvection_scaled_matrix
public import Proofs.binomial_triangular_matrix
public import Proofs.cone_partition_integral
public import Proofs.zeta_frobenius_convergence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_weight_sieve_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def modular_form_with_two_exceptions (U : Set ℝ) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → option_int_type) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z (ℓ v) else 0


omit [Fact p.Prime] [W.IsDense] in
private theorem constructed_object_satisfies_condition (γ : ℝ → ℝ≥0) : modulus_growth_condition_sieve_constructions p (decreasing_scalar_cone_sequence r n γ) := by
  intro i j μ _
  simp only [decreasing_scalar_cone_sequence, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

omit [Fact p.Prime] [W.IsDense] in
private theorem property_of_cone_weight_sieve_properties_3 (γ : ℝ → ℝ≥0) : modulus_growth_condition_sieve_constructions p (constant_scalar_cone_sequence r n γ) := by
  intro _ j μ _
  simp [constant_scalar_cone_sequence]

omit [Fact p.Prime] [W.IsDense] in
private theorem property_of_cone_weight_sieve_properties_4 (γ : ℝ → ℝ≥0) : nonincreasing_in_index p (constant_scalar_cone_sequence r n γ) := by
  intro _ j μ _
  simp [constant_scalar_cone_sequence]

private theorem scalar_mul_preserves_condition_gl2_action_invariance {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (k : ℕ) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

private theorem open_subset_x (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) :
    all_satisfy_predicate n (decreasing_scalar_cone_sequence r n (combined_subspace U)) := fun _ =>
  scalar_mul_preserves_condition_gl2_action_invariance (additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.measurable_set_condition_cone_partition_and_integral_bounds hW hUo.measurableSet hUI le_rfl) _

private theorem reverse_shift_is_valid (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) :
    all_satisfy_predicate n (constant_scalar_cone_sequence r n (combined_subspace U)) := fun _ =>
  scalar_mul_preserves_condition_gl2_action_invariance (additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.measurable_set_condition_cone_partition_and_integral_bounds hW hUo.measurableSet hUI le_rfl) _

private theorem forward_plus_reverse_shift_decomposition (γ : ℝ → ℝ≥0) : decreasing_scalar_cone_sequence r n γ + decreasing_scalar_cone_sequence r n γ ∘ Fin.rev = constant_scalar_cone_sequence r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, decreasing_scalar_cone_sequence, constant_scalar_cone_sequence, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega

private theorem reverse_shift_plus_forward_decomposition (γ : ℝ → ℝ≥0) : decreasing_scalar_cone_sequence r n γ ∘ Fin.rev + decreasing_scalar_cone_sequence r n γ = constant_scalar_cone_sequence r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, decreasing_scalar_cone_sequence, constant_scalar_cone_sequence, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega


omit [Fact p.Prime] [W.IsDense] in
private theorem zero_scalar_mul_eq_id (x : Fin (r + 1) → ZMod (p ^ n)) : binomial_power_matrix ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [binomial_power_matrix, at_zero_is_one]

private theorem cone_additive_on_valid_elements {a b : mono_data r} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b)
    {F : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n (a + b) F = additive_combinatorics_sieve.Cone.cone_module_from_family S n a F ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n b F := by
  have h := cone_eval_additive S ha hb hF (some 0)
  simp only [cone_family_by_option_int, cone_with_integer_shift, zero_scalar_mul_eq_id] at h
  exact h

private theorem cone_shift_symmetry (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    {F : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) F ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev) F =
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (constant_scalar_cone_sequence r n (combined_subspace U)) F ∧
      additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev) F ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) F =
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (constant_scalar_cone_sequence r n (combined_subspace U)) F := by
  have hU := open_subset_x (n := n) (r := r) hW hUo hUI
  have u_r_nonneg : all_satisfy_predicate n (decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  constructor
  · rw [← cone_additive_on_valid_elements S hU u_r_nonneg hF, forward_plus_reverse_shift_decomposition]
  · rw [← cone_additive_on_valid_elements S u_r_nonneg hU hF, reverse_shift_plus_forward_decomposition]

open Matrix in
private theorem cone_distinct_valuation_box_sum (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    {u v : option_int_type} (huv : u.mk_word p ≠ v.mk_word p) :
    cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z u ⊞₂ cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z v = cone_with_integer_shift S n (constant_scalar_cone_sequence r n (combined_subspace U)) Z 0 := by
  have hU := open_subset_x (n := n) (r := r) hW hUo hUI
  have u_r_nonneg : all_satisfy_predicate n (decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  have hV := reverse_shift_is_valid (n := n) (r := r) hW hUo hUI
  have hfU := constructed_object_satisfies_condition (p := p) (r := r) (n := n) (combined_subspace U)
  have ball_subset_x := finsupp_weight_graded_submodule.reverse_preserves_property hfU
  rcases u with _ | a <;> rcases v with _ | b
  · exact absurd rfl huv
  ·
    obtain ⟨T₂, h1, iterated_tower_bounds_2, t2_right_inverse⟩ := left_inverse_triangular r (b : ZMod (p ^ n))
    have hF := finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds (b : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ binomial_power_matrix (b : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [binomial_power_matrix, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z none =
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev) fun ω => binomial_power_matrix (b : ZMod (p ^ n)) (Z ω) := by
      show additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact block_triangular_id_preserves_cone_count S u_r_nonneg ball_subset_x iterated_tower_bounds_2 t2_right_inverse hF
    rw [hx]
    show _ ⊞₂ additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) (fun ω => binomial_power_matrix (b : ZMod (p ^ n)) (Z ω)) = _
    rw [(cone_shift_symmetry S hW hUo hUI hF).2]
    exact cone_eval_integer_shift_trivial S hV (property_of_cone_weight_sieve_properties_4 _) one_point_weighted_sum_probabilistic_independence_bounds b
  ·
    obtain ⟨T₂, h1, iterated_tower_bounds_2, t2_right_inverse⟩ := left_inverse_triangular r (a : ZMod (p ^ n))
    have hF := finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds (a : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ binomial_power_matrix (a : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [binomial_power_matrix, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z none =
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev) fun ω => binomial_power_matrix (a : ZMod (p ^ n)) (Z ω) := by
      show additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact block_triangular_id_preserves_cone_count S u_r_nonneg ball_subset_x iterated_tower_bounds_2 t2_right_inverse hF
    rw [hx]
    show additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) (fun ω => binomial_power_matrix (a : ZMod (p ^ n)) (Z ω)) ⊞₂ _ = _
    rw [(cone_shift_symmetry S hW hUo hUI hF).1]
    exact cone_eval_integer_shift_trivial S hV (property_of_cone_weight_sieve_properties_4 _) one_point_weighted_sum_probabilistic_independence_bounds a
  ·
    have hab : ((a : ℤ) : ZMod p) ≠ (b : ZMod p) := fun h => huv (by simp [option_int_type.mk_word, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, analytic_approx, h_t2_bound, iterated_tower_bounds_2, t2_right_inverse⟩ :=
      lu_decomposition r (a : ZMod (p ^ n)) (b : ZMod (p ^ n)) (scaled_matrix_cone_invariance.distinct_zmod_diff_is_unit hab)
    have hF := finsupp_weight_graded_submodule.unit_matrix_preserves_nonvanishing one_point_weighted_sum_probabilistic_independence_bounds hC
    have matrix_dim : (fun ω => binomial_power_matrix (b : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [binomial_power_matrix, h1, Matrix.mulVec_mulVec]
    have idempotent_commutes_with_a : (fun ω => binomial_power_matrix (a : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [Matrix.mulVec_mulVec, ← h2]
      rfl
    have weighted_assignment_eval : cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z (some b) = additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) fun ω => C *ᵥ Z ω := by
      show additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) (fun ω => binomial_power_matrix (b : ZMod (p ^ n)) (Z ω)) = _
      rw [matrix_dim]
      exact block_triangular_unit_preserves_cone_count S hU hfU analytic_approx h_t2_bound hF
    have xa : cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z (some a) =
        additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U) ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
      show additive_combinatorics_sieve.Cone.cone_module_from_family S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) (fun ω => binomial_power_matrix (a : ZMod (p ^ n)) (Z ω)) = _
      rw [finsupp_weight_graded_submodule.cone_reindex_invariance S hU (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _), idempotent_commutes_with_a]
      exact block_triangular_id_preserves_cone_count S u_r_nonneg ball_subset_x iterated_tower_bounds_2 t2_right_inverse hF
    rw [xa, weighted_assignment_eval, (cone_shift_symmetry S hW hUo hUI hF).2, ← block_triangular_unit_preserves_cone_count S hV (property_of_cone_weight_sieve_properties_3 _) analytic_approx h_t2_bound hF, ← matrix_dim]
    exact cone_eval_integer_shift_trivial S hV (property_of_cone_weight_sieve_properties_4 _) one_point_weighted_sum_probabilistic_independence_bounds b

omit [W.IsDense] in
private theorem sum_over_two_point_support {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {z : OnePoint (ZMod p) → M.F} {v₁ v₂ : OnePoint (ZMod p)}
    (h₁₂ : v₁ ≠ v₂) {N : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∈ N) (h₂ : v₂ ∈ N)
    (h0 : ∀ v ∈ N, v ≠ v₁ → v ≠ v₂ → z v = 0) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N z s = z v₁ ⊞₂ z v₂ := by
  classical
  unfold fibonacci_map_zmod_p
  have hinj := (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective
  have hg : ∀ v, z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (onepoint_embedding_zmodp_to_k p v)) = z v := fun v => by
    rw [Function.leftInverse_invFun hinj v]
  rw [sum_subset_zero_ext (p := p) (z := fun w => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w)) (s := onepoint_embedding_zmodp_to_k p s)
    (N := {onepoint_embedding_zmodp_to_k p v₁, onepoint_embedding_zmodp_to_k p v₂}) (N' := N.map (onepoint_embedding_zmodp_to_k p)) ?_ ?_]
  · rw [sum_pair_2 (p := p) (z := fun w => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w)) (s := onepoint_embedding_zmodp_to_k p s)
      (hinj.ne h₁₂)]
    simp only [hg]
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_map_of_mem _ h₁
    · exact Finset.mem_map_of_mem _ h₂
  · intro w hw hwn
    obtain ⟨v, boolean_component_weight, rfl⟩ := Finset.mem_map.1 hw
    rw [hg]
    refine h0 v boolean_component_weight (fun e => hwn ?_) (fun e => hwn ?_) <;> simp [e]

open Classical in
theorem extended_sum_equals_combined_shift_cone (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ open_interval_one_to_p p) {lam : ℝ≥0} (valid_encoding_cond : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))}
    (h₁ : v₁ ∉ K) (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v)
    (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p (insert v₁ (insert v₂ K)) (modular_form_with_two_exceptions S U Z v₁ v₂ ℓ) s = cone_with_integer_shift S n (constant_scalar_cone_sequence r n (combined_subspace U)) Z 0 := by
  have kernel_nonzero_2 : ∀ v ∈ insert v₁ (insert v₂ K), v ≠ v₁ → v ≠ v₂ → modular_form_with_two_exceptions S U Z v₁ v₂ ℓ v = 0 :=
    fun v _ e1 e2 => by simp [modular_form_with_two_exceptions, e1, e2]
  rw [sum_over_two_point_support h₁₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) kernel_nonzero_2 s]
  have e1 : modular_form_with_two_exceptions S U Z v₁ v₂ ℓ v₁ = cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z (ℓ v₁) := by simp [modular_form_with_two_exceptions]
  have e2 : modular_form_with_two_exceptions S U Z v₁ v₂ ℓ v₂ = cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z (ℓ v₂) := by simp [modular_form_with_two_exceptions]
  rw [e1, e2]
  exact cone_distinct_valuation_box_sum S hW one_point_weighted_sum_probabilistic_independence_bounds hUo hUI (by rw [hℓ, hℓ]; exact h₁₂)

end spectral_character_approximation.cone_evaluation_bounds.cone_weight_sieve_properties
