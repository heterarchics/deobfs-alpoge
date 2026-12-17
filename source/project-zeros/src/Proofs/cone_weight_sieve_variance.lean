module

public import Proofs.binomial_cone_transform
public import Proofs.gamma_bound_majorant
import Proofs.cone_approximation_bounds_3
import Proofs.cone_eval_mod_p
import Proofs.cone_measure_pairing
import Proofs.step_function_approximation_2
import Proofs.good_regime_eventual_bounds
import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_weight_sieve_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def modified_weight_function_cone_weight_sieve_properties (U : Set ℝ) (a : mono_data r) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → option_int_type) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then cone_family_by_option_int S n (decreasing_scalar_cone_sequence r n (combined_subspace U)) Z (ℓ v) else cone_family_by_option_int S n a Z (ℓ v)

private theorem zero_is_good : all_satisfy_predicate n (0 : mono_data r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem zero_weight_function_property : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (0 : W.M.F) := ⟨∅, entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _⟩

private theorem zero_parameter_weight_vanishes (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : option_int_type) : cone_family_by_option_int S n (0 : mono_data r) Z v = 0 := by
  have h0 : (0 : mono_data r) = (0 : ℝ≥0) • (0 : mono_data r) := (_root_.zero_smul ℝ≥0 (0 : mono_data r)).symm
  rw [h0, linear_in_first_arg S zero_is_good 0 one_point_weighted_sum_probabilistic_independence_bounds v, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

private theorem zero_sieve_vanishes (b : mono_data r) : cone_pairing_sum_reversed p n (0 : mono_data r) b = 0 := by
  simp [cone_pairing_sum_reversed, cone_pairing_sum, additive_combinatorics_sieve.Cone.cross_sum_p_adic, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, inner_product_module_map_teichmuller]

private theorem scalar_mul_preserves_condition_gl2_action_invariance {f : ℕ → ℝ → ℝ≥0} (hf : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n f) (k : ℕ) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (k • f) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0 k f]
  exact additive_combinatorics_sieve.step_function_approximation.scalar_mul_preserves_bound hf _

private theorem cone_scaled_sum_decomposition {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) {f : ℕ → ℝ → ℝ≥0} (hfU : ∀ j, ∀ μ ∉ U, f j μ = 0)
    (c : ℕ) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (c • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) f =
      c * ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal) := by
  unfold additive_combinatorics_sieve.Cone.cross_sum_p_adic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, additive_combinatorics_sieve.Cone.truncate_at_j, hjn, ↓reduceIte, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator, combined_subspace]
  by_cases hμU : μ ∈ U
  · have h_mu_plus_i_ne_zero : μ ∈ open_interval_one_to_p p := hUI hμU
    simp only [hμU, h_mu_plus_i_ne_zero, ↓reduceIte, nsmul_eq_mul]
    push_cast
    ring
  · simp only [hμU, ↓reduceIte, hfU j μ hμU, _root_.smul_zero]
    split_ifs <;> simp

open Classical in
theorem main_variance_inequality_cone_weight_sieve_properties (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ open_interval_one_to_p p) {lam : ℝ≥0} (valid_encoding_cond : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {a : mono_data r} (ha : all_satisfy_predicate n a)
    (haI : nondecreasing_with_shifted_j p a) (h_sum_le_tower : approximate_nondecreasing p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → option_int_type) (hℓ : ∀ v, (ℓ v).mk_word p = v) (s : OnePoint (ZMod p)) :
    (K.card : ℝ) * norm_from_origin (cone_family_by_option_int S n a Z (ℓ s)) ^ 2 + inner_product_form (cone_with_integer_shift S n (constant_scalar_cone_sequence r n (combined_subspace U)) Z 0) (cone_family_by_option_int S n a Z (ℓ s)) ≤
      inner_product_form (fibonacci_map_zmod_p p (insert v₁ (insert v₂ K)) (modified_weight_function_cone_weight_sieve_properties S U a Z v₁ v₂ ℓ) s) (cone_family_by_option_int S n a Z (ℓ s)) := by
  classical
  have h_chi_mul : MeasurableSet U := hUo.measurableSet
  have hB : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) :=
    additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_is_fejer_kernel_sequence hW h_chi_mul hUI le_rfl
  have hUT : all_satisfy_predicate n (decreasing_scalar_cone_sequence r n (combined_subspace U)) := fun _ => scalar_mul_preserves_condition_gl2_action_invariance hB _
  have mem_v : all_satisfy_predicate n (constant_scalar_cone_sequence r n (combined_subspace U)) := fun _ => scalar_mul_preserves_condition_gl2_action_invariance hB _
  have modulus_growth_cond_2 : modulus_growth_condition_sieve_constructions p (decreasing_scalar_cone_sequence r n (combined_subspace U)) := by
    intro i j μ _
    simp only [decreasing_scalar_cone_sequence, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
    exact nsmul_le_nsmul_left (by positivity) (by omega)
  let y : OnePoint (ZMod p) → mono_data r := fun v => if v = v₁ ∨ v = v₂ then decreasing_scalar_cone_sequence r n (combined_subspace U) else a
  have hy : ∀ v, all_satisfy_predicate n (y v) := fun v => by
    dsimp only [y]; split_ifs
    · exact hUT
    · exact ha
  have sieve_nonzero_cond : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', a i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ kernel_nonzero_2
    dsimp only [y]
    split_ifs
    · have hμU : μ ∈ U := by
        by_contra h
        obtain ⟨i', l', h'⟩ := kernel_nonzero_2
        exact h' (haU i' l' μ h)
      simp only [decreasing_scalar_cone_sequence, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
      have hb : additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U) l μ ≤ μ.toNNReal := by
        unfold additive_combinatorics_sieve.Cone.truncate_at_j
        split_ifs
        · simp [combined_subspace, hμU]
        · simp
      have hi := i.isLt
      have hr : r - (i : ℕ) = (r - ((i : ℕ) + 1)) + 1 := by omega
      rw [hr, succ_nsmul]
      exact add_le_add le_rfl hb
    · exact h_sum_le_tower i l μ hμ
  have h_modulus_growth_3 : ∀ v, ℓ v = none → modulus_growth_condition_sieve_constructions p (y v) := fun v _ => by
    dsimp only [y]; split_ifs
    · exact modulus_growth_cond_2
    · exact haI.1
  have key := sum_lower_bound_approximation_cone_evaluation_bounds_3 S hW hn one_point_weighted_sum_probabilistic_independence_bounds ha haI (insert v₁ (insert v₂ K)) y (fun _ => (0 : mono_data r)) hy
    (fun _ => zero_is_good) (fun _ _ _ _ _ => le_rfl) sieve_nonzero_cond ℓ ℓ hℓ hℓ h_modulus_growth_3 (fun _ => (0 : W.M.F))
    (fun _ => zero_weight_function_property) (ℓ s)
  have last_component_7 : fibonacci_map_zmod_p p (insert v₁ (insert v₂ K))
      (fun v => cone_family_by_option_int S n (y v) Z (ℓ v) ⊞₂ cone_family_by_option_int S n (0 : mono_data r) Z (ℓ v) ⊞₂ (0 : W.M.F)) ((ℓ s).mk_word p) =
      fibonacci_map_zmod_p p (insert v₁ (insert v₂ K)) (modified_weight_function_cone_weight_sieve_properties S U a Z v₁ v₂ ℓ) s := by
    rw [hℓ s]
    congr 1
    funext v
    simp only [zero_parameter_weight_vanishes S one_point_weighted_sum_probabilistic_independence_bounds, normed_smul_metric_space.op_zero_right, modified_weight_function_cone_weight_sieve_properties, y]
    split_ifs <;> rfl
  refine le_trans ?_ (key.trans_eq (congrArg (fun x => inner_product_form x (cone_family_by_option_int S n a Z (ℓ s))) last_component_7))
  set A := cone_family_by_option_int S n a Z (ℓ s) with ha_def_2
  have hA : norm_from_origin A ^ 2 = cone_pairing_sum p n a a := by
    rw [← normed_smul_metric_space.norm_sq_eq_sq_norm]; exact cross_eval_same_residue S ha ha one_point_weighted_sum_probabilistic_independence_bounds (ℓ s)
  have hV : inner_product_form (cone_with_integer_shift S n (constant_scalar_cone_sequence r n (combined_subspace U)) Z 0) A = cone_pairing_sum p n (constant_scalar_cone_sequence r n (combined_subspace U)) a := by
    have e : cone_with_integer_shift S n (constant_scalar_cone_sequence r n (combined_subspace U)) Z 0 = cone_family_by_option_int S n (constant_scalar_cone_sequence r n (combined_subspace U)) Z (ℓ s) := by
      rw [cone_eval_constant_poly S mem_v (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds (ℓ s)]
      exact cone_eval_constant_poly S mem_v (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds (some 0)
    rw [e]; exact cross_eval_same_residue S mem_v ha one_point_weighted_sum_probabilistic_independence_bounds (ℓ s)
  let Dg : Fin (r + 1) → ℝ := fun i =>
    ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal)
  have hUg : cone_pairing_sum p n (decreasing_scalar_cone_sequence r n (combined_subspace U)) a = ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => cone_scaled_sum_decomposition hUI (fun j μ hμ => haU i j μ hμ) _
  have h_v_extra : cone_pairing_sum p n (constant_scalar_cone_sequence r n (combined_subspace U)) a = ∑ i : Fin (r + 1), (r : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => cone_scaled_sum_decomposition hUI (fun j μ hμ => haU i j μ hμ) _
  have main_theorem_assembly_3 : weighted_cone_sum_cone_evaluation_bounds_3 p n a = 2 * ∑ i, density_x r i * Dg i := rfl
  have derivation_comb_zero : 2 * ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i - 2 * ∑ i, density_x r i * Dg i =
      ∑ i : Fin (r + 1), (r : ℝ) * Dg i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi]
    unfold density_x
    ring
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hy1 : y v₁ = decreasing_scalar_cone_sequence r n (combined_subspace U) := ite_eq_left (Or.inl rfl)
  have hy2 : y v₂ = decreasing_scalar_cone_sequence r n (combined_subspace U) := ite_eq_left (Or.inr rfl)
  have y_hyp : ∀ v ∈ K, cone_pairing_sum p n (y v) a + cone_pairing_sum_reversed p n (0 : mono_data r) a = cone_pairing_sum p n a a := fun v boolean_component_weight => by
    have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ boolean_component_weight)
    have global_presentation_existence_conjecture_trivial : v ≠ v₂ := fun e => h₂ (e ▸ boolean_component_weight)
    have hya : y v = a := ite_eq_right (by rintro (h | h) <;> contradiction)
    rw [hya, zero_sieve_vanishes, add_zero]
  show (K.card : ℝ) * norm_from_origin A ^ 2 + inner_product_form (cone_with_integer_shift S n (constant_scalar_cone_sequence r n (combined_subspace U)) Z 0) A ≤
    ∑ v ∈ insert v₁ (insert v₂ K), (cone_pairing_sum p n (y v) a + cone_pairing_sum_reversed p n (0 : mono_data r) a) - weighted_cone_sum_cone_evaluation_bounds_3 p n a
  rw [Finset.sum_insert hm₁, Finset.sum_insert h₂, Finset.sum_congr rfl y_hyp, Finset.sum_const,
    nsmul_eq_mul, hy1, hy2, zero_sieve_vanishes, add_zero, hA, hV, h_v_extra, hUg, main_theorem_assembly_3]
  linarith [derivation_comb_zero]

end spectral_character_approximation.cone_evaluation_bounds.cone_weight_sieve_properties
