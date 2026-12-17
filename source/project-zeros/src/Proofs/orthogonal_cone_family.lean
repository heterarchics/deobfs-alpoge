module
public import Proofs.cube_root_embedding
public import Proofs.cone_eval_mod_p
public import Proofs.cone_decomposition_validity
public import Proofs.weighted_sum_relations
public import Proofs.normed_cone_structure
public import Proofs.gaussian_factor_summation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.orthogonal_cone_family

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}


theorem cone_scaling_identity_orthogonal_cone_family (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    t • decreasing_scalar_cone_sequence r n γ = affine_cone_generator r (t • additive_combinatorics_sieve.Cone.truncate_at_j n γ) 0 := by
  funext i j μ
  simp only [decreasing_scalar_cone_sequence, affine_cone_generator, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  ring

theorem cone_component_formula (t : ℝ≥0) (γ : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    (t • decreasing_scalar_cone_sequence r n γ) i = (t * ((r - (i : ℕ) : ℕ) : ℝ≥0)) • additive_combinatorics_sieve.Cone.truncate_at_j n γ := by
  show t • ((r - (i : ℕ)) • additive_combinatorics_sieve.Cone.truncate_at_j n γ) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]

theorem indicator_cone_measurable {J : Set ℝ} (left_kernel_of_one_minus_eps : MeasurableSet J) (t : ℝ≥0) :
    all_satisfy_predicate n (t • decreasing_scalar_cone_sequence r n (J.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [cone_component_formula]; exact cone_indicator_membership left_kernel_of_one_minus_eps _

theorem cross_term_volume_formula {J : Set ℝ} (left_kernel_of_one_minus_eps : MeasurableSet J) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (t tag_of : ℝ≥0) (w : option_int_type) :
    inner_product_form (cone_family_by_option_int S n (t • decreasing_scalar_cone_sequence r n (J.indicator fun _ => (1 : ℝ≥0))) Z w)
      (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun _ : Fin (r + 1) =>
        (tag_of * r) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      n * t * tag_of * r * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0)))
        (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0))) * (r * (r + 1) / 2) := by
  have h_case : all_satisfy_predicate n (fun _ : Fin (r + 1) =>
      (tag_of * r) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0))) := fun _ => cone_indicator_membership left_kernel_of_one_minus_eps _
  rw [← cone_eval_constant_poly S h_case (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds w, cross_eval_same_residue S (indicator_cone_measurable left_kernel_of_one_minus_eps t) h_case one_point_weighted_sum_probabilistic_independence_bounds]
  unfold cone_pairing_sum
  simp only [cone_component_formula, cone_scaled_sum_decomposition, NNReal.coe_mul, NNReal.coe_natCast]
  rw [← fin_sum_descending r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem diagonal_term_volume_formula {J : Set ℝ} (left_kernel_of_one_minus_eps : MeasurableSet J) {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (tag_of : ℝ≥0) :
    inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun _ : Fin (r + 1) =>
                        (tag_of * r) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0))) Z)
      (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun _ : Fin (r + 1) =>
        (tag_of * r) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      (r + 1) * (n * (((r : ℝ) * tag_of) ^ 2 * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0)))
        (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0))))) := by
  rw [additive_combinatorics_sieve.Cone.transform_inner_product_formula S (fun _ => cone_indicator_membership left_kernel_of_one_minus_eps _) (fun _ => cone_indicator_membership left_kernel_of_one_minus_eps _) one_point_weighted_sum_probabilistic_independence_bounds]
  simp only [cone_scaled_sum_decomposition, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem second_moment_bound_orthogonal_cone_family (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p)
    {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {tag_of : ℝ≥0} {J : Set ℝ}
    (left_kernel_of_one_minus_eps : MeasurableSet J) (h_smooth_perturbation : J ⊆ Set.Ici (2 * (tag_of : ℝ)) ∩ open_interval_one_to_p p) {Δ : Type} {Z' : product_finite_type → Δ}
    (h_sets_eq : Indep Z Z') {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ three_point_set_sieve_constructions p, stabilizer_of_coloring Z' (y v))
    (s : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) •
                     decreasing_scalar_cone_sequence r n (J.indicator fun _ => (1 : ℝ≥0))) Z (Q_to_B (three_point_index p x)) ⊞₂ y x) s) ^ 2 ≤
      n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * tag_of) ^ 2 *
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0))) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0)))) +
      norm_from_origin (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) y s) ^ 2 := by
  classical
  have h := full_variance_bound S hW hn one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq (three_point_set_sieve_constructions p)
    (fun x => (tag_of * (complement_weight (three_point_index p x)).toNNReal) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0)))
    (fun _ => 0) (fun _ => cone_indicator_membership left_kernel_of_one_minus_eps _) (fun _ => cone_base_case) (one_point_zmod_to_int p) one_point_zmod_roundtrip hy s
  have q_exists : fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) •
        decreasing_scalar_cone_sequence r n (J.indicator fun _ => (1 : ℝ≥0))) Z (Q_to_B (three_point_index p x)) ⊞₂ y x) s =
      fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun v => cone_family_by_option_int S n (affine_cone_generator r ((tag_of * (complement_weight (three_point_index p v)).toNNReal) •
        additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0))) 0) Z (one_point_zmod_to_int p v) ⊞₂ y v) s := by
    refine sum_congr_fun (fun x hx => ?_) _
    rw [one_point_zmod_to_int, if_pos hx, ← cone_scaling_identity_orthogonal_cone_family]
  rw [q_exists]
  refine le_trans h (add_le_add_left ?_ _)
  refine le_trans (Finset.sum_le_sum fun j hj =>
    cone_indicator_bound_orthogonal_cone_family (r := r) (n := n) hW hp left_kernel_of_one_minus_eps h_smooth_perturbation (Finset.mem_range.1 hj)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem existence_of_orthogonal_cone_family_with_equivariance {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n))) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧
      (∀ a : mono_data r, all_satisfy_predicate n a → ∀ k, additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => e (Z ω k)) ∈ ℒ) ∧
      (∀ a b : mono_data r, all_satisfy_predicate n a → all_satisfy_predicate n b → ∀ k l, k ≠ l →
        inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => e (Z ω k))) (additive_combinatorics_sieve.Cone.cone_module_from_family S n b (fun ω => e (Z ω l))) = 0) := by
  classical
  let Φ : (Fin κ → Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin κ × Fin (r + 1) → ZMod (p ^ n)) :=
    (Equiv.piCongrRight fun _ => e).trans (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  have hΦ : uniform_random_variable (Φ ∘ Z) := one_point_weighted_sum_probabilistic_independence_bounds.comp (equiv_is_valid Φ)
  obtain ⟨ℒ, convex_set_exists, hmem, -, h_trace_zero⟩ := S.existence_orthogonal_cone_family (E := fun α ω => Φ (Z ω) α) hΦ
  have existence_special_eigenvector : ∀ (a : mono_data r) (k : Fin κ), additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => e (Z ω k)) =
      span_of_finset_pairwise Finset.univ fun i => additive_combinatorics_sieve.mollifier_function_construction S n (a i) (fun ω => Φ (Z ω) (k, i)) := fun a k => rfl
  refine ⟨ℒ, convex_set_exists, fun a ha k => ?_, fun a b ha hb k l exists_compatible_beta => ?_⟩
  · rw [existence_special_eigenvector a k]
    exact convex_set_exists.finsum_mem_cone fun i _ => hmem (k, i) _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (ha i))
  · rw [existence_special_eigenvector a k, existence_special_eigenvector b l, convex_set_exists.pairing_of_sums_expansion (fun i _ => hmem (k, i) _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (ha i)))
      (fun i _ => hmem (l, i) _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (hb i)))]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact h_trace_zero (k, i) (l, j) _ _ (fun h => exists_compatible_beta (congrArg Prod.fst h)) (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (ha i))
      (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (hb j))

theorem existence_of_orthogonal_family_with_parameter {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (w : option_int_type) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧
      (∀ a : mono_data r, all_satisfy_predicate n a → ∀ k, cone_family_by_option_int S n a (fun ω => Z ω k) w ∈ ℒ) ∧
      (∀ a b : mono_data r, all_satisfy_predicate n a → all_satisfy_predicate n b → ∀ k l, k ≠ l →
        inner_product_form (cone_family_by_option_int S n a (fun ω => Z ω k) w) (cone_family_by_option_int S n b (fun ω => Z ω l) w) = 0) := by
  classical
  cases w with
  | none =>
    obtain ⟨ℒ, convex_set_exists, hmem, h_trace_zero⟩ := existence_of_orthogonal_cone_family_with_equivariance S one_point_weighted_sum_probabilistic_independence_bounds (Equiv.refl _)
    exact ⟨ℒ, convex_set_exists, fun a ha k => hmem (a ∘ Fin.rev) (fun i => ha _) k,
      fun a b ha hb k l exists_compatible_beta => h_trace_zero _ _ (fun i => ha _) (fun i => hb _) k l exists_compatible_beta⟩
  | some v =>
    let C := binomial_lower_triangular_matrix r ((v : ℤ) : ZMod (p ^ n))
    have hC : IsUnit C.det := by rw [elementary_matrix_det_eq_one]; exact isUnit_one
    let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x => Matrix.mulVec C x
        invFun := fun x => Matrix.mulVec C⁻¹ x
        left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
        right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
    obtain ⟨ℒ, convex_set_exists, hmem, h_trace_zero⟩ := existence_of_orthogonal_cone_family_with_equivariance S one_point_weighted_sum_probabilistic_independence_bounds e
    exact ⟨ℒ, convex_set_exists, fun a ha k => hmem a ha k, fun a b ha hb k l exists_compatible_beta => h_trace_zero a b ha hb k l exists_compatible_beta⟩

end spectral_character_approximation.orthogonal_cone_family
