module
public import Proofs.cone_defect_measurable
public import Proofs.cone_approximation_bounds_3
public import Proofs.cone_eval_mod_p
public import Proofs.scaled_convex_hull
public import Proofs.bilinear_form_variance
public import Proofs.cone_sum_bounds
import Proofs.norm_midpoint_interpolation
import Proofs.zeta_frobenius_convergence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.cone_scaled_decomposition

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

private theorem sum_bound_by_maximal_value (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F)
    (s : OnePoint (ZMod p)) (u : W.M.F) : ∑ v ∈ N, inner_product_form (z v) u ≤ inner_product_form (fibonacci_map_zmod_p p N z s) u := by
  have h := sum_seminorm_le_seminorm_sum p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
    (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) u
  rw [Finset.sum_map] at h
  simpa only [lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point, fibonacci_map_zmod_p] using h

private theorem monotone_torsion_free_submodule_injectivity {integral_closure_level_bounds : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop integral_closure_level_bounds b) (h_prime_2 : integral_closure_level_bounds ≤ n) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (h_prime_2.trans hm)⟩

private theorem scaled_pair_product_identity (a : ℝ≥0) (lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (((a • weight_function_linear r b c) i j μ + (a • weight_function_linear r b c) (Fin.rev i) j μ : ℝ≥0) : ℝ) *
        (complement_indicator_function r (a : ℝ) lo b c B i j μ : ℝ) =
      2 / 3 * ((complement_indicator_function r (a : ℝ) lo b c B i j μ : ℝ) * (complement_indicator_function r (a : ℝ) lo b c B i j μ : ℝ)) := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  have boolean_component_weight : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
  simp only [complement_indicator_function, weight_function_linear, Pi.smul_apply, smul_eq_mul, boolean_component_weight]
  by_cases h : μ ∈ complement_union_sets (a : ℝ) lo B
  · rw [Set.indicator_of_mem h, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hi]
    ring
  · simp [Set.indicator_of_notMem h]

private theorem cone_bilinear_pair_identity {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : all_satisfy_predicate n (a • weight_function_linear r b c)) (hK : all_satisfy_predicate n (complement_indicator_function r (a : ℝ) lo b c B)) (i : Fin (r + 1)) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n ((a • weight_function_linear r b c) i) (complement_indicator_function r (a : ℝ) lo b c B i) +
        additive_combinatorics_sieve.Cone.cross_sum_p_adic p n ((a • weight_function_linear r b c) (Fin.rev i)) (complement_indicator_function r (a : ℝ) lo b c B i) =
      2 / 3 * additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (complement_indicator_function r (a : ℝ) lo b c B i) (complement_indicator_function r (a : ℝ) lo b c B i) := by
  rw [← additive_combinatorics_sieve.bilinear_form_additivity_additive_combinatorics_sieve (hA i) (hA (Fin.rev i)) (hK i)]
  unfold additive_combinatorics_sieve.Cone.cross_sum_p_adic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [Set.indicator_of_mem hμ]
    exact scaled_pair_product_identity a lo b c B i j μ
  · simp [Set.indicator_of_notMem hμ]

private theorem triple_cone_bilinear_identity {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : all_satisfy_predicate n (a • weight_function_linear r b c)) (hK : all_satisfy_predicate n (complement_indicator_function r (a : ℝ) lo b c B)) :
    3 * cone_pairing_sum p n (a • weight_function_linear r b c) (complement_indicator_function r (a : ℝ) lo b c B) =
      cone_pairing_sum p n (complement_indicator_function r (a : ℝ) lo b c B) (complement_indicator_function r (a : ℝ) lo b c B) := by
  unfold cone_pairing_sum
  have h_degree_bound_28 : ∑ i, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n ((a • weight_function_linear r b c) (Fin.rev i)) (complement_indicator_function r (a : ℝ) lo b c B i) =
      ∑ i, additive_combinatorics_sieve.Cone.cross_sum_p_adic p n ((a • weight_function_linear r b c) i) (complement_indicator_function r (a : ℝ) lo b c B i) :=
    Equiv.sum_comp Fin.revPerm fun i => additive_combinatorics_sieve.Cone.cross_sum_p_adic p n ((a • weight_function_linear r b c) i) (complement_indicator_function r (a : ℝ) lo b c B i)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => cone_bilinear_pair_identity (p := p) hA hK i
  rw [Finset.sum_add_distrib, h_degree_bound_28, ← Finset.mul_sum] at hsum
  linarith

theorem main_energy_inequality_cone_scaled_decomposition (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → option_int_type)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {Δ : Type} {Z' : product_finite_type → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (h_sets_eq : Indep Z Z') {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) (s : option_int_type) :
    norm_from_origin (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s) ^ 2 ≤
      inner_product_form (convolution_mixture S L r N ℓ y Z s) (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s) := by
  have hK : all_satisfy_predicate n (complement_indicator_function r L.a L.lo L.b L.c B) := measurable_set_measure_bound L hB.1
  have hA : all_satisfy_predicate n (L.a • weight_function_linear r L.b L.c) :=
    scaled_convex_hull_decomposition.scaled_convex_hull_membership L.a (monotone_torsion_free_submodule_injectivity L.valuation_growth_b L.valuation_le_n) (monotone_torsion_free_submodule_injectivity L.truncated_sequence_prop L.valuation_le_n)
  have hu : ∀ v, cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s = cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z (ℓ v) :=
    fun v => (cone_eval_constant_poly S hK (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds s).trans (cone_eval_constant_poly S hK (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)).symm
  have log_height_bound : ∀ v ∈ N, cone_pairing_sum p n (L.a • weight_function_linear r L.b L.c) (complement_indicator_function r L.a L.lo L.b L.c B) ≤
      inner_product_form (cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v) ⊞₂ y v) (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s) := by
    intro v boolean_component_weight
    have h0 : inner_product_form (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s) (y v) = 0 :=
      inner_indep_families_zero h_sets_eq (cone_eval_is_integral S hK one_point_weighted_sum_probabilistic_independence_bounds s) (cone_eval_is_nonneg S hK one_point_weighted_sum_probabilistic_independence_bounds s) (hy v boolean_component_weight)
    have hg : inner_product_form (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s) (cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v)) =
        cone_pairing_sum p n (L.a • weight_function_linear r L.b L.c) (complement_indicator_function r L.a L.lo L.b L.c B) := by
      rw [inner_symm_normed_cone_structure, hu v]
      exact cross_eval_same_residue S hA hK one_point_weighted_sum_probabilistic_independence_bounds (ℓ v)
    have hb := additive_pairing (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s) (cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v)) (y v)
    rw [inner_symm_normed_cone_structure]
    linarith
  have hsum := sum_bound_by_maximal_value N (fun v => cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.mk_word p)
    (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s)
  have hle := Finset.sum_le_sum log_height_bound
  rw [Finset.sum_const, hN, nsmul_eq_mul] at hle
  have h_red : norm_from_origin (cone_family_by_option_int S n (complement_indicator_function r L.a L.lo L.b L.c B) Z s) ^ 2 =
      cone_pairing_sum p n (complement_indicator_function r L.a L.lo L.b L.c B) (complement_indicator_function r L.a L.lo L.b L.c B) := by
    rw [← norm_sq_eq_sq_norm]
    exact cross_eval_same_residue S hK hK one_point_weighted_sum_probabilistic_independence_bounds s
  have h3 := triple_cone_bilinear_identity (p := p) hA hK
  have hL : convolution_mixture S L r N ℓ y Z s =
      fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.mk_word p) := rfl
  rw [hL, h_red]
  push_cast at hle
  linarith

end spectral_character_approximation.lattice_approximation_constructions.cone_scaled_decomposition
