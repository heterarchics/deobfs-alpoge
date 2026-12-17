module

public import Proofs.binomial_cone_transform
public import Proofs.cone_construction_properties
public import Proofs.cone_algebra_closure
public import Proofs.filtration_complement_evaluation
public import Proofs.independent_family_props
public import Proofs.convex_cone_partial_sums

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem elementary_matrix_det_eq_one {R : Type*} [CommRing R] (r : ℕ) (s : R) : (binomial_lower_triangular_matrix r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [binomial_lower_triangular_matrix]
  · intro i j hij
    simp only [binomial_lower_triangular_matrix]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij), Nat.cast_zero, zero_mul]

def mulVec_equiv {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) :=
  (Matrix.toLinearEquiv' (binomial_lower_triangular_matrix r s)
    (Matrix.invertibleOfIsUnitDet _ (by rw [elementary_matrix_det_eq_one]; exact isUnit_one))).toEquiv

theorem elementary_equiv_action {R : Type*} [CommRing R] (r : ℕ) (s : R) (Z : Fin (r + 1) → R) :
    mulVec_equiv r s Z = binomial_power_matrix s Z := rfl

theorem elementary_map_preserves_property {n r : ℕ} {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (s : ZMod (p ^ n)) :
    uniform_random_variable fun ω => binomial_power_matrix s (Z ω) :=
  independent_family_measure.indep_equiv_map one_point_weighted_sum_probabilistic_independence_bounds (mulVec_equiv r s)

theorem independent_projection_outer_measure_and_shift_bounds {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {F : product_finite_type → σ → ZMod (p ^ n)}
    (hF : uniform_random_variable F) (α : σ) : uniform_random_variable fun ω => F ω α :=
  ((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 α

def extended_family_def {n r : ℕ} {𝔅 : Type} (Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod (p ^ n)) (t : ℤ) :
    product_finite_type → 𝔅 × Fin (r + 1) → ZMod (p ^ n) :=
  fun ω q => binomial_power_matrix (t : ZMod (p ^ n)) (Z ω q.1) q.2

theorem extended_family_preserves_property {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (t : ℤ) : uniform_random_variable (extended_family_def Z t) :=
  independent_family_measure.indep_equiv_map one_point_weighted_sum_probabilistic_independence_bounds ((Equiv.piCongrRight fun _ => mulVec_equiv r (t : ZMod (p ^ n))).trans (Equiv.curry _ _ _).symm)

theorem existence_of_good_lattice_scaled_construction_property_preservation (S : zeta_measure_structure D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (T : 𝔅 → mono_data r) (hT : ∀ β, all_satisfy_predicate n (T β))
    (t : ℤ) : ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ β, cone_with_integer_shift S n (T β) (fun ω => Z ω β) t ∈ ℒ) ∧
      ∀ x ∈ ℒ, exists_coloring_stabilizer_probabilistic_independence_bounds_3 x := by
  have hF := extended_family_preserves_property one_point_weighted_sum_probabilistic_independence_bounds t
  obtain ⟨ℒ, convex_set_exists, hmem, hN, -⟩ := S.existence_orthogonal_cone_family (n := n) (E := fun q ω => extended_family_def Z t ω q) hF
  refine ⟨ℒ, convex_set_exists, fun β => ?_, fun x hx => (hN x hx).2.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hF.1⟩
  unfold cone_with_integer_shift additive_combinatorics_sieve.Cone.cone_module_from_family
  exact additive_combinatorics_sieve.Cone.sub_4.finsum_mem_cone convex_set_exists fun i _ => hmem (β, i) _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (hT β i))

theorem zero_polynomial_vanishes (S : zeta_measure_structure D) {n r : ℕ} (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (w : option_int_type) : cone_family_by_option_int S n (0 : mono_data r) Z w = 0 := by
  cases w with
  | none =>
    simp only [cone_family_by_option_int, cone_reversed_coefficients, additive_combinatorics_sieve.Cone.cone_module_from_family]
    exact finset_sum_eq_zero_of_all_zero fun i _ => additive_combinatorics_sieve.Cone.P_zero_eq_zero S (independent_projection_outer_measure_and_shift_bounds one_point_weighted_sum_probabilistic_independence_bounds i)
  | some v =>
    simp only [cone_family_by_option_int, cone_with_integer_shift, additive_combinatorics_sieve.Cone.cone_module_from_family]
    exact finset_sum_eq_zero_of_all_zero fun i _ => additive_combinatorics_sieve.Cone.P_zero_eq_zero S (independent_projection_outer_measure_and_shift_bounds (elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _) i)

theorem finite_sum_has_property (S : zeta_measure_structure D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (T : 𝔅 → mono_data r) (hT : ∀ β, all_satisfy_predicate n (T β))
    (s : Finset 𝔅) (t : ℤ) : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (span_of_finset_pairwise s fun β => cone_with_integer_shift S n (T β) (fun ω => Z ω β) t) := by
  obtain ⟨ℒ, convex_set_exists, hmem, det_function_exists⟩ := existence_of_good_lattice_scaled_construction_property_preservation S one_point_weighted_sum_probabilistic_independence_bounds T hT t
  exact det_function_exists _ (additive_combinatorics_sieve.Cone.sub_4.finsum_mem_cone convex_set_exists fun β _ => hmem β)

theorem finite_sum_split (S : zeta_measure_structure D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (T : 𝔅 → mono_data r) (hT : ∀ β, all_satisfy_predicate n (T β))
    (β : 𝔅) (t : ℤ) :
    span_of_finset_pairwise Finset.univ (fun β' => cone_with_integer_shift S n (T β') (fun ω => Z ω β') t) =
      cone_with_integer_shift S n (T β) (fun ω => Z ω β) t ⊞₂ span_of_finset_pairwise (Finset.univ.erase β) fun β' => cone_with_integer_shift S n (T β') (fun ω => Z ω β') t := by
  obtain ⟨ℒ, convex_set_exists, hmem, -⟩ := existence_of_good_lattice_scaled_construction_property_preservation S one_point_weighted_sum_probabilistic_independence_bounds T hT t
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
  exact additive_combinatorics_sieve.Cone.sub_4.cone_finset_sum_insert convex_set_exists (Finset.notMem_erase β _) fun i _ => hmem i

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation
