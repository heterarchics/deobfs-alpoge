module
public import Proofs.det_truncation_invariance
public import Proofs.filtration_complement_evaluation
public import Proofs.finset_sum_pairing_identities
public import Proofs.independent_family_props
public import Proofs.convex_cone_partial_sums
public import Proofs.stochastic_independence
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.scaled_matrix_cone_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.finsupp_weight_graded_submodule

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

def scaled_matrix_entry_map (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i l => (p : ZMod (p ^ n)) ^ ((l : ℕ) - i) * M i l

omit [Fact p.Prime] in
theorem transvection_block_triangular_2 (i : Fin r) (y : ZMod (p ^ n)) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))).BlockTriangular
      id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [Fact p.Prime] in
theorem scaled_map_transvection_commute {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hM : M.BlockTriangular id)
    (i : Fin r) (y : ZMod (p ^ n)) :
    scaled_matrix_entry_map (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) * scaled_matrix_entry_map M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [scaled_matrix_entry_map, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [scaled_matrix_entry_map, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [Fact p.Prime] in
theorem scaled_map_of_identity : scaled_matrix_entry_map (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [scaled_matrix_entry_map]
  · simp [scaled_matrix_entry_map, Matrix.one_apply_ne h]

omit [Fact p.Prime] in
theorem scaled_map_of_diagonal (s : ZMod (p ^ n)) : scaled_matrix_entry_map (binomial_lower_triangular_matrix r s) = binomial_lower_triangular_matrix r ((p : ZMod (p ^ n)) * s) := by
  ext i l
  simp only [scaled_matrix_entry_map, binomial_lower_triangular_matrix, Matrix.of_apply]
  ring

theorem cone_invariant_under_transvection {a : mono_data r} (ha : all_satisfy_predicate n a) (hia : nondecreasing_with_shifted_j p a) (i : Fin r) (y : ZMod (p ^ n))
    {G : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hG : uniform_random_variable G) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) *ᵥ G ω) =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n a G := by
  have kernel_nonzero_2 : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
  have h := additive_combinatorics_sieve.Cone.invariant_under_update S ha kernel_nonzero_2 1 (fun m μ hμ => by simpa using hia.2 i m μ hμ) 1 y hG
  simp only [Units.val_one, one_mul, Fin.val_one, pow_one] at h
  simpa only [transvection_matrix_vector_product kernel_nonzero_2] using h

theorem scale_step_eq_div {a : mono_data r} (ha : all_satisfy_predicate n a) (hia : nondecreasing_with_shifted_j p a)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (i : Fin r) (y : ZMod (p ^ n))
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧ ∀ G : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable G →
      additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => scaled_matrix_entry_map M *ᵥ G ω) = additive_combinatorics_sieve.Cone.cone_module_from_family S n a G) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ∀ G : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable G →
        additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => scaled_matrix_entry_map (transvection i.castSucc i.succ y * M) *ᵥ G ω) =
          additive_combinatorics_sieve.Cone.cone_module_from_family S n a G := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(transvection_block_triangular_2 i y).mul hu, fun j => ?_, fun G hG => ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have hY : uniform_random_variable fun ω => scaled_matrix_entry_map M *ᵥ G ω := by
      refine unit_matrix_preserves_nonvanishing hG (det_unit_block_triangular_id (fun j l h => ?_) fun j => ?_)
      · simp only [scaled_matrix_entry_map, Matrix.of_apply, hu h, mul_zero]
      · simp [scaled_matrix_entry_map, hd j]
    rw [scaled_map_transvection_commute hu]
    simp only [← Matrix.mulVec_mulVec]
    rw [cone_invariant_under_transvection S ha hia i y hY, hm G hG]

omit [Fact p.Prime] in
theorem reversed_matrix_det_is_unit (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (hM : IsUnit M.det) :
    IsUnit (M.submatrix Fin.rev id).det := by
  rw [show M.submatrix Fin.rev id = M.submatrix (Fin.revPerm : Equiv.Perm (Fin (r + 1))) id from rfl,
    Matrix.det_permute]
  refine IsUnit.mul ?_ hM
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 1)))) with hs | hs
  · rw [hs]
    simp
  · rw [hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact isUnit_one.neg

theorem distinct_zmod_diff_is_unit {u v : ℤ} (h : ((u : ℤ) : ZMod p) ≠ (v : ZMod p)) :
    IsUnit ((u : ZMod (p ^ n)) - (v : ZMod (p ^ n))) := by
  have hp : p.Prime := Fact.out
  have hd : ¬ (p : ℤ) ∣ u - v := fun hd => h ((ZMod.intCast_eq_intCast_iff_dvd_sub v u p).2 hd).symm
  have hc : Nat.Coprime (u - v).natAbs (p ^ n) :=
    Nat.Coprime.pow_right n ((hp.coprime_iff_not_dvd.2 fun h' => hd (Int.natCast_dvd.2 h')).symm)
  have hu : IsUnit (((u - v).natAbs : ℕ) : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have he : (u : ZMod (p ^ n)) - v = ((u - v : ℤ) : ZMod (p ^ n)) := by push_cast; ring
  rw [he]
  rcases Int.natAbs_eq (u - v) with h1 | h1
  · rw [h1, Int.cast_natCast]
    exact hu
  · rw [h1, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

theorem cone_value_nonneg {A : mono_data r} (hA : all_satisfy_predicate n A) {F : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hF : uniform_random_variable F)
    {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) : 0 ≤ inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n A F) u := by
  rw [inner_symm_normed_cone_structure]
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (pairing_finset_sum u _ _)
  rw [inner_symm_normed_cone_structure]
  exact additive_combinatorics_sieve.Cone.S_P_pos S (hA α) (a_measurable hF α) hu

end spectral_character_approximation.cone_evaluation_bounds.scaled_matrix_cone_invariance
