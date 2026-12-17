module
public import Proofs.binomial_triangular_matrix
public import Proofs.cone_inner_product_bound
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
namespace spectral_character_approximation.cone_evaluation_bounds.finsupp_weight_graded_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

theorem det_unit_block_triangular_dual {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular OrderDual.toDual) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem det_unit_block_triangular_id {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular id) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isUpperTriangular h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem unit_matrix_preserves_nonvanishing {F : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hF : uniform_random_variable F)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hC : IsUnit C.det) :
    uniform_random_variable fun ω => C *ᵥ F ω := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => C *ᵥ x
      invFun := fun x => C⁻¹ *ᵥ x
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
  exact hF.comp (equiv_is_valid e)

theorem reverse_preserves_nonvanishing {F : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    uniform_random_variable fun ω => F ω ∘ Fin.rev := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => x ∘ Fin.rev
      invFun := fun x => x ∘ Fin.rev
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  exact hF.comp (equiv_is_valid e)

theorem a_measurable {F : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hF : uniform_random_variable F) (α : Fin (r + 1)) :
    uniform_random_variable fun ω => F ω α :=
  ((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 α

theorem elementary_map_preserves_property {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (s : ZMod (p ^ n)) :
    uniform_random_variable fun ω => binomial_power_matrix s (Z ω) :=
  unit_matrix_preserves_nonvanishing one_point_weighted_sum_probabilistic_independence_bounds (by rw [elementary_matrix_det_eq_one]; exact isUnit_one)

theorem cone_reindex_invariance {a : mono_data r} (ha : all_satisfy_predicate n a) {Y : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}
    (hY : uniform_random_variable Y) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S n a Y = additive_combinatorics_sieve.Cone.cone_module_from_family S n (a ∘ Fin.rev) fun ω => Y ω ∘ Fin.rev := by
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun α ω => Y ω α) hY
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family
  conv_lhs => rw [← Finset.map_univ_equiv Fin.revPerm]
  rw [convex_set_exists.sum_embedding_map _ fun i _ => hmem _ _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (ha _))]
  rfl

theorem transvection_matrix_vector_product {R : Type*} [CommRing R] {α γ : Fin (r + 1)} (h : α ≠ γ) (x : R)
    (v : Fin (r + 1) → R) : transvection α γ x *ᵥ v = Function.update v α (v α + x * v γ) := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  ext k
  by_cases hk : k = α
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

omit [Fact p.Prime] in
theorem monotone_degree_bound_matrix_determinant_and_truncation {a : mono_data r} (bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ open_interval_one_to_p p, a m k μ ≤ a j k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a m k μ = a i.succ k μ := by rw [h1]
      _ ≤ a i.castSucc k μ := bilinear_form_add_left_pointwise_product_bilinear_shift i k μ hμ
      _ ≤ a j k μ := ih h2 (by simp [i]; omega) μ hμ

omit [Fact p.Prime] in
theorem reverse_preserves_property {a : mono_data r} (bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions p a) : nonincreasing_in_index p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact bilinear_form_add_left_pointwise_product_bilinear_shift (Fin.rev i) j μ hμ

omit [Fact p.Prime] in
theorem reverse_implies {a : mono_data r} (hra : nonincreasing_in_index p a) : modulus_growth_condition_sieve_constructions p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact hra (Fin.rev i) j μ hμ

theorem cone_invariance_under_column_update {a : mono_data r} (ha : all_satisfy_predicate n a) (α : Fin (r + 1)) (β : (ZMod (p ^ n))ˣ)
    (c : Fin (r + 1) → ZMod (p ^ n)) (nonvanishing_persists : c α = 0)
    (hc : ∀ γ, c γ ≠ 0 → ∀ m, ∀ μ ∈ open_interval_one_to_p p, a α m μ ≤ a γ m μ) :
    ∀ (s : Finset (Fin (r + 1))) (G : product_finite_type → Fin (r + 1) → ZMod (p ^ n)), uniform_random_variable G →
      additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => Function.update (G ω) α (β * G ω α + ∑ γ ∈ s, c γ * G ω γ)) =
        additive_combinatorics_sieve.Cone.cone_module_from_family S n a G := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro G hG
    simp only [Finset.sum_empty, add_zero]
    unfold additive_combinatorics_sieve.Cone.cone_module_from_family
    refine finset_sum_congr_modular_pair_constructions fun j _ => ?_
    by_cases hj : j = α
    · subst hj
      simp only [Function.update_self]
      exact additive_combinatorics_sieve.Cone.cone_unit_scalar_invariance S (ha j) β (a_measurable hG j)
    · simp only [Function.update_of_ne hj]
  | insert γ s hγs ih =>
    intro G hG
    simp only [Finset.sum_insert hγs]
    by_cases h_coeff_vanishes : c γ = 0
    · simp only [h_coeff_vanishes, zero_mul, zero_add]
      exact ih G hG
    have hαγ : α ≠ γ := fun h => h_coeff_vanishes (h ▸ nonvanishing_persists)
    set χ : ZMod (p ^ n) := (↑β⁻¹ : ZMod (p ^ n)) * c γ with hχ
    have hG' : uniform_random_variable fun ω => Function.update (G ω) α (G ω α + χ * G ω γ) := by
      have := unit_matrix_preserves_nonvanishing hG (C := transvection α γ χ) (by rw [show (transvection α γ χ).det = 1 from Matrix.det_transvection_of_ne α γ hαγ χ]; exact isUnit_one)
      simpa only [transvection_matrix_vector_product hαγ] using this
    have h_approx_cond_14 := additive_combinatorics_sieve.Cone.invariant_under_update S ha hαγ 0 (fun m μ hμ => by simpa using hc γ h_coeff_vanishes m μ hμ) 1 χ hG
    simp only [Units.val_one, one_mul, Fin.val_zero, pow_zero] at h_approx_cond_14
    rw [← h_approx_cond_14, ← ih _ hG']
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self]
    congr 1
    have hs : ∑ j ∈ s, c j * Function.update (G ω) α (G ω α + χ * G ω γ) j = ∑ j ∈ s, c j * G ω j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = α
      · subst hj
        simp [nonvanishing_persists]
      · rw [Function.update_of_ne hj]
    rw [hs, hχ, mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, add_assoc]

def matrix_truncate_above_k (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i => if k ≤ (i : ℕ) then T i else (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) i

omit [Fact p.Prime] in
theorem matrix_truncate_vec_mul (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ)
    (v : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    (matrix_truncate_above_k T k *ᵥ v) i = if k ≤ (i : ℕ) then (T *ᵥ v) i else v i := by
  by_cases hk : k ≤ (i : ℕ)
  · simp only [Matrix.mulVec, matrix_truncate_above_k, Matrix.of_apply, if_pos hk]
  · simp only [Matrix.mulVec, matrix_truncate_above_k, Matrix.of_apply, if_neg hk]
    exact congrFun (Matrix.one_mulVec v) i

omit [Fact p.Prime] in
theorem truncated_matrix_det_is_unit {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))}
    (hT : T.BlockTriangular OrderDual.toDual) (h_mem_filter : ∀ i, IsUnit (T i i)) (k : ℕ) :
    IsUnit (matrix_truncate_above_k T k).det := by
  refine det_unit_block_triangular_dual (fun i j hij => ?_) fun i => ?_
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrix_truncate_above_k, Matrix.of_apply, if_pos hk]
      exact hT hij
    · simp only [matrix_truncate_above_k, Matrix.of_apply, if_neg hk]
      exact Matrix.one_apply_ne fun h => by subst h; exact lt_irrefl _ hij
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrix_truncate_above_k, Matrix.of_apply, if_pos hk]
      exact h_mem_filter i
    · simp only [matrix_truncate_above_k, Matrix.of_apply, if_neg hk, Matrix.one_apply_eq]
      exact isUnit_one

end spectral_character_approximation.cone_evaluation_bounds.finsupp_weight_graded_submodule
