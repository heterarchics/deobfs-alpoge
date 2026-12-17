module

public import Proofs.submodule_vanishing_filter
import Proofs.padic_submodule_relation
import Proofs.log_absval_padic_sum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace adelic_structure
variable {A : adelic_structure} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem int_matrix_map_one_gaussian_theta_transformations [DecidableEq ι] : matrix_map_int_to_ring R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem int_matrix_map_mul_gaussian_theta_transformations (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (s * t) = matrix_map_int_to_ring R s * matrix_map_int_to_ring R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] in
private theorem map_diagonal_matrix (f : κ → ι) : matrix_map_int_to_ring R (indicator_matrix_entropy_decomposition_determinant_2 ℤ f) = indicator_matrix_entropy_decomposition_determinant_2 R f := indicator_matrix_map (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
private theorem map_diagonal_transpose (f : κ → ι) : matrix_map_int_to_ring R (indicator_matrix_entropy_decomposition_determinant_2 ℤ f).transpose = (indicator_matrix_entropy_decomposition_determinant_2 R f).transpose := by
  rw [← map_diagonal_matrix R]; rfl
omit [Fintype ι] [Fintype κ] in
private theorem map_equiv_is_permutation (e : ι ≃ κ) : equivalence_permutation_matrix R e = indicator_matrix_entropy_decomposition_determinant_2 R e.symm := by
  ext k i
  by_cases h : e i = k <;> simp [equivalence_permutation_matrix, indicator_matrix_entropy_decomposition_determinant_2, h, e.eq_symm_apply]
end Cast
private theorem minor_of_product (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapped_sub (s * t) S = mapped_sub s (mapped_sub t S) := by
  rw [mapped_sub, int_matrix_map_mul_gaussian_theta_transformations, ← Sub.sub_map_map]
private theorem diag_inf_eq_finset_inf {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (U : ι → M.Sub Unit) :
    matrix_step_filtration_foundations.singletons_iInf U = Finset.univ.inf fun j => (U j).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

private theorem translated_set_property (S : A.M.Sub ι) : (A.pl ℓ).T.is_admissible_sub (A.map_stab ℓ S) := (A.approx_dual_basis ℓ S).1
private theorem step_mem_chain (S : A.M.Sub ι) : A.map_stab ℓ S ∈ (A.pl ℓ).T.C ι := (translated_set_property ℓ S).1
private theorem step_bound_at_zero (S : A.M.Sub ι) : A.map_stab ℓ S ≤ (A.pl ℓ).T.o.pow ι := (translated_set_property ℓ S).2.1
theorem map_top_is_identity : A.map_stab ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι := 
  shifted_submodule_shift.eq_of_le_same_volume (translated_set_property ℓ ⊤) shifted_submodule_shift.top_submodule_is_full_rank (step_bound_at_zero ℓ ⊤) (by
    rw [(A.approx_dual_basis ℓ ⊤).2, shifted_submodule_shift.top_submodule_card_eq_fintype_card, finite_strict_complete_distance.val_top_formula, A.mass, mul_one])
theorem base_change_bot : A.map_stab ℓ (⊥ : A.M.Sub ι) = ⊥ := 
  (shifted_submodule_shift.eq_of_le_same_volume shifted_submodule_shift.bot_is_linear_with_zero (translated_set_property ℓ ⊥) bot_le (by rw [(A.approx_dual_basis ℓ ⊥).2, shifted_submodule_shift.bottom_submodule_card_is_zero, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation])).symm
theorem lattice_map_inf (S S' : A.M.Sub ι) : A.map_stab ℓ (S ⊓ S') = A.map_stab ℓ S ⊓ A.map_stab ℓ S' := by
  classical
  simpa only [int_matrix_map_one_gaussian_theta_transformations, sub_comap_one] using A.index_map_matrix ℓ 1 S S'
theorem lattice_map_smul_submodule_elimination_and_entropy (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.map_stab ℓ (psi_bot_comap t S) = A.map_stab ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ := by
  rw [A.index_map_matrix, base_change_bot]
private theorem lattice_map_finset_inf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.map_stab ℓ (s.inf fun j => (S j).reindex_T (matrix_map_int_to_ring ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.map_stab ℓ (S j)).reindex_T (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using map_top_is_identity ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.index_map_matrix, ih, inf_assoc, inf_comm (s.inf _)]
theorem lattice_map_prod {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.map_stab ℓ (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S : A.M.Sub (ι × J)) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => A.map_stab ℓ (S j) := by
  have h := lattice_map_finset_inf ℓ Finset.univ (fun j => indicator_matrix_entropy_decomposition_determinant_2 ℤ fun i : ι => (i, j)) S
  simp only [map_diagonal_matrix, ← sub_iInf_comap_pi] at h
  rw [h, inf_eq_right]
  exact fun x hx => mem_sub_pow.2 fun p => mem_sub_pow.1 (step_bound_at_zero ℓ (S p.2) (mem_sub_iSup.1 hx p.2)) p.1
open Classical in
theorem lattice_map_diag (U : ι → A.M.Sub Unit) : A.map_stab ℓ (matrix_step_filtration_foundations.singletons_iInf U) =
    Finset.univ.inf fun j => (A.map_stab ℓ (U j)).reindex_T fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := lattice_map_finset_inf ℓ Finset.univ (fun j : ι => indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => j) U
  simp only [map_diagonal_matrix] at h
  rw [diag_inf_eq_finset_inf, h]
  refine inf_eq_right.2 fun x hx => mem_sub_pow.2 fun j => ?_
  have := step_bound_at_zero ℓ (U j) (sub_comap_pi_mem_iff.1 (submodule_inf_mem_iff_submodule_lattice_operations_3.1 hx j (Finset.mem_univ j)))
  rwa [sub_pow_unit_eq_id] at this
theorem lattice_map_of_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.map_stab ℓ (mapped_sub t S) = (A.map_stab ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.base_change_map_commute ℓ t S)
  have h' : matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t = 1 := by rw [← int_matrix_map_mul_gaussian_theta_transformations, h, int_matrix_map_one_gaussian_theta_transformations]
  have e : (1 - matrix_map_int_to_ring ℚ t * matrix_map_int_to_ring ℚ s) = matrix_map_int_to_ring ℚ (1 - t * s) := by
    rw [← int_matrix_map_mul_gaussian_theta_transformations, ← int_matrix_map_one_gaussian_theta_transformations ℚ]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [mapped_sub, sub_map_decomposition h', sub_map_decomposition h, A.index_map_matrix, e, ← top_inf_eq (Sub.reindex_T _ ⊥), lattice_map_smul_submodule_elimination_and_entropy]
  exact inf_le_inf_right _ inf_le_right
theorem lattice_map_measure_scaling (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.map_stab ℓ S).map t) ((A.pl ℓ).T.power_2 ϑ ((A.map_stab ℓ S).map t)) =
      ENNReal.ofReal (ϑ * finite_strict_complete_distance.log_cubed_bound (mapped_sub t S)) := by
  have e := shifted_submodule_shift.matrix_map_submodular_identity t (translated_set_property ℓ S) (lattice_map_smul_submodule_elimination_and_entropy ℓ t S ▸ translated_set_property ℓ (psi_bot_comap t S)) h
  rw [← lattice_map_smul_submodule_elimination_and_entropy, (A.approx_dual_basis ℓ S).2, (A.approx_dual_basis ℓ _).2, finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)) (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem valuation_mul_det [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : mapped_sub t S = ⊤) :
    A.prime_local_relation_measure ℓ (p * t) S = A.prime_local_relation_measure ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (matrix_map_int_to_ring ℚ p).det := by
    rw [matrix_map_int_to_ring, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : mapped_sub (p * t) S = ⊤ := by
    rw [minor_of_product, hS]
    exact Sub.sub_map_top_eq_top (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.map_stab ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.base_change_map_commute ℓ t S).trans (step_bound_at_zero ℓ _)
  unfold mapped_sub at hS hS'
  rw [prime_local_relation_measure, prime_local_relation_measure, hS, hS', map_top_is_identity, ← Sub.sub_map_map,
    shifted_submodule_shift.relation_additive_under_nonsingular_map A ℓ hp ((A.pl ℓ).T.map_preserves t _ (step_mem_chain ℓ S)) hle, shifted_submodule_shift.relation_nonsingular_equals_padic_det A ℓ hp, add_comm]

theorem valuation_of_inverse_zero [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ t S = 0 := 
  (A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric (lattice_map_of_inverse ℓ h S).le
theorem valuation_subadditivity_submodule_elimination_and_entropy (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (s * t) S + (A.pl ℓ).T.rel (A.map_stab ℓ (psi_bot_comap s (mapped_sub t S))) ((A.map_stab ℓ (psi_bot_comap (s * t) S)).map t) =
      A.prime_local_relation_measure ℓ s (mapped_sub t S) + A.prime_local_relation_measure ℓ t S := by
  have hXY : (A.map_stab ℓ S).map t ≤ A.map_stab ℓ (mapped_sub t S) := A.base_change_map_commute ℓ t S
  have hK : A.map_stab ℓ (mapped_sub t S) ⊓ Sub.reindex_T s ⊥ ⊓ (A.map_stab ℓ S).map t = (A.map_stab ℓ S ⊓ Sub.reindex_T (s * t) ⊥).map t := by
    rw [← Sub.sub_comap_comap, sub_map_inf_comap, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.prime_local_relation_measure ℓ (s * t) S = A.prime_local_relation_measure ℓ s (mapped_sub t S) +
      (A.pl ℓ).T.rel ((A.map_stab ℓ (mapped_sub t S)).map s) (((A.map_stab ℓ S).map t).map s) := by
    rw [prime_local_relation_measure, int_matrix_map_mul_gaussian_theta_transformations, ← Sub.sub_map_map, ← Sub.sub_map_map]
    exact (A.pl ℓ).T.rel_add (Sub.sub_map_mono s hXY) (A.base_change_map_commute ℓ s (mapped_sub t S))
  have h₂ := (A.pl ℓ).T.rel_decomposition_submodule_relation_properties s hXY
  rw [← (A.pl ℓ).T.rel_inf_eq_rel (_ ⊓ _), hK] at h₂
  rw [h₁, lattice_map_smul_submodule_elimination_and_entropy, lattice_map_smul_submodule_elimination_and_entropy, add_assoc, ← h₂]
  rfl
theorem smith_normal_form_subadditive_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (s * t) S ≤ A.prime_local_relation_measure ℓ s (mapped_sub t S) + A.prime_local_relation_measure ℓ t S := 
  le_self_add.trans (valuation_subadditivity_submodule_elimination_and_entropy ℓ s t S).le
theorem smith_normal_form_scalar_mul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (q • t) S = A.prime_local_relation_measure ℓ t S + ENNReal.ofReal (padicValInt ℓ q * finite_strict_complete_distance.log_cubed_bound (mapped_sub t S)) := by
  classical
  have e : matrix_map_int_to_ring ℚ (q • t) = (q : ℚ) • matrix_map_int_to_ring ℚ t := by ext; simp
  have hC := (A.pl ℓ).T.map_preserves t _ (step_mem_chain ℓ S)
  have e' : (A.map_stab ℓ S).map (q • t) = (A.pl ℓ).T.power_2 (padicValInt ℓ q) ((A.map_stab ℓ S).map t) := by
    rw [← A.cross_rel ℓ _ hC q hq, Sub.sub_map_map, Matrix.smul_mul, Matrix.one_mul]
  rw [prime_local_relation_measure, e, submodule_map_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit,
    (A.pl ℓ).T.rel_add (sub_map_smul_le_submodule_lattice_operations_3 q t _) (A.base_change_map_commute ℓ t S), e', lattice_map_measure_scaling ℓ t S (Nat.cast_nonneg _), prime_local_relation_measure]
theorem smith_normal_form_block_diagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.prime_local_relation_measure ℓ (Matrix.fromBlocks t 0 0 t') (sub_equiv_congr S S') = A.prime_local_relation_measure ℓ t S + A.prime_local_relation_measure ℓ t' S' := by
  have e : matrix_map_int_to_ring ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (matrix_map_int_to_ring ℚ t) 0 0 (matrix_map_int_to_ring ℚ t') := by
    simp [matrix_map_int_to_ring, Matrix.fromBlocks_map]
  rw [prime_local_relation_measure, e, sub_map_fromBlocks, A.sub_module_cond, A.sub_module_cond, sub_map_fromBlocks, distance_structure_entropy_decomposition_determinant.rel_prod_add, prime_local_relation_measure, prime_local_relation_measure]
theorem smith_normal_form_submatrix_equiv {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.prime_local_relation_measure ℓ (t.submatrix f.symm e.symm) (bounded_equiv e S) = A.prime_local_relation_measure ℓ t S := by
  classical
  have he : indicator_matrix_entropy_decomposition_determinant_2 ℤ e * indicator_matrix_entropy_decomposition_determinant_2 ℤ e.symm = 1 := by ext; simp [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2, indicator_matrix_entropy_decomposition_determinant_2, Matrix.one_apply, eq_comm]
  have hf : indicator_matrix_entropy_decomposition_determinant_2 ℤ f * indicator_matrix_entropy_decomposition_determinant_2 ℤ f.symm = 1 := by ext; simp [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2, indicator_matrix_entropy_decomposition_determinant_2, Matrix.one_apply, eq_comm]
  have hc : t.submatrix f.symm e.symm * indicator_matrix_entropy_decomposition_determinant_2 ℤ e.symm = indicator_matrix_entropy_decomposition_determinant_2 ℤ f.symm * t := by
    rw [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2 f.symm]
    ext; simp [indicator_matrix_entropy_decomposition_determinant_2, Matrix.mul_apply, Equiv.eq_symm_apply, @eq_comm _ (e _)]
  have h₁ : mapped_sub (t.submatrix f.symm e.symm) (mapped_sub (indicator_matrix_entropy_decomposition_determinant_2 ℤ e.symm) S) = mapped_sub (indicator_matrix_entropy_decomposition_determinant_2 ℤ f.symm) (mapped_sub t S) := by
    rw [← minor_of_product, hc, minor_of_product]
  have h₂ := lattice_map_of_inverse ℓ he S
  have h₃ := lattice_map_of_inverse ℓ hf (mapped_sub t S)
  unfold mapped_sub at h₁ h₂ h₃
  rw [prime_local_relation_measure, bounded_equiv, map_equiv_is_permutation, ← map_diagonal_matrix, h₁, h₂, h₃, Sub.sub_map_map, hc, ← Sub.sub_map_map, distance_structure_entropy_decomposition_determinant.rel_map_map_eq_rel_of_split _ hf,
    prime_local_relation_measure]
theorem smith_normal_form_group_action_invariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ t ((A.act.hom g).app ι S) = A.prime_local_relation_measure ℓ t S := by
  rw [prime_local_relation_measure, ← (A.act.hom g).graded_component_homomorphism_compat, ← A.param_eq_average, ← A.param_eq_average, ← (A.universal_parametrization_main ℓ).map g t _ (step_mem_chain ℓ S),
    (A.universal_parametrization_main ℓ).rel g _ (step_mem_chain ℓ _) _ ((A.pl ℓ).T.map_preserves t _ (step_mem_chain ℓ S)), prime_local_relation_measure]
theorem adic_val_eq_smith_invariant_identity [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.prime_join_defect ℓ S S' = A.local_relative_measure ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (sub_equiv_congr S S') := by
  have e : matrix_map_int_to_ring ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    rw [matrix_map_int_to_ring, Matrix.fromCols_map, ← matrix_map_int_to_ring, int_matrix_map_one_gaussian_theta_transformations]
  rw [local_relative_measure, e, sub_map_fromCols, A.sub_module_cond, sub_map_fromCols, prime_join_defect]
  simp only [Sub.sub_map_one]
theorem smith_invariant_to_real (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.local_relative_measure ℓ t S = (A.prime_local_relation_measure ℓ t S).toReal := rfl
theorem smith_invariant_finite_of_valuation_finite {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.total_log_prime_weighted_measure t S ≠ ∞) : A.prime_local_relation_measure ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
private theorem log_smith_invariant_real_product (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.prime_local_relation_measure ℓ t S).toReal = Real.log ℓ * A.local_relative_measure ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), smith_invariant_to_real]
theorem volume_to_real_of_finite {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.total_log_prime_weighted_measure t S ≠ ∞) : A.galois_action_hom t S = (A.total_log_prime_weighted_measure t S).toReal := by
  rw [total_log_prime_weighted_measure, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), galois_action_hom]
  simp only [log_smith_invariant_real_product]
theorem summable_log_adic_invariant {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.total_log_prime_weighted_measure t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.local_relative_measure ℓ t S := by
  simpa only [log_smith_invariant_real_product] using ENNReal.summable_toReal h
theorem valuation_scalar_mul_submodule_elimination_and_entropy {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure (q • t) S = A.total_log_prime_weighted_measure t S + ENNReal.ofReal (finite_strict_complete_distance.log_cubed_bound (mapped_sub t S) * Real.log |(q : ℝ)|) := by
  have hsum := (log_absval_as_sum_padic_valuations q).mul_left (finite_strict_complete_distance.log_cubed_bound (mapped_sub t S))
  have hpos : ∀ ℓ : Nat.Primes, 0 ≤ finite_strict_complete_distance.log_cubed_bound (mapped_sub t S) * (Real.log ℓ * padicValInt ℓ q) := fun ℓ =>
    mul_nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hpos hsum.summable, total_log_prime_weighted_measure, total_log_prime_weighted_measure, ← ENNReal.tsum_add]
  refine tsum_congr fun ℓ => ?_
  rw [smith_normal_form_scalar_mul ℓ hq, mul_add, ← ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  congr 2
  ring

variable (P : Nat.Primes)
theorem red_preserves_top_submodule_elimination_and_entropy_3 : A.red P (⊤ : A.M.Sub ι) = ⊤ := 
  finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 le_top (by rw [A.preserves_lattice_configuration_box_element, finite_strict_complete_distance.val_top_formula, finite_strict_complete_distance.val_top_formula, A.mass, (A.res P).mass])
theorem red_preserves_bot_submodule_elimination_and_entropy : A.red P (⊥ : A.M.Sub ι) = ⊥ := 
  (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 bot_le (by rw [A.preserves_lattice_configuration_box_element, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation])).symm
private theorem red_map_monotone {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map (matrix_map_int_to_ring ℚ t) ≤ S') :
    (A.red P S).map (matrix_map_int_to_ring _ t) ≤ A.red P S' := (A.transfer_map_matrix_compatibility P t S).1.trans ((A.red P).monotone h)
theorem red_commutes_with_sup_iInf (U : ι → A.M.Sub Unit) : A.red P (matrix_step_filtration_foundations.singletons_iInf U) = matrix_step_filtration_foundations.singletons_iInf fun j => A.red P (U j) := by
  classical
  rw [diag_inf_eq_finset_inf, diag_inf_eq_finset_inf]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (sub_iInf_le_of_partition _ _ (indicator_matrix_singleton_partition _ ι) fun j => ?_)
  · rw [← map_diagonal_matrix]
    exact submodule_map_le_comap_iff.1 (red_map_monotone P (submodule_map_le_comap_iff.2 (map_diagonal_matrix ℚ _ ▸ Finset.inf_le hj)))
  · rw [← map_diagonal_transpose]
    exact red_map_monotone P (map_diagonal_transpose ℚ _ ▸ submodule_map_le_inf_valuation U j)
theorem red_prod_sub_commute {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S : A.M.Sub (ι × J)) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => A.red P (S j) := by
  classical
  rw [sub_iInf_comap_pi fun j => A.red P (S j)]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (sub_iInf_le_of_partition _ _ (indicator_matrix_partition_of_identity _ ι J) fun j => ?_)
  · rw [← map_diagonal_matrix, sub_iInf_comap_pi]
    exact submodule_map_le_comap_iff.1 (red_map_monotone P (submodule_map_le_comap_iff.2 (map_diagonal_matrix ℚ _ ▸ Finset.inf_le hj)))
  · rw [← map_diagonal_transpose]
    exact red_map_monotone P (map_diagonal_transpose ℚ _ ▸ sub_map_pi_le_iInf S j)
theorem red_inf_le_inf_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.reindex_T (matrix_map_int_to_ring ℚ t)) ≤ A.red P S ⊓ (A.red P S').reindex_T (matrix_map_int_to_ring _ t) := 
  le_inf ((A.red P).monotone inf_le_left)
    (submodule_map_le_comap_iff.1 (red_map_monotone P (submodule_map_le_comap_iff.2 inf_le_right)))
theorem red_height_inequality (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.prime_local_relation_measure P t S ≠ ∞) :
    valued_lattice.join_meet_val_diff (A.red P (mapped_sub t S)) (X.map (matrix_map_int_to_ring _ t) : (A.res P).M.Sub κ) +
      valued_lattice.join_meet_val_diff (A.red P (psi_bot_comap t S)) (X ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring _ t) ⊥) ≤
    valued_lattice.join_meet_val_diff (A.red P S) X + 2 * A.local_relative_measure P t S := by
  obtain ⟨hle, hrel⟩ := A.transfer_map_matrix_compatibility P t S
  have existence_of_differentiable_determinant_function : A.red P (psi_bot_comap t S) ≤ A.red P S ⊓ Sub.reindex_T (matrix_map_int_to_ring _ t) ⊥ := red_preserves_bot_submodule_elimination_and_entropy (ι := κ) P ▸ red_inf_le_inf_map P t S ⊥
  have h₁ : valued_lattice.join_meet_val_diff (A.red P (mapped_sub t S)) ((A.red P S).map (matrix_map_int_to_ring _ t) : (A.res P).M.Sub κ) ≤ A.local_relative_measure P t S := by
    rw [finite_strict_complete_distance.dist_eq_rank_sub hle, ← finite_strict_complete_distance.rel_toReal_eq_rank_sub hle]
    exact ENNReal.toReal_mono h hrel
  have h₂ : valued_lattice.join_meet_val_diff (A.red P (psi_bot_comap t S)) (A.red P S ⊓ Sub.reindex_T (matrix_map_int_to_ring _ t) ⊥) =
      valued_lattice.join_meet_val_diff (A.red P (mapped_sub t S)) ((A.red P S).map (matrix_map_int_to_ring _ t) : (A.res P).M.Sub κ) := by
    have e := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ t) S
    have e' := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring _ t) (A.red P S)
    rw [valued_lattice.dist_comm_modular_lattice_metric_2, finite_strict_complete_distance.dist_eq_rank_sub existence_of_differentiable_determinant_function, finite_strict_complete_distance.dist_eq_rank_sub hle, A.preserves_lattice_configuration_box_element, A.preserves_lattice_configuration_box_element]
    rw [A.preserves_lattice_configuration_box_element] at e'
    linarith
  have h₃ := finite_strict_complete_distance.dist_map_subadditive (matrix_map_int_to_ring _ t) (A.red P S) X
  have h₄ := valued_lattice.triangle_inequality_relation (A.red P (mapped_sub t S)) ((A.red P S).map (matrix_map_int_to_ring _ t) : (A.res P).M.Sub κ)
    (X.map (matrix_map_int_to_ring _ t))
  have h₅ := valued_lattice.triangle_inequality_relation (A.red P (psi_bot_comap t S)) (A.red P S ⊓ Sub.reindex_T (matrix_map_int_to_ring _ t) ⊥)
    (X ⊓ Sub.reindex_T (matrix_map_int_to_ring _ t) ⊥)
  linarith

end adelic_structure
end entropy_decomposition_determinant
