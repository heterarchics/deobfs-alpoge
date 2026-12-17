module
public import Proofs.submodule_coloring_predicate
import Proofs.padic_val_matrix_rel
import Proofs.padic_val_log_sum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem map_matrix_one_is_one [DecidableEq ι] : matrix_map_int_to_ring R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem map_mul_matrix_submodule_elimination_and_entropy (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrix_map_int_to_ring R (s * t) = matrix_map_int_to_ring R s * matrix_map_int_to_ring R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] [Fintype μ] in
private theorem map_from_cols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    matrix_map_int_to_ring R (Matrix.fromCols s t) = Matrix.fromCols (matrix_map_int_to_ring R s) (matrix_map_int_to_ring R t) := by
  ext i (j | j) <;> rfl
omit [Fintype ι] [Fintype κ] in
private theorem map_from_blocks {ι' κ' : Type} (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    matrix_map_int_to_ring R (Matrix.fromBlocks s 0 0 t) = Matrix.fromBlocks (matrix_map_int_to_ring R s) 0 0 (matrix_map_int_to_ring R t) := by
  ext (i | i) (j | j) <;> simp [matrix_map_int_to_ring]
end Cast

private theorem action_mul_eq_compose (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    g_S_bound (s * t) S = g_S_bound s (g_S_bound t S) := by
  simp only [g_S_bound, map_mul_matrix_submodule_elimination_and_entropy, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
private theorem pi_sub_eq_equiv_reindex_prod {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (U : ι → M.Sub Unit) :
    matrix_step_filtration_foundations.singletons_iInf U = Finset.univ.inf fun j => (U j).preimage_2 (matrix_map_int_to_ring K (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun _ : Unit => j)) := by
  simp only [matrix_map_int_to_ring, ← Int.coe_castRingHom, indicator_matrix_map_ring_hom, Finset.inf_univ_eq_iInf]
  rfl
private theorem sub_supr_eq_inf_comap {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {J : Type} [Fintype J] (X : J → M.Sub ι) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x X = Finset.univ.inf fun j => (X j).preimage_2 (matrix_map_int_to_ring K (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun i : ι => (i, j))) := by
  rw [eq_inf_preimage X]
  simp only [matrix_map_int_to_ring, ← Int.coe_castRingHom, indicator_matrix_map_ring_hom]
private theorem map_single_le_inf {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} [DecidableEq ι] (U : ι → M.Sub Unit)
    (j : ι) :
    (U j).map (indicator_matrix_entropy_decomposition_determinant_3 K fun _ : Unit => j).transpose ≤
      Finset.univ.inf fun k => (U k).preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 K fun _ : Unit => k) := by
  rintro _ ⟨x, hx, rfl⟩
  refine submodule_inf_mem_iff_submodule_lattice_operations_4.2 fun k _ => sub_map_pi_iff.2 ?_
  by_cases h : k = j
  · subst h
    simpa [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_3] using hx
  · simp only [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_3, Matrix.transpose_apply, h, ite_false, _root_.zero_smul,
      Finset.sum_const_zero]
    exact (U k).1.zero_mem
private theorem inf_eq_pow_inf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.stab_preserved_under ℓ (s.inf fun j => (S j).preimage_2 (matrix_map_int_to_ring ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.stab_preserved_under ℓ (S j)).preimage_2 (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty, inf_top_eq]
    exact (A.T_structure_bundle ℓ).top_equals_T_o A.mass
  | insert j s hj ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.image_intersection, ih]
    ac_rfl
theorem top_equals_T_o : A.stab_preserved_under ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.T_structure_bundle ℓ).top_equals_T_o A.mass
theorem bot_eq_bot : A.stab_preserved_under ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.T_structure_bundle ℓ).bot_eq_bot
theorem submodule_map_inf (S S' : A.M.Sub ι) : A.stab_preserved_under ℓ (S ⊓ S') = A.stab_preserved_under ℓ S ⊓ A.stab_preserved_under ℓ S' :=
  (A.T_structure_bundle ℓ).submodule_map_inf S S'
theorem eq_inf_x (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.stab_preserved_under ℓ (psi_bot_comap t S) = A.stab_preserved_under ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ := by
  change A.stab_preserved_under ℓ (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ t) ⊥) = _
  rw [A.image_intersection, bot_eq_bot]
theorem eq_submodule_elimination_and_entropy {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.stab_preserved_under ℓ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × J)) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => A.stab_preserved_under ℓ (S j) := by
  classical
  rw [sub_supr_eq_inf_comap, inf_eq_pow_inf, eq_inf_preimage]
  refine inf_eq_right.2 fun x hx => mem_sub_pow.2 fun p => ?_
  have hj := sub_map_pi_iff.mp ((submodule_inf_mem_iff_submodule_lattice_operations_4.mp hx) p.2 (Finset.mem_univ _))
  exact mem_sub_pow.1 ((A.approx_dual_basis ℓ (S p.2)).1.2.1 hj) p.1
open Classical in
theorem eq_inf_indicator (U : ι → A.M.Sub Unit) : A.stab_preserved_under ℓ (matrix_step_filtration_foundations.singletons_iInf U) =
    Finset.univ.inf fun j => (A.stab_preserved_under ℓ (U j)).preimage_2 fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [pi_sub_eq_equiv_reindex_prod, inf_eq_pow_inf]
  refine inf_eq_right.2 fun x hx => mem_sub_pow.2 fun j => ?_
  have hj := sub_map_pi_iff.mp ((submodule_inf_mem_iff_submodule_lattice_operations_4.mp hx) j (Finset.mem_univ j))
  exact mem_sub_pow.1 ((A.approx_dual_basis ℓ (U j)).1.2.1 hj) ()
theorem map_of_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.stab_preserved_under ℓ (g_S_bound t S) = (A.stab_preserved_under ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.homomorphism_commutes_with_map ℓ t S)
  have hq : matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t = 1 := by
    rw [← map_mul_matrix_submodule_elimination_and_entropy, h, map_matrix_one_is_one]
  have hsub : (1 : Matrix κ κ ℚ) - matrix_map_int_to_ring ℚ t * matrix_map_int_to_ring ℚ s = matrix_map_int_to_ring ℚ (1 - t * s) := by
    rw [show matrix_map_int_to_ring ℚ (1 - t * s) = matrix_map_int_to_ring ℚ 1 - matrix_map_int_to_ring ℚ (t * s) from
      Matrix.map_sub _ (fun a b => Int.cast_sub a b) _ _, map_mul_matrix_submodule_elimination_and_entropy,
      map_matrix_one_is_one]
  have e : g_S_bound t S = ((⊤ : A.M.Sub κ) ⊓ preimage_2 (matrix_map_int_to_ring ℚ s) S) ⊓ preimage_2 (matrix_map_int_to_ring ℚ (1 - t * s)) ⊥ := by
    change map (matrix_map_int_to_ring ℚ t) S = _
    rw [sub_map_complement_decomposition hq, hsub, top_inf_eq, inf_comm]
  rw [e, A.image_intersection, A.image_intersection, bot_eq_bot, sub_map_complement_decomposition h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
theorem rel_scaled_eq_enlarge_times_measure (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.stab_preserved_under ℓ S).map t) ((A.pl ℓ).T.power_2 ϑ ((A.stab_preserved_under ℓ S).map t)) =
      ENNReal.ofReal (ϑ * finite_strict_complete_distance.is_pow_of_succ (g_S_bound t S)) := by
  have hX := A.approx_dual_basis ℓ S
  have hK := A.approx_dual_basis ℓ (psi_bot_comap t S)
  rw [eq_inf_x] at hK
  have e := shifted_submodule_shift.rel_mapped_scaling_decomposition t hX.1 hK.1 h
  rw [hK.2, hX.2, finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)) (mul_nonneg h (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem measure_mul_add_det_padic_val [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : g_S_bound t S = ⊤) :
    A.prime_local_relation_measure ℓ (p * t) S = A.prime_local_relation_measure ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hY : (A.stab_preserved_under ℓ S).map t ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.map_preserves t _ (A.approx_dual_basis ℓ S).1.1
  have hS' : matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ t) S = ⊤ := hS
  have hle : (A.stab_preserved_under ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι :=
    (A.homomorphism_commutes_with_map ℓ t S).trans (by rw [hS', top_equals_T_o])
  have hu : IsUnit (matrix_map_int_to_ring ℚ p).det := by
    rw [show (matrix_map_int_to_ring ℚ p).det = ((p.det : ℤ) : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have existence_special_eigenvector : matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (p * t)) S = ⊤ := by
    rw [map_mul_matrix_submodule_elimination_and_entropy, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hS']
    exact submodule_top_map_eq_top (Matrix.mul_nonsing_inv _ hu)
  unfold prime_local_relation_measure
  rw [existence_special_eigenvector, hS', top_equals_T_o, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, shifted_submodule_shift.rel_pow_map_decomposition A ℓ hp hY hle, shifted_submodule_shift.rel_pow_map_equals_padic_val_det A ℓ hp,
      add_comm]

theorem measure_right_inverse_eq_zero [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ t S = 0 := by
  change (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (g_S_bound t S)) ((A.stab_preserved_under ℓ S).map t) = 0
  rw [map_of_inverse ℓ h, distance_structure_entropy_decomposition_determinant.rel_self_zero_ultrafilter_limit_completeness]
theorem measure_mul_eq_add (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (s * t) S + (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (psi_bot_comap s (g_S_bound t S))) ((A.stab_preserved_under ℓ (psi_bot_comap (s * t) S)).map t) =
      A.prime_local_relation_measure ℓ s (g_S_bound t S) + A.prime_local_relation_measure ℓ t S := by
  have hK : (A.stab_preserved_under ℓ (psi_bot_comap (s * t) S)).map t = (A.stab_preserved_under ℓ S).map t ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 s ⊥ := by
    rw [eq_inf_x, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, sub_map_inf_comap_eq]
  have htX : (A.stab_preserved_under ℓ S).map t ≤ A.stab_preserved_under ℓ (g_S_bound t S) := A.homomorphism_commutes_with_map ℓ t S
  have hsY : (A.stab_preserved_under ℓ (g_S_bound t S)).map s ≤ A.stab_preserved_under ℓ (g_S_bound s (g_S_bound t S)) := A.homomorphism_commutes_with_map ℓ s _
  unfold prime_local_relation_measure
  rw [show matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (s * t)) S = g_S_bound s (g_S_bound t S) from action_mul_eq_compose s t S, hK, ←
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, eq_inf_x,
    (A.pl ℓ).T.rel_add (sub_map_mono s htX) hsY, distance_structure_entropy_decomposition_determinant.rel_decomposition_map _ s htX, add_assoc]
  congr 2
  exact distance_structure_entropy_decomposition_determinant.rel_meet_congr _ (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))))
theorem measure_mul_le_add (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (s * t) S ≤ A.prime_local_relation_measure ℓ s (g_S_bound t S) + A.prime_local_relation_measure ℓ t S :=
  le_self_add.trans_eq (measure_mul_eq_add ℓ s t S)
theorem measure_smul_eq_add_scaled {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (q • t) S = A.prime_local_relation_measure ℓ t S + ENNReal.ofReal (padicValInt ℓ q * finite_strict_complete_distance.is_pow_of_succ (g_S_bound t S)) := by
  classical
  have hc : matrix_map_int_to_ring ℚ (q • t) = (q : ℚ) • matrix_map_int_to_ring ℚ t := by
    ext i j
    simp [matrix_map_int_to_ring]
  have hI : matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (q • t)) S = matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ t) S := by
    refine le_antisymm (hc ▸ map_smul_le _ _ _) ?_
    conv_lhs => rw [← inv_smul_smul₀ (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0) (matrix_map_int_to_ring ℚ t), ← hc]
    exact map_smul_le _ _ _
  have hX : (A.stab_preserved_under ℓ S).map t ∈ (A.pl ℓ).T.C κ := (A.pl ℓ).T.map_preserves t _ (A.approx_dual_basis ℓ S).1.1
  have hm : (A.stab_preserved_under ℓ S).map (q • t) = (A.pl ℓ).T.power_2 (padicValInt ℓ q) ((A.stab_preserved_under ℓ S).map t) := by
    rw [← A.cross_rel ℓ _ hX q hq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, Matrix.smul_mul, Matrix.one_mul]
  unfold prime_local_relation_measure
  rw [hI, hm, (A.pl ℓ).T.rel_add ((A.pl ℓ).T.infl_bound_via _ (Nat.cast_nonneg _) _ hX) (A.homomorphism_commutes_with_map ℓ t S),
    rel_scaled_eq_enlarge_times_measure ℓ t S (Nat.cast_nonneg _)]
theorem measure_block_diag_add {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.prime_local_relation_measure ℓ (Matrix.fromBlocks t 0 0 t') (add_bounded_sub_properties S S') = A.prime_local_relation_measure ℓ t S + A.prime_local_relation_measure ℓ t' S' := by
  unfold prime_local_relation_measure
  rw [map_from_blocks, sub_map_fromBlocks_eq_prod, A.sub_module_cond, A.sub_module_cond, sub_map_fromBlocks_eq_prod, distance_structure_entropy_decomposition_determinant.rel_comap_additive]
theorem measure_submatrix_equiv_invariant {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.prime_local_relation_measure ℓ (t.submatrix f.symm e.symm) (equiv_index e S) = A.prime_local_relation_measure ℓ t S := by
  classical
  have hP : ∀ {α β : Type} [Fintype α] [Fintype β] (g : α ≃ β), equivalence_permutation_matrix ℤ g.symm * equivalence_permutation_matrix ℤ g = 1 := by
    intro α β _ _ g
    ext a b
    simp [equivalence_permutation_matrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hc : ∀ {α β : Type} (g : α ≃ β), matrix_map_int_to_ring ℚ (equivalence_permutation_matrix ℤ g) = equivalence_permutation_matrix ℚ g := by
    intro α β g
    ext a b
    simp [matrix_map_int_to_ring, equivalence_permutation_matrix, apply_ite]
  have key : t.submatrix f.symm e.symm * equivalence_permutation_matrix ℤ e = equivalence_permutation_matrix ℤ f * t := by
    ext k i
    simp only [equivalence_permutation_matrix, Matrix.mul_apply, Matrix.submatrix_apply, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    simp
    simp [← Equiv.eq_symm_apply]
  have hS : equiv_index e S = g_S_bound (equivalence_permutation_matrix ℤ e) S := by
    change matroid_structure_entropy_decomposition_determinant_4.Sub.map (equivalence_permutation_matrix ℚ e) S = matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (equivalence_permutation_matrix ℤ e)) S
    rw [hc]
  unfold prime_local_relation_measure
  rw [show matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (t.submatrix f.symm e.symm)) (equiv_index e S) = g_S_bound (equivalence_permutation_matrix ℤ f) (g_S_bound t S)
      by
      rw [hS]
      change g_S_bound _ (g_S_bound (equivalence_permutation_matrix ℤ e) S) = _
      rw [← action_mul_eq_compose, ← action_mul_eq_compose, key],
    hS, map_of_inverse ℓ (hP e) S, map_of_inverse ℓ (hP f) (g_S_bound t
        S), matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, key, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp,
    distance_structure_entropy_decomposition_determinant.rel_map_left_inverse _ (hP f)]
theorem measure_group_action_invariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ t ((A.act.hom g).app ι S) = A.prime_local_relation_measure ℓ t S := by
  unfold prime_local_relation_measure
  have hC : ∀ {α : Type} [Fintype α] (X : A.M.Sub α), A.stab_preserved_under ℓ X ∈ (A.pl ℓ).T.C α :=
    fun X => (A.approx_dual_basis ℓ X).1.1
  rw [← (A.act.hom g).graded_component_homomorphism_compat, ← A.param_eq_average, ← A.param_eq_average, ← (A.universal_parametrization_main ℓ).map g t _ (hC S),
    (A.universal_parametrization_main ℓ).rel g _ (hC _) _ ((A.pl ℓ).T.map_preserves t _ (hC S))]
theorem eq_identity_cols [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.prime_join_defect ℓ S S' = A.local_relative_measure ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (add_bounded_sub_properties S S') := by
  simp only [prime_join_defect, local_relative_measure, add_bounded_sub_properties, map_from_cols, map_matrix_one_is_one, sub_map_fromCols_eq_sup,
    Sub.map_one_eq_self, A.sub_module_cond]
theorem eq_measure_toReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.local_relative_measure ℓ t S = (A.prime_local_relation_measure ℓ t S).toReal :=
  rfl
theorem finite_implies_measure_finite {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.total_log_prime_weighted_measure t S ≠ ∞) : A.prime_local_relation_measure ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem eq_toReal {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.total_log_prime_weighted_measure t S ≠ ∞) : A.delta_i t S = (A.total_log_prime_weighted_measure t S).toReal := by
  unfold matroid_structure_entropy_decomposition_determinant_3.delta_i matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure
  rw [ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_implies_measure_finite ℓ h)]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), eq_measure_toReal]
theorem summable_log_primes_times {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.total_log_prime_weighted_measure t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.local_relative_measure ℓ t S :=
  (ENNReal.summable_toReal h).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), eq_measure_toReal]
theorem smul_eq_add_log {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure (q • t) S = A.total_log_prime_weighted_measure t S + ENNReal.ofReal (finite_strict_complete_distance.is_pow_of_succ (g_S_bound t S) * Real.log |(q : ℝ)|) := by
  have hs : HasSum (fun ℓ : Nat.Primes => Real.log ℓ * (padicValInt ℓ q * finite_strict_complete_distance.is_pow_of_succ (g_S_bound t S)))
      (finite_strict_complete_distance.is_pow_of_succ (g_S_bound t S) * Real.log |(q : ℝ)|) := by
    convert (has_sum_log_padic_val_int q).mul_right (finite_strict_complete_distance.is_pow_of_succ (g_S_bound t S)) using 1
    · funext ℓ
      ring
    · ring
  have e : ∀ ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.prime_local_relation_measure ℓ (q • t) S =
      ENNReal.ofReal (Real.log ℓ) * A.prime_local_relation_measure ℓ t S +
        ENNReal.ofReal (Real.log ℓ * (padicValInt ℓ q * finite_strict_complete_distance.is_pow_of_succ (g_S_bound t S))) := fun ℓ => by
    rw [measure_smul_eq_add_scaled ℓ hq, mul_add, ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  unfold matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure
  rw [tsum_congr e, ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg
    (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule
        _))) hs.summable, hs.tsum_eq]

variable (P : Nat.Primes)
private theorem red_map_le_of_sub_le {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (matrix_map_int_to_ring ℚ t) ≤ S') : (A.red P S).map (matrix_map_int_to_ring _ t) ≤ A.red P S' :=
  (A.image_map_matrix_compatibility P t S).1.trans ((A.red P).monotone h)
private theorem red_inf_commutes_with_matrix_map {J α : Type} [Fintype J] [Fintype α] [DecidableEq ι] (p : J → Matrix α ι ℤ)
    (i : J → Matrix ι α ℤ) (hs : ∑ j, i j * p j = 1) (U : J → A.M.Sub α)
    (hU : ∀ j, (U j).map (matrix_map_int_to_ring ℚ (i j)) ≤ Finset.univ.inf fun k => (U k).preimage_2 (matrix_map_int_to_ring ℚ (p k))) :
    A.red P (Finset.univ.inf fun j => (U j).preimage_2 (matrix_map_int_to_ring ℚ (p j))) =
      Finset.univ.inf fun j => (A.red P (U j)).preimage_2 (matrix_map_int_to_ring _ (p j)) := by
  refine le_antisymm (Finset.le_inf fun j _ => map_le_comap_iff.1 (red_map_le_of_sub_le P
      (map_le_comap_iff.2
    (Finset.inf_le (f := fun k => (U k).preimage_2 (matrix_map_int_to_ring ℚ (p k))) (Finset.mem_univ j))))) ?_
  refine inf_preimage_le_of_partition _ (fun j => matrix_map_int_to_ring _ (i j)) ?_ fun j => red_map_le_of_sub_le P (hU j)
  have e := congrArg (Int.castRingHom (algebraic_closure_zmod P)).mapMatrix hs
  simp only [map_sum, _root_.map_one] at e
  rw [← e]
  exact Finset.sum_congr rfl fun j _ => (map_mul_matrix_submodule_elimination_and_entropy _ (i j) (p j)).symm
theorem red_preserves_top_additive_combinatorics_sieve : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 le_top <| by
    rw [A.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_top_formula, finite_strict_complete_distance.rank_top_formula, A.toadmissible_structure_entropy_decomposition_determinant.mass, (A.res P).mass]
theorem red_of_bot_is_bot : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 bot_le <| by rw [A.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_bot_zero]).symm
theorem red_commutes_with_supr (U : ι → A.M.Sub Unit) : A.red P (matrix_step_filtration_foundations.singletons_iInf U) = matrix_step_filtration_foundations.singletons_iInf fun j => A.red P (U j) := by
  classical
  rw [pi_sub_eq_equiv_reindex_prod, pi_sub_eq_equiv_reindex_prod,
    red_inf_commutes_with_matrix_map P _ (fun j => (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun _ : Unit => j).transpose) (sum_singleton_indicator_eq_one _ ι)]
  intro j
  simpa only [matrix_map_int_to_ring, ← Int.coe_castRingHom, Matrix.transpose_map, indicator_matrix_map_ring_hom] using map_single_le_inf U j
theorem red_commutes_with_sigma_map {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × J)) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => A.red P (S j) := by
  classical
  rw [sub_supr_eq_inf_comap, sub_supr_eq_inf_comap,
    red_inf_commutes_with_matrix_map P _ (fun j => (indicator_matrix_entropy_decomposition_determinant_3 ℤ fun i : ι => (i, j)).transpose) (sum_indicator_transpose_mul_eq_one _ ι J)]
  intro j
  rw [← sub_supr_eq_inf_comap]
  simpa only [matrix_map_int_to_ring, ← Int.coe_castRingHom, Matrix.transpose_map, indicator_matrix_map_ring_hom] using map_pairing_le S j
theorem red_commut_with_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.preimage_2 (matrix_map_int_to_ring ℚ t)) ≤ A.red P S ⊓ (A.red P S').preimage_2 (matrix_map_int_to_ring _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (map_le_comap_iff.1 (red_map_le_of_sub_le P (map_le_comap_iff.2 inf_le_right)))
theorem red_triangle_inequality (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.prime_local_relation_measure P t S ≠ ∞) :
    valued_lattice.D1_lt_d (A.red P (g_S_bound t S)) (X.map (matrix_map_int_to_ring _ t) : (A.res P).M.Sub κ) +
      valued_lattice.D1_lt_d (A.red P (psi_bot_comap t S)) (X ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring _ t) ⊥) ≤
    valued_lattice.D1_lt_d (A.red P S) X + 2 * A.local_relative_measure P t S := by
  set c := matrix_map_int_to_ring (algebraic_closure_zmod P) t
  set T := A.red P S
  obtain ⟨hI, hrel⟩ := A.image_map_matrix_compatibility P t S
  have h_choose_witness_2 : valued_lattice.D1_lt_d (A.red P (g_S_bound t S)) (T.map c) ≤ A.local_relative_measure P t S := by
    rw [finite_strict_complete_distance.dist_of_le hI, ← finite_strict_complete_distance.rel_toReal_eq_rank_diff hI, eq_measure_toReal]
    exact ENNReal.toReal_mono h hrel
  have hK : A.red P (psi_bot_comap t S) ≤ T ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 c ⊥ := by
    refine le_inf ((A.red P).monotone inf_le_left) (map_le_comap_iff.1 ?_)
    rw [← red_of_bot_is_bot (A := A) P]
    exact red_map_le_of_sub_le P (map_le_comap_iff.2 inf_le_right)
  have h_val_equiv : valued_lattice.D1_lt_d (A.red P (psi_bot_comap t S)) (T ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 c ⊥) ≤ A.local_relative_measure P t S := by
    have := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ t) S
    have := finite_strict_complete_distance.rank_map_decomposition c T
    have := A.preserves_lattice_configuration_box_element P (g_S_bound t S)
    have := A.preserves_lattice_configuration_box_element P (psi_bot_comap t S)
    have := A.preserves_lattice_configuration_box_element P S
    rw [finite_strict_complete_distance.dist_of_le hI] at h_choose_witness_2
    rw [valued_lattice.dist_comm_modular_lattice_metric_3, finite_strict_complete_distance.dist_of_le hK]
    simp only [g_S_bound, psi_bot_comap] at *
    linarith
  linarith [finite_strict_complete_distance.rank_diff_map_kernel_subadditive c T X,
    valued_lattice.edist_triangle_inequality (A.red P (g_S_bound t S)) (T.map c) (X.map c),
    valued_lattice.edist_triangle_inequality (A.red P (psi_bot_comap t S)) (T ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 c ⊥) (X ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 c ⊥)]

end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
