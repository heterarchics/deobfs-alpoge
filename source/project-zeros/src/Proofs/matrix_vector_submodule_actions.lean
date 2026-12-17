module
public import Proofs.matrix_map_submodule_elimination
public import Proofs.subadditive_boundedness

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open matroid_structure_entropy_decomposition_determinant_3

variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section group_action_on_matroid
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem mulVec_apply_x (t : Matrix κ ι R) (x : ι → W) (k : κ) : base_tag_true W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem tensor_action_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : base_tag_true W (s * t) x = base_tag_true W s (base_tag_true W t x) :=
  entropy_decomposition_determinant.tensor_action_mul s t x

omit [Fintype κ] in
theorem equiv_reindex_apply (e : ι ≃ κ) (x : ι → W) : base_tag_true W (equivalence_permutation_matrix R e) x = x ∘ e.symm := by
  funext k
  rw [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_eq_single (e.symm k) (fun i _ hi => ?_) (by simp)]
  · simp [equivalence_permutation_matrix]
  · simp [equivalence_permutation_matrix, show e i ≠ k from fun h => hi (by rw [← h, e.symm_apply_apply])]

omit [Fintype κ] [Fintype κ'] in
theorem block_diag_matrix_vec (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    base_tag_true W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (base_tag_true W t (x ∘ .inl)) (base_tag_true W t' (x ∘ .inr)) := by
  rw [entropy_decomposition_determinant.block_diag_matrix_vec]; simp; rfl

theorem sum_inl_reindex_eq_inl_comp (x : ι ⊕ κ → W) : base_tag_true W (matrix_map_int_to_ring R (left_inclusion_matrix ι κ)) x = x ∘ .inl := by
  funext i; simp [entropy_decomposition_determinant.mulVec_apply_x, matrix_map_int_to_ring, left_inclusion_matrix]

omit [Fintype ι] in
theorem sum_elim_inl_zero (x : κ → W) : base_tag_true W (matrix_map_int_to_ring R (right_inclusion_matrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  rcases j with i | k
  · simp [entropy_decomposition_determinant.mulVec_apply_x, matrix_map_int_to_ring, right_inclusion_matrix]
  · rw [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_eq_single k (fun k' _ h => by simp [matrix_map_int_to_ring, right_inclusion_matrix, Ne.symm h]) (by simp)]
    simp [matrix_map_int_to_ring, right_inclusion_matrix]
end group_action_on_matroid

omit [Fintype ι] in
theorem submodule_extensionality {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (SetLike.ext h)

theorem mem_map_iff_exists {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, base_tag_true A.M.W t x = y := Submodule.mem_map

private theorem mem_preimage_iff_x {t : Matrix κ ι ℚ} {S : A.M.Sub κ} {y} :
    y ∈ (S.preimage_2 t).1 ↔ base_tag_true A.M.W t y ∈ S.1 := Submodule.mem_comap

private theorem submodule_inf_membership {S S' : A.M.Sub ι} {y} : y ∈ (S ⊓ S').1 ↔ y ∈ S.1 ∧ y ∈ S'.1 := Iff.rfl

theorem mem_reindex_iff_comp {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (equiv_index e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [mem_map_iff_exists]
  simp only [equiv_reindex_apply]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, fun h => ⟨y ∘ e, h, by funext k; simp⟩⟩
  convert hx using 1; subst hxy; funext i; simp

theorem mem_sup_sum_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (add_bounded_sub_properties S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem mem_comap_sum_map_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [flat, mem_preimage_iff_x, sum_elim_inl_zero]

theorem sub_sum_inl_mem_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (submodule_map_sum_elim_zero S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [submodule_map_sum_elim_zero, mem_map_iff_exists]
  simp only [sum_inl_reindex_eq_inl_comp]
  exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x ∘ .inr, by rwa [← hxy, Sum.elim_comp_inl_inr]⟩,
    fun ⟨z, hz⟩ => ⟨_, hz, Sum.elim_comp_inl y z⟩⟩

omit [Fintype κ] in
theorem mem_iinf_iff [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  rw [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => trivial
  | insert j T _ ih => rw [Finset.inf_insert]; exact ⟨h j, ih⟩

theorem pi_mem_iff_forall {U : ι → A.M.Sub Unit} {y} : y ∈ (matrix_step_filtration_foundations.singletons_iInf U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  classical
  rw [matrix_step_filtration_foundations.singletons_iInf, mem_iinf_iff]
  refine forall_congr' fun j => ?_
  change base_tag_true A.M.W _ y ∈ (U j).1 ↔ _
  convert Iff.rfl using 3
  change y j = ∑ i, (if i = j then (1 : ℚ) else 0) • y i
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]; simp

theorem map_equiv_refl (S : A.M.Sub ι) : equiv_index (.refl ι) S = S :=
  submodule_extensionality fun y => by rw [mem_reindex_iff_comp]; rfl

theorem comap_comp_2 (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : equiv_index f (equiv_index e S) = equiv_index (e.trans f) S :=
  submodule_extensionality fun y => by rw [mem_reindex_iff_comp, mem_reindex_iff_comp, mem_reindex_iff_comp]; rfl

theorem comap_sum_congr (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    equiv_index (e.sumCongr f) (add_bounded_sub_properties S S') = add_bounded_sub_properties (equiv_index e S) (equiv_index f S') :=
  submodule_extensionality fun y => by rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff, mem_reindex_iff_comp, mem_reindex_iff_comp]; rfl

theorem comap_sum_comm (S : A.M.Sub ι) (S' : A.M.Sub κ) : equiv_index (.sumComm ι κ) (add_bounded_sub_properties S S') = add_bounded_sub_properties S' S :=
  submodule_extensionality fun y => by rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff]; exact and_comm

theorem comap_sum_assoc (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    equiv_index (.sumAssoc ι κ μ) (add_bounded_sub_properties (add_bounded_sub_properties S S') S'') = add_bounded_sub_properties S (add_bounded_sub_properties S' S'') :=
  submodule_extensionality fun y => by rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff, mem_sup_sum_iff, mem_sup_sum_iff]; exact and_assoc

theorem comap_empty_sum [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : equiv_index (.emptySum ι κ) (add_bounded_sub_properties S S') = S' := by
  refine submodule_extensionality fun y => ?_
  rw [mem_reindex_iff_comp, mem_sup_sum_iff, show (y ∘ Equiv.emptySum ι κ) ∘ Sum.inl = 0 from funext fun i => isEmptyElim i]
  exact (and_iff_right S.1.zero_mem).trans (iff_of_eq (congrArg (· ∈ S'.1) (funext fun k => by simp)))

theorem pi_unit_id (U : A.M.Sub Unit) : matrix_step_filtration_foundations.singletons_iInf (fun _ : Unit => U) = U :=
  submodule_extensionality fun y => by rw [pi_mem_iff_forall]; exact ⟨fun h => h (), fun h _ => h⟩

theorem pi_sum_elim_submodule_reindex_membership (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    matrix_step_filtration_foundations.singletons_iInf (Sum.elim U U') = add_bounded_sub_properties (matrix_step_filtration_foundations.singletons_iInf U) (matrix_step_filtration_foundations.singletons_iInf U') :=
  submodule_extensionality fun y => by rw [pi_mem_iff_forall, mem_sup_sum_iff, pi_mem_iff_forall, pi_mem_iff_forall, Sum.forall]; rfl

theorem action_mul_eq_compose (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : g_S_bound (s * t) S = g_S_bound s (g_S_bound t S) :=
  submodule_extensionality fun y => by
    have hc : matrix_map_int_to_ring ℚ (s * t) = matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t := by ext m i; simp [matrix_map_int_to_ring, Matrix.mul_apply]
    simp only [g_S_bound, mem_map_iff_exists, hc, entropy_decomposition_determinant.tensor_action_mul]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, hz⟩, h⟩ => ⟨x, hx, hz ▸ h⟩⟩

theorem matrix_one_smul_submodule [DecidableEq ι] (S : A.M.Sub ι) : g_S_bound (1 : Matrix ι ι ℤ) S = S := by
  have hc : matrix_map_int_to_ring ℚ (1 : Matrix ι ι ℤ) = 1 := by ext i j; simp [matrix_map_int_to_ring, Matrix.one_apply]
  refine submodule_extensionality fun y => ?_
  rw [g_S_bound, hc, mem_map_iff_exists]
  simp only [entropy_decomposition_determinant.matrix_vec_mul_one]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun h => ⟨y, h, rfl⟩⟩

omit [Fintype ι] [Fintype κ] in
private theorem rat_cast_smul_matrix (q : ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (q • t) = (q : ℚ) • matrix_map_int_to_ring ℚ t := by
  ext k i; simp [matrix_map_int_to_ring]

theorem matrix_smul_nonzero_eq {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : g_S_bound (q • t) S = g_S_bound t S := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine submodule_extensionality fun y => ?_
  simp only [g_S_bound, mem_map_iff_exists, rat_cast_smul_matrix, entropy_decomposition_determinant.matrix_vec_mul_smul]
  refine ⟨fun ⟨x, hx, h⟩ => ⟨(q : ℚ) • x, S.1.smul_mem _ hx, by rw [← h, LinearMap.map_smul]⟩,
    fun ⟨x, hx, h⟩ => ⟨(q : ℚ)⁻¹ • x, S.1.smul_mem _ hx, ?_⟩⟩
  rw [← h, LinearMap.map_smul, smul_smul, mul_inv_cancel₀ hq', one_smul]

theorem matrix_submatrix_eq_comap (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    g_S_bound (t.submatrix f.symm id) S = equiv_index f (g_S_bound t S) := by
  refine submodule_extensionality fun y => ?_
  rw [mem_reindex_iff_comp, g_S_bound, g_S_bound, mem_map_iff_exists, mem_map_iff_exists]
  have hact (x : ι → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (t.submatrix f.symm id)) x = base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) x ∘ f.symm :=
    funext fun k => by simp [entropy_decomposition_determinant.mulVec_apply_x, matrix_map_int_to_ring]
  simp only [hact]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [← h]; funext k; simp⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, by rw [h]; funext k; simp⟩⟩

theorem block_matrix_sub_additivity (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    g_S_bound (Matrix.fromBlocks t 0 0 t') (add_bounded_sub_properties S S') = add_bounded_sub_properties (g_S_bound t S) (g_S_bound t' S') := by
  refine submodule_extensionality fun y => ?_
  have hc : matrix_map_int_to_ring ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (matrix_map_int_to_ring ℚ t) 0 0 (matrix_map_int_to_ring ℚ t') := by
    simp [matrix_map_int_to_ring, Matrix.fromBlocks_map]
  simp only [g_S_bound, hc, mem_map_iff_exists, mem_sup_sum_iff, block_diag_matrix_vec]
  refine ⟨fun ⟨x, ⟨hx, hx'⟩, h⟩ => ⟨⟨_, hx, by rw [← h]; rfl⟩, _, hx', by rw [← h]; rfl⟩, ?_⟩
  rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  refine ⟨Sum.elim a b, ⟨ha, hb⟩, funext fun k => ?_⟩
  rcases k with k | k
  exacts [congrFun hay k, congrFun hby k]

theorem flat_commutes_with_sum_sum_comm (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    submodule_map_sum_elim_zero (equiv_index (.sumSumSumComm ι κ ι' κ') (add_bounded_sub_properties X Y)) = add_bounded_sub_properties (submodule_map_sum_elim_zero X) (submodule_map_sum_elim_zero Y) := by
  refine submodule_extensionality fun y => ?_
  simp only [sub_sum_inl_mem_iff, mem_reindex_iff_comp, mem_sup_sum_iff]
  constructor
  · rintro ⟨z, hX, hY⟩
    refine ⟨⟨z ∘ .inl, ?_⟩, z ∘ .inr, ?_⟩
    exacts [by convert hX using 1; funext a; rcases a with a | a <;> rfl,
      by convert hY using 1; funext a; rcases a with a | a <;> rfl]
  · rintro ⟨⟨z, hz⟩, z', hz'⟩
    refine ⟨Sum.elim z z', ?_, ?_⟩
    exacts [by convert hz using 1; funext a; rcases a with a | a <;> rfl,
      by convert hz' using 1; funext a; rcases a with a | a <;> rfl]

theorem flat_commutes_with_disjoint_union (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (equiv_index (.sumSumSumComm ι κ ι' κ') (add_bounded_sub_properties X Y)) = add_bounded_sub_properties (flat X) (flat Y) := by
  refine submodule_extensionality fun y => ?_
  simp only [mem_comap_sum_map_iff, mem_reindex_iff_comp, mem_sup_sum_iff]
  refine and_congr (iff_of_eq (congrArg (· ∈ X.1) ?_)) (iff_of_eq (congrArg (· ∈ Y.1) ?_)) <;>
    funext a <;> rcases a with a | a <;> rfl

theorem disjoint_union_as_inf (S : A.M.Sub ι) (S' : A.M.Sub κ) : add_bounded_sub_properties S S' =
    S.preimage_2 (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) ⊓ S'.preimage_2 (matrix_map_int_to_ring ℚ (left_inclusion_matrix κ ι) * equivalence_permutation_matrix ℚ (.sumComm ι κ)) := by
  refine submodule_extensionality fun y => ?_
  rw [mem_sup_sum_iff, submodule_inf_membership, mem_preimage_iff_x, mem_preimage_iff_x, tensor_action_mul, equiv_reindex_apply, sum_inl_reindex_eq_inl_comp, sum_inl_reindex_eq_inl_comp]
  rfl

theorem lattice_hom_preserves_direct_sum (φ : A.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom A.M.tomatroid_structure_entropy_decomposition_determinant_4) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (add_bounded_sub_properties S S') = add_bounded_sub_properties (φ.app ι S) (φ.app κ S') := by
  rw [disjoint_union_as_inf, disjoint_union_as_inf, map_inf, φ.reindex_t_app, φ.reindex_t_app]

theorem matrix_form_nonneg (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : 0 ≤ A.delta_i t S :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem height_invariant_under_group_action_matrix_word_quotient_entropy (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.delta_i t ((A.act.hom g).app ι S) = A.delta_i t S := by
  simp only [matroid_structure_entropy_decomposition_determinant_3.delta_i, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, matroid_structure_entropy_decomposition_determinant_3.measure_group_action_invariant]

theorem height_submatrix_equiv (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.delta_i (t.submatrix f.symm e.symm) (equiv_index e S) = A.delta_i t S := by
  simp only [matroid_structure_entropy_decomposition_determinant_3.delta_i, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, matroid_structure_entropy_decomposition_determinant_3.measure_submatrix_equiv_invariant]

theorem height_block_diagonal_additive_matrix_word_quotient_entropy (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.sub_module_closure_inductive S)
    (h' : A.sub_module_closure_inductive S') : A.delta_i (Matrix.fromBlocks t 0 0 t') (add_bounded_sub_properties S S') = A.delta_i t S + A.delta_i t' S' := by
  have h₁ := matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 t h; have h₂ := matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 t' h'
  rw [matroid_structure_entropy_decomposition_determinant_3.delta_i, matroid_structure_entropy_decomposition_determinant_3.delta_i, matroid_structure_entropy_decomposition_determinant_3.delta_i, ← (matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times h₁).tsum_add (matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times h₂)]
  refine tsum_congr fun ℓ => ?_
  rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, matroid_structure_entropy_decomposition_determinant_3.measure_block_diag_add,
    ENNReal.toReal_add (matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite ℓ h₁) (matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite ℓ h₂), mul_add]

theorem height_product_inequality_matrix_word_quotient_entropy (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    A.delta_i (s * t) S ≤ A.delta_i s (g_S_bound t S) + A.delta_i t S := by
  have h₁ := matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 t h; have h₂ := matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 s (good_closed_under_matrix_map (matrix_map_int_to_ring ℚ t) h)
  have h₃ := matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 (s * t) h
  have hle : A.total_log_prime_weighted_measure (s * t) S ≤ A.total_log_prime_weighted_measure s (g_S_bound t S) + A.total_log_prime_weighted_measure t S := by
    rw [matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure, matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure, matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun ℓ => by rw [← mul_add]; gcongr; exact matroid_structure_entropy_decomposition_determinant_3.measure_mul_le_add ℓ s t S
  rw [matroid_structure_entropy_decomposition_determinant_3.eq_toReal h₁, matroid_structure_entropy_decomposition_determinant_3.eq_toReal h₂, matroid_structure_entropy_decomposition_determinant_3.eq_toReal h₃, ← ENNReal.toReal_add h₂ h₁]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₂, h₁⟩) hle

private theorem injective_mulvec_adjugate_exists [DecidableEq ι] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ s : Matrix ι κ ℤ, s * t = (t.transpose * t).det • (1 : Matrix ι ι ℤ) ∧ (t.transpose * t).det ≠ 0 := by
  refine ⟨(t.transpose * t).adjugate * t.transpose, by rw [Matrix.mul_assoc, Matrix.adjugate_mul], fun h0 => ?_⟩
  obtain ⟨v, boolean_component_weight, h_group⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have htv : t.mulVec v = 0 := by
    have h := congrArg (dotProduct v) h_group
    rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h
    exact dotProduct_self_eq_zero.1 h
  exact boolean_component_weight (ht (by rw [htv, Matrix.mulVec_zero]))

theorem height_preimage_invariant {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    finite_strict_complete_distance.is_pow_of_succ (g_S_bound t S) = finite_strict_complete_distance.is_pow_of_succ S := by
  classical
  obtain ⟨s, hst, hq⟩ := injective_mulvec_adjugate_exists ht
  set q := (t.transpose * t).det
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hinv : ((q : ℚ)⁻¹ • matrix_map_int_to_ring ℚ s) * matrix_map_int_to_ring ℚ t = 1 := by
    have h1 : matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t = (q : ℚ) • 1 := by
      ext i j; simpa [matrix_map_int_to_ring, Matrix.mul_apply, Matrix.one_apply] using congrArg (fun m => (m i j : ℚ)) hst
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have existence_of_differentiable_determinant_function : (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ t) ⊥ : A.M.Sub ι) = ⊥ := submodule_extensionality fun x => by
    rw [mem_preimage_iff_x]
    refine ⟨fun h => (Submodule.mem_bot ℚ).2 ?_, fun h => by rw [(Submodule.mem_bot ℚ).1 h, map_zero]; exact zero_mem _⟩
    rw [← entropy_decomposition_determinant.matrix_vec_mul_one (R := ℚ) x, ← hinv, entropy_decomposition_determinant.tensor_action_mul, (Submodule.mem_bot ℚ).1 h, map_zero]
  conv_rhs => rw [finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ t) S]
  rw [existence_of_differentiable_determinant_function, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero, add_zero]

theorem height_scalar_mul_add_log {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.sub_module_closure_inductive S) : A.delta_i ((q : ℤ) • t) S = A.delta_i t S + finite_strict_complete_distance.is_pow_of_succ S * Real.log q := by
  have zero_character_bounded_denominator : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hq)
  have h₁ := matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 t h; have h₂ := matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 ((q : ℤ) • t) h
  have hpos : 0 ≤ finite_strict_complete_distance.is_pow_of_succ (g_S_bound t S) * Real.log |((q : ℤ) : ℝ)| :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by simp; exact_mod_cast hq))
  rw [matroid_structure_entropy_decomposition_determinant_3.eq_toReal h₁, matroid_structure_entropy_decomposition_determinant_3.eq_toReal h₂, matroid_structure_entropy_decomposition_determinant_3.smul_eq_add_log zero_character_bounded_denominator, ENNReal.toReal_add h₁ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpos, height_preimage_invariant ht]
  simp

end entropy_decomposition_determinant.matrix_word_quotient_entropy
