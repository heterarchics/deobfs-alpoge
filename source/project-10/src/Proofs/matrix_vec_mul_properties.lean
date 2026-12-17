module

public import Proofs.matrix_map_lattice_preservation
public import Proofs.bounded_extension_property

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open adelic_structure

variable {A : adelic_structure} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

section group_action_on_matroid
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]

omit [Fintype κ] in
theorem mulVec_apply_x (t : Matrix κ ι R) (x : ι → W) (k : κ) : base_tag_true W t x k = ∑ i, t k i • x i := rfl

omit [Fintype μ] in
theorem mulVec_mul_assoc (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) : base_tag_true W (s * t) x = base_tag_true W s (base_tag_true W t x) := by
  ext m
  simp only [mulVec_apply_x, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [Fintype κ] in
theorem equiv_matrix_vec_mul (e : ι ≃ κ) (x : ι → W) : base_tag_true W (equivalence_permutation_matrix R e) x = x ∘ e.symm := by
  ext k
  rw [mulVec_apply_x, Finset.sum_eq_single (e.symm k)]
  · simp [equivalence_permutation_matrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [equivalence_permutation_matrix, this]
  · simp

omit [Fintype κ] [Fintype κ'] in
theorem matrix_toLin_fromBlocks (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (x : ι ⊕ ι' → W) :
    base_tag_true W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (base_tag_true W t (x ∘ .inl)) (base_tag_true W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [mulVec_apply_x]

theorem sum_inl_reindex (x : ι ⊕ κ → W) : base_tag_true W (matrix_map_int_to_ring R (left_inclusion_matrix ι κ)) x = x ∘ .inl := by
  ext i
  rw [mulVec_apply_x, Finset.sum_eq_single (.inl i)]
  · simp [left_inclusion_matrix]
  · intro j _ hj
    simp [left_inclusion_matrix, hj]
  · simp

omit [Fintype ι] in
theorem sum_inr_reindex (x : κ → W) : base_tag_true W (matrix_map_int_to_ring R (right_inclusion_matrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [mulVec_apply_x, right_inclusion_matrix]
  · rw [mulVec_apply_x, Finset.sum_eq_single k]
    · simp [right_inclusion_matrix]
    · intro j _ hj
      simp [right_inclusion_matrix, hj.symm]
    · simp
end group_action_on_matroid

omit [Fintype ι] in
theorem sub_ext_of_mem_iff {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem mem_sub_map {t : Matrix κ ι ℚ} {S : A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, base_tag_true A.M.W t x = y := Submodule.mem_map

theorem mem_equiv_iff {e : ι ≃ κ} {S : A.M.Sub ι} {y} : y ∈ (bounded_equiv e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [mem_sub_map]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [equiv_matrix_vec_mul]
    convert hx using 1
    ext i; simp
  · rw [equiv_matrix_vec_mul]
    ext k; simp

theorem mem_sup_sum_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {y} :
    y ∈ (sub_equiv_congr S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl

theorem sub_mem_sum_inr {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← sum_inr_reindex (R := ℚ)]; rfl

theorem mem_of_sum_iff {S : A.M.Sub (ι ⊕ κ)} {y} : y ∈ (invariant_x S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [mem_sub_map]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [sum_inl_reindex, Sum.elim_comp_inl_inr]
  · rw [sum_inl_reindex]; rfl

omit [Fintype κ] in
theorem mem_iInf_iff_forall_mem [Finite κ] {S : κ → A.M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem pi_sub_mem_iff {U : ι → A.M.Sub Unit} {y} : y ∈ (matrix_step_filtration_foundations.singletons_iInf U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [matrix_step_filtration_foundations.singletons_iInf, mem_iInf_iff_forall_mem]
  refine forall_congr' fun j => ?_
  have : base_tag_true A.M.W (fun (_ : Unit) i => open Classical in if i = j then (1 : ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (mulVec_apply_x _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl

theorem equiv_refl_map (S : A.M.Sub ι) : bounded_equiv (.refl ι) S = S := sub_ext_of_mem_iff fun _ => mem_equiv_iff

theorem equiv_trans_map (e : ι ≃ κ) (f : κ ≃ μ) (S : A.M.Sub ι) : bounded_equiv f (bounded_equiv e S) = bounded_equiv (e.trans f) S :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff]; rfl

theorem sum_congr_map (e : ι ≃ ι') (f : κ ≃ κ') (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    bounded_equiv (e.sumCongr f) (sub_equiv_congr S S') = sub_equiv_congr (bounded_equiv e S) (bounded_equiv f S') :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff, mem_sup_sum_iff]; rfl

theorem sum_comm_map (S : A.M.Sub ι) (S' : A.M.Sub κ) : bounded_equiv (.sumComm ι κ) (sub_equiv_congr S S') = sub_equiv_congr S' S :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff, mem_sup_sum_iff]; exact and_comm

theorem sum_assoc_map (S : A.M.Sub ι) (S' : A.M.Sub κ) (S'' : A.M.Sub μ) :
    bounded_equiv (.sumAssoc ι κ μ) (sub_equiv_congr (sub_equiv_congr S S') S'') = sub_equiv_congr S (sub_equiv_congr S' S'') :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff, mem_sup_sum_iff]; exact and_assoc

theorem empty_sum_map [IsEmpty ι] (S : A.M.Sub ι) (S' : A.M.Sub κ) : bounded_equiv (.emptySum ι κ) (sub_equiv_congr S S') = S' :=
  sub_ext_of_mem_iff fun y => by
    simp only [mem_equiv_iff, mem_sup_sum_iff]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1

theorem pi_unit_const (U : A.M.Sub Unit) : matrix_step_filtration_foundations.singletons_iInf (fun _ : Unit => U) = U :=
  sub_ext_of_mem_iff fun y => by rw [pi_sub_mem_iff]; exact ⟨fun h => h (), fun h _ => h⟩

theorem map_sum_elim_distributes (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    matrix_step_filtration_foundations.singletons_iInf (Sum.elim U U') = sub_equiv_congr (matrix_step_filtration_foundations.singletons_iInf U) (matrix_step_filtration_foundations.singletons_iInf U') :=
  sub_ext_of_mem_iff fun y => by simp only [pi_sub_mem_iff, mem_sup_sum_iff, Sum.forall]; rfl

theorem minor_of_product (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapped_sub (s * t) S = mapped_sub s (mapped_sub t S) := by
  have h : matrix_map_int_to_ring ℚ (s * t) = matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine sub_ext_of_mem_iff fun y => ?_
  simp only [mem_sub_map, h, mulVec_mul_assoc]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩

theorem matrix_action_one [DecidableEq ι] (S : A.M.Sub ι) : mapped_sub (1 : Matrix ι ι ℤ) S = S := by
  have h (x : ι → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (1 : Matrix ι ι ℤ)) x = x := by
    ext i; simp [mulVec_apply_x, Matrix.one_apply]
  exact sub_ext_of_mem_iff fun y => by simp only [mem_sub_map, h, exists_eq_right]

theorem matrix_action_scalar_invariant {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapped_sub (q • t) S = mapped_sub t S := by
  have h (x : ι → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (q • t)) x = base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) ((q : ℚ) • x) := by
    ext k; simp [mulVec_apply_x, smul_smul, mul_comm]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine sub_ext_of_mem_iff fun y => ?_
  simp only [mem_sub_map, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q : ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']

theorem matrix_action_submatrix_equiv (t : Matrix κ ι ℤ) (f : κ ≃ κ') (S : A.M.Sub ι) :
    mapped_sub (t.submatrix f.symm id) S = bounded_equiv f (mapped_sub t S) := by
  refine sub_ext_of_mem_iff fun y => ?_
  rw [mem_equiv_iff, mem_sub_map, mem_sub_map]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]

theorem matrix_action_from_blocks (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    mapped_sub (Matrix.fromBlocks t 0 0 t') (sub_equiv_congr S S') = sub_equiv_congr (mapped_sub t S) (mapped_sub t' S') := by
  have h : matrix_map_int_to_ring ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (matrix_map_int_to_ring ℚ t) 0 0 (matrix_map_int_to_ring ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine sub_ext_of_mem_iff fun y => ?_
  simp only [mem_sub_map, mem_sup_sum_iff, h, matrix_toLin_fromBlocks]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]

theorem sum_sum_comm_swap_flat (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    invariant_x (bounded_equiv (.sumSumSumComm ι κ ι' κ') (sub_equiv_congr X Y)) = sub_equiv_congr (invariant_x X) (invariant_x Y) := by
  refine sub_ext_of_mem_iff fun y => ?_
  simp only [mem_of_sum_iff, mem_equiv_iff, mem_sup_sum_iff]
  have e₁ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z : κ ⊕ κ' → A.M.W) : (Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩

theorem flat_commutes_with_sum_comm (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub (ι' ⊕ κ')) :
    flat (bounded_equiv (.sumSumSumComm ι κ ι' κ') (sub_equiv_congr X Y)) = sub_equiv_congr (flat X) (flat Y) := by
  refine sub_ext_of_mem_iff fun y => ?_
  simp only [sub_mem_sum_inr, mem_equiv_iff, mem_sup_sum_iff]
  have e₁ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ : (Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]

theorem direct_sum_decomposition_formula (S : A.M.Sub ι) (S' : A.M.Sub κ) : sub_equiv_congr S S' =
    S.reindex_T (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) ⊓ S'.reindex_T (matrix_map_int_to_ring ℚ (left_inclusion_matrix κ ι) * equivalence_permutation_matrix ℚ (.sumComm ι κ)) := by
  refine sub_ext_of_mem_iff fun y => ?_
  change _ ↔ base_tag_true A.M.W _ y ∈ S.1 ∧ base_tag_true A.M.W _ y ∈ S'.1
  rw [mulVec_mul_assoc, equiv_matrix_vec_mul, sum_inl_reindex, sum_inl_reindex]
  rfl

theorem lattice_hom_preserves_direct_sum (φ : A.M.tomatroid_structure_entropy_decomposition_determinant_2.Hom A.M.tomatroid_structure_entropy_decomposition_determinant_2) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    φ.app (ι ⊕ κ) (sub_equiv_congr S S') = sub_equiv_congr (φ.app ι S) (φ.app κ S') := by
  rw [direct_sum_decomposition_formula, direct_sum_decomposition_formula, map_inf, φ.reindex_t_app, φ.reindex_t_app]

theorem matrix_index_nonneg (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : 0 ≤ A.galois_action_hom t S := by
  rw [volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 t h)]; exact ENNReal.toReal_nonneg

theorem matrix_index_group_action_invariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.galois_action_hom t ((A.act.hom g).app ι S) = A.galois_action_hom t S := by
  simp only [galois_action_hom, smith_invariant_to_real, smith_normal_form_group_action_invariant]

theorem matrix_index_submatrix_equiv_invariant (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.galois_action_hom (t.submatrix f.symm e.symm) (bounded_equiv e S) = A.galois_action_hom t S := by
  simp only [galois_action_hom, smith_invariant_to_real, smith_normal_form_submatrix_equiv]

theorem matrix_index_from_blocks_additive (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) {S : A.M.Sub ι} {S' : A.M.Sub ι'} (h : A.sub_module_closure_inductive S)
    (h' : A.sub_module_closure_inductive S') : A.galois_action_hom (Matrix.fromBlocks t 0 0 t') (sub_equiv_congr S S') = A.galois_action_hom t S + A.galois_action_hom t' S' := by
  rw [volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ (vanishing_product h h')), volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h), volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h'),
    ← ENNReal.toReal_add (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h) (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h')]
  simp only [total_log_prime_weighted_measure, smith_normal_form_block_diagonal, mul_add, ENNReal.tsum_add]

theorem matrix_index_mul_bound (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    A.galois_action_hom (s * t) S ≤ A.galois_action_hom s (mapped_sub t S) + A.galois_action_hom t S := by
  have h' : A.sub_module_closure_inductive (mapped_sub t S) := vanishing_map_forward _ h
  rw [volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h), volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h), volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h'),
    ← ENNReal.toReal_add (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h') (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨matrix_weight_finite_submodule_elimination_and_entropy_2 _ h', matrix_weight_finite_submodule_elimination_and_entropy_2 _ h⟩) ?_
  simp only [total_log_prime_weighted_measure, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact smith_normal_form_subadditive_mul ℓ s t S

theorem matrix_action_preserves_rank {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) (S : A.M.Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (mapped_sub t S) = finite_strict_complete_distance.log_cubed_bound S := by
  classical
  have le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
      finite_strict_complete_distance.log_cubed_bound (mapped_sub t S) ≤ finite_strict_complete_distance.log_cubed_bound S := by
    rw [finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have det_bound_divisibility : (t.conjTranspose * t).det ≠ 0 := fun h => by
    obtain ⟨v, boolean_component_weight, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact boolean_component_weight (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS : mapped_sub ((t.conjTranspose * t).adjugate * t.conjTranspose) (mapped_sub t S) = S := by
    rw [← minor_of_product, Matrix.mul_assoc, Matrix.adjugate_mul, matrix_action_scalar_invariant det_bound_divisibility, matrix_action_one]
  have h := le ((t.conjTranspose * t).adjugate * t.conjTranspose) (mapped_sub t S)
  rw [hS] at h
  exact (le t S).antisymm h

theorem matrix_index_scalar_scaling_formula {q : ℕ} (hq : 1 ≤ q) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {S : A.M.Sub ι}
    (h : A.sub_module_closure_inductive S) : A.galois_action_hom ((q : ℤ) • t) S = A.galois_action_hom t S + finite_strict_complete_distance.log_cubed_bound S * Real.log q := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have h0 : 0 ≤ finite_strict_complete_distance.log_cubed_bound S * Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h), volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h), valuation_scalar_mul_submodule_elimination_and_entropy hq', matrix_action_preserves_rank ht,
    ENNReal.toReal_add (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]

end entropy_decomposition_determinant.matrix_word_quotient_entropy
