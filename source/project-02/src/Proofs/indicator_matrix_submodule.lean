module

public import Proofs.submodule_lattice_basic

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

open Classical in
def indicator_matrix_entropy_decomposition_determinant_2 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem indicator_matrix_map {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (indicator_matrix_entropy_decomposition_determinant_2 R f).map φ = indicator_matrix_entropy_decomposition_determinant_2 S f := by
  ext k i; simp only [indicator_matrix_entropy_decomposition_determinant_2, Matrix.map_apply]; split_ifs <;> simp
theorem indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2 {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    indicator_matrix_entropy_decomposition_determinant_2 R f * t = t.submatrix f id := by
  classical
  ext k m; simp [indicator_matrix_entropy_decomposition_determinant_2, Matrix.mul_apply]
theorem indicator_matrix_injective_left_inverse {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : indicator_matrix_entropy_decomposition_determinant_2 R f * (indicator_matrix_entropy_decomposition_determinant_2 R f).transpose = 1 := by
  ext k m; simp [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2, indicator_matrix_entropy_decomposition_determinant_2, Matrix.one_apply, hf.eq_iff]
theorem indicator_matrix_partition_of_identity (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (indicator_matrix_entropy_decomposition_determinant_2 R fun i : ι => (i, j)).transpose * indicator_matrix_entropy_decomposition_determinant_2 R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, indicator_matrix_entropy_decomposition_determinant_2, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem indicator_matrix_singleton_partition (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (indicator_matrix_entropy_decomposition_determinant_2 R fun _ : Unit => j).transpose * indicator_matrix_entropy_decomposition_determinant_2 R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, indicator_matrix_entropy_decomposition_determinant_2, Matrix.one_apply, @eq_comm _ i']

section group_action_on_matroid
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem indicator_matrix_vec_mul (f : κ → ι) (x : ι → W) : base_tag_true W (indicator_matrix_entropy_decomposition_determinant_2 R f) x = fun k => x (f k) := by
  classical
  funext k; simp [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_2]
end group_action_on_matroid

namespace matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem submodule_inf_mem_iff_submodule_lattice_operations_3 {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_top x
  | insert j s hj ih => simp [Finset.inf_insert, mem_submodule_inf_iff, ih]

theorem sub_comap_map_le_submodule_lattice_operations (t : Matrix κ ι R) (B : M.Sub κ) : (B.reindex_T t).map t ≤ B := submodule_map_le_comap_iff.2 le_rfl
theorem sub_le_comap_map (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).reindex_T t := submodule_map_le_comap_iff.1 le_rfl
theorem sub_map_inf_le (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (sub_map_mono t inf_le_left) (sub_map_mono t inf_le_right)
theorem submodule_map_smul_monotone (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [matrix_toLin_smul_apply, map_smul]⟩
theorem sub_comap_bot_eq_bot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    reindex_T t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_submodule_bot_iff.2 <| by
    rw [← mulVec_one_x (R := R) x, ← h, mulVec_mul_assoc, mem_submodule_bot_iff.1 (mem_sub_comap.1 hx), LinearMap.map_zero]
theorem sub_map_top_eq_top [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨base_tag_true M.W s y, top_sub_contains_all _, by rw [← mulVec_mul_assoc, h, mulVec_one_x]⟩
theorem sub_map_decomposition [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = reindex_T (1 - t * s) ⊥ ⊓ A.reindex_T s := by
  refine ext_of_mem fun y => ?_
  simp only [mem_sub_map, mem_submodule_inf_iff, mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_sub_apply, mulVec_one_x, mulVec_mul_assoc, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← mulVec_mul_assoc s, h, mulVec_one_x]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem sub_comap_pi_mem_iff {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.reindex_T (indicator_matrix_entropy_decomposition_determinant_2 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [mem_sub_comap, indicator_matrix_vec_mul]

theorem sub_pow_map_le (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_sub_pow.2 fun k => ?_
  have : (fun _ : Unit => base_tag_true M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [mulVec_apply_x]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_sub_pow.1 hx i)
theorem sub_pow_map_eq [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (sub_pow_map_le t U) <| by
    rw [← sub_map_one (pow κ U), ← h, ← map_map_composition_hahn_series_coefficients_and_embeddings]
    exact sub_map_mono t (sub_pow_map_le s U)
theorem sub_pow_unit_eq_id (U : M.Sub Unit) : pow Unit U = U :=
  ext_of_mem fun x => by rw [mem_sub_pow]; exact ⟨fun h => h (), fun h _ => h⟩
theorem sub_map_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.Sub_sum A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).Sub_sum (A'.map t') := by
  refine ext_of_mem fun y => ?_
  simp only [mem_sub_map, mem_sub_sup, matrix_toLin_fromBlocks, mulVec_zero_2, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem sub_map_fromCols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.Sub_sum A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine ext_of_mem fun y => ?_
  simp only [mem_sub_map, mem_sub_sup, submodule_sup_mem_iff, matrix_toLin_fromCols]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem sub_iInf_comap_pi {J : Type} [Fintype J] (A : J → M.Sub ι) :
    Sub_prod A = Finset.univ.inf fun j => (A j).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 R fun i => (i, j)) :=
  ext_of_mem fun x => by simp only [mem_sub_iSup, submodule_inf_mem_iff_submodule_lattice_operations_3, mem_sub_comap, Finset.mem_univ, forall_true_left, indicator_matrix_vec_mul]
theorem sub_iInf_le_of_partition [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).reindex_T (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, base_tag_true M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, base_tag_true M.W (I j) (base_tag_true M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mulVec_zero_2]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, mulVec_add_2, mulVec_mul_assoc, ih]
  rw [← mulVec_one_x (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, submodule_inf_mem_iff_submodule_lattice_operations_3.1 hx j hj, rfl⟩
theorem sub_map_pi_le_iInf {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (indicator_matrix_entropy_decomposition_determinant_2 R fun i => (i, j)).transpose ≤ Sub_prod A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_sub_iSup.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_2, h] using hx
  · simp only [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_2, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem submodule_map_le_inf_valuation (U : ι → M.Sub Unit) (j : ι) : (U j).map (indicator_matrix_entropy_decomposition_determinant_2 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').reindex_T (indicator_matrix_entropy_decomposition_determinant_2 R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine submodule_inf_mem_iff_submodule_lattice_operations_3.2 fun j' _ => sub_comap_pi_mem_iff.2 ?_
  by_cases h : j' = j
  · simpa [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_2, h] using hx
  · simp only [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_2, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end matroid_structure_entropy_decomposition_determinant_2.Sub

end entropy_decomposition_determinant
