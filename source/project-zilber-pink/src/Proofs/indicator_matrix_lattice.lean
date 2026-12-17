module

public import Proofs.submodule_lattice_operations

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

open Classical in
def indicator_matrix_entropy_decomposition_determinant_3 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun k i => if i = f k then 1 else 0
theorem indicator_matrix_map_ring_hom {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (indicator_matrix_entropy_decomposition_determinant_3 R f).map φ = indicator_matrix_entropy_decomposition_determinant_3 S f := diagonal_matrix_map φ f
theorem indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3 {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι)
    (t : Matrix ι μ R) :
    indicator_matrix_entropy_decomposition_determinant_3 R f * t = t.submatrix f id := by
  classical
  ext k m
  simp [indicator_matrix_entropy_decomposition_determinant_3, Matrix.mul_apply]
theorem indicator_matrix_left_inverse {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {f : κ → ι}
    (hf : Function.Injective f) : indicator_matrix_entropy_decomposition_determinant_3 R f * (indicator_matrix_entropy_decomposition_determinant_3 R f).transpose = 1 := by
  ext k k'
  simp [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3, indicator_matrix_entropy_decomposition_determinant_3, Matrix.one_apply, hf.eq_iff]
theorem sum_indicator_transpose_mul_eq_one (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J]
    [DecidableEq (ι × J)] :
    ∑ j : J, (indicator_matrix_entropy_decomposition_determinant_3 R fun i : ι => (i, j)).transpose * indicator_matrix_entropy_decomposition_determinant_3 R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, indicator_matrix_entropy_decomposition_determinant_3, Matrix.one_apply, ite_and]
theorem sum_singleton_indicator_eq_one (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (indicator_matrix_entropy_decomposition_determinant_3 R fun _ : Unit => j).transpose * indicator_matrix_entropy_decomposition_determinant_3 R (fun _ : Unit => j) = 1 := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, indicator_matrix_entropy_decomposition_determinant_3, Matrix.one_apply]

section group_action_on_matroid
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem indicator_matrix_mulVec (f : κ → ι) (x : ι → W) : multiplicative_action_instance W (indicator_matrix_entropy_decomposition_determinant_3 R f) x = fun k => x (f k) :=
  reindex_map_apply_eq_comp f x
end group_action_on_matroid

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem submodule_inf_mem_iff_submodule_lattice_operations_4 {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.inf_empty]; exact iff_of_true (mem_top_submodule_lattice_operations_2 _) (by simp)
  | cons a s ha ih => rw [Finset.inf_cons, submodule_inf_membership, ih]; simp

theorem submodule_preimage_map_le (t : Matrix κ ι R) (B : M.Sub κ) : (B.preimage_2 t).map t ≤ B :=
  (map_comap_galois_connection t).l_u_le B
theorem submodule_le_preimage_map (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).preimage_2 t :=
  (map_comap_galois_connection t).le_u_l A
theorem sub_map_inf_le (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (sub_map_mono t inf_le_left) (sub_map_mono t inf_le_right)
theorem map_smul_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rw [sub_le_iff_mem]; rintro _ ⟨x, hx, rfl⟩
  exact mem_map_iff_exists.2 ⟨c • x, A.1.smul_mem c hx, by rw [matrix_vec_mul_smul, map_smul]⟩
theorem submodule_bot_preimage_eq_bot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    preimage_2 t (⊥ : M.Sub κ) = ⊥ := by
  refine le_antisymm (sub_le_iff_mem.2 fun x hx => ?_) bot_le
  rw [mem_preimage_iff_x, mem_bot_iff_x] at hx
  rw [mem_bot_iff_x, ← gl_rep_one (R := R) (W := M.W) x, ← h, action_composition_group_action_height_bounds_2, hx, map_zero]
theorem submodule_top_map_eq_top [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ := by
  refine le_antisymm le_top (sub_le_iff_mem.2 fun y _ => ?_)
  exact mem_map_iff_exists.2 ⟨multiplicative_action_instance M.W s y, mem_top_submodule_lattice_operations_2 _, by rw [witt_matrix_action_mul, h, gl_rep_one]⟩
theorem sub_map_complement_decomposition [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = preimage_2 (1 - t * s) ⊥ ⊓ A.preimage_2 s := by
  apply sub_ext_submodule_lattice_operations; intro y
  rw [submodule_inf_membership, mem_preimage_iff_x, mem_preimage_iff_x, mem_bot_iff_x, mem_map_iff_exists, matrix_vec_mul_sub, gl_rep_one, action_composition_group_action_height_bounds_2, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : multiplicative_action_instance M.W s (multiplicative_action_instance M.W t x) = x := by rw [witt_matrix_action_mul, h, gl_rep_one]
    exact ⟨by rw [e], by rw [e]; exact hx⟩
  · rintro ⟨e, hs⟩
    exact ⟨_, hs, e.symm⟩

theorem sub_map_pi_iff {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 :=
  sub_comap_of_linearMap_mem

theorem pow_map_le_pow_interval_module_maps (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rw [sub_le_iff_mem]; intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map_iff_exists.1 hy
  rw [mem_sub_pow] at hx ⊢; intro k
  have e : (fun _ : Unit => multiplicative_action_instance M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext u; simp [mulVec_apply_x, Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
theorem pow_map_eq_pow_of_right_inverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  refine le_antisymm (pow_map_le_pow_interval_module_maps t U) ?_
  calc pow κ U = ((pow κ U).map s).map t := by rw [sub_map_map_comp, h, map_one_eq_self]
    _ ≤ (pow ι U).map t := sub_map_mono t (pow_map_le_pow_interval_module_maps   s U)
theorem sub_pow_unit_eq_id (U : M.Sub Unit) : pow Unit U = U :=
  sub_ext_submodule_lattice_operations fun x => by rw [mem_sub_pow]; exact ⟨fun h => h (), fun h _ => h⟩
theorem sub_map_fromBlocks_eq_prod {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.sum_submodule A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).sum_submodule (A'.map t') := by
  apply sub_ext_submodule_lattice_operations; intro y
  simp only [mem_map_iff_exists, mem_sub_sup, block_diag_matrix_vec, graded_map_preserves_zero, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩⟩
  · rintro ⟨⟨a, ha, idempotent_commutes_with_a⟩, ⟨b, hb, prime_bound⟩⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, by ext (i | i); exacts [congrFun idempotent_commutes_with_a i, congrFun prime_bound i]⟩
theorem sub_map_fromCols_eq_sup {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.sum_submodule A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  apply sub_ext_submodule_lattice_operations; intro w
  simp only [mem_map_iff_exists, mem_sub_sup, sub_sup_mem_iff, matrix_vec_mul_fromCols]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
theorem eq_inf_preimage {J : Type} [Fintype J] (A : J → M.Sub ι) :
    iInf_mem_x A = Finset.univ.inf fun j => (A j).preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 R fun i => (i, j)) :=
  of_special_T A
theorem inf_preimage_le_of_partition [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).preimage_2 (P j)) ≤ B := by
  rw [sub_le_iff_mem]; intro x hx
  rw [submodule_inf_mem_iff_submodule_lattice_operations_4] at hx
  have key : multiplicative_action_instance M.W (∑ j, I j * P j) x = ∑ j, multiplicative_action_instance M.W (I j * P j) x :=
    map_sum (AddMonoidHom.mk' (fun t : Matrix κ κ R => multiplicative_action_instance M.W t x) (matrix_vec_mul_add · · x)) _ _
  rw [← gl_rep_one (R := R) (W := M.W) x, ← h, key]
  exact B.1.sum_mem fun j _ => sub_le_iff_mem.1 (hA j) _
    (mem_map_iff_exists.2 ⟨_, mem_preimage_iff_x.1 (hx j (Finset.mem_univ j)), (action_composition_group_action_height_bounds_2 _ _ _).symm⟩)
theorem map_pairing_le {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (indicator_matrix_entropy_decomposition_determinant_3 R fun i => (i, j)).transpose ≤ iInf_mem_x A := by
  rw [sub_le_iff_mem]; intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map_iff_exists.1 hy
  rw [mem_sub_iSup]; intro j'
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext i; classical simp [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_3]
  · convert (A j').1.zero_mem using 1; funext i; simp [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_3, hj]
theorem map_const_le_inf_preimage (U : ι → M.Sub Unit) (j : ι) : (U j).map (indicator_matrix_entropy_decomposition_determinant_3 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 R fun _ => j') := by
  rw [sub_le_iff_mem]; intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map_iff_exists.1 hy
  rw [submodule_inf_mem_iff_submodule_lattice_operations_4]; intro j' _
  rw [sub_map_pi_iff]
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext u; simp [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_3]
  · convert (U j').1.zero_mem using 1; funext u; simp [mulVec_apply_x, indicator_matrix_entropy_decomposition_determinant_3, hj]
end matroid_structure_entropy_decomposition_determinant_4.Sub

end entropy_decomposition_determinant
