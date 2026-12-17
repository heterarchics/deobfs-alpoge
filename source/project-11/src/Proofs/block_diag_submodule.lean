module

public import Proofs.mass_distribution_step_fn
public import Proofs.submodule_rank_invariance

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.block_diag_submodule_rank
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R}

theorem tensor_submodule_membership {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rel_prod_x T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_sub_iSup (mem_sub_comap.trans ?_)
  rw [matrix_vecMul_of_selection_matrix Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_sub_iSup

theorem swap_comap (S : M.Sub ι) (T : M.Sub κ) : T.rel_prod_x S = (S.rel_prod_x T).reindex_T (if_then_pick R (Equiv.prodComm ι κ)) :=
  sub_ext_iff_mem fun _ => tensor_submodule_membership.trans <| and_comm.trans <| Iff.symm <| sub_comap_of_linearMap_mem.trans tensor_submodule_membership

theorem tensorProd_bot_left (T : M.Sub κ) : (⊥ : M.Sub ι).rel_prod_x T = ⊥ :=
  bot_unique fun _ hx => mem_submodule_bot_iff.2 <| funext fun p => congrFun (mem_submodule_bot_iff.1 ((tensor_submodule_membership.1 hx).1 p.2)) p.1

open Classical in
def block_diag_matrix_block_diag_submodule_rank (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem block_diag_mul_apply (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    base_tag_true M.W (block_diag_matrix_block_diag_submodule_rank κ t) x p = base_tag_true M.W t (fun i => x (i, p.2)) p.1 := by
  rw [mulVec_apply_x, mulVec_apply_x, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [block_diag_matrix_block_diag_submodule_rank, hk.symm]) (by simp)]
  simp [block_diag_matrix_block_diag_submodule_rank]

theorem block_diag_map_compose (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (block_diag_matrix_block_diag_submodule_rank κ t)).map (block_diag_matrix_block_diag_submodule_rank κ s) = X.map (block_diag_matrix_block_diag_submodule_rank κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      base_tag_true M.W (block_diag_matrix_block_diag_submodule_rank κ s) (base_tag_true M.W (block_diag_matrix_block_diag_submodule_rank κ t) x) = base_tag_true M.W (block_diag_matrix_block_diag_submodule_rank κ (s * t)) x := fun x => by
    funext p
    simp only [block_diag_mul_apply, mulVec_mul_assoc]
  refine sub_ext_iff_mem fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem tensorProd_map_le (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.rel_prod_x T).map (block_diag_matrix_block_diag_submodule_rank κ t) ≤ (S.map t).rel_prod_x T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := tensor_submodule_membership.1 hx
  simp only [tensor_submodule_membership, block_diag_mul_apply]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => base_tag_true M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [mulVec_apply_x]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem block_diag_inf_prod_sub (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.rel_prod_x T ⊓ reindex_T (block_diag_matrix_block_diag_submodule_rank κ t) ⊥ = (S ⊓ reindex_T t ⊥).rel_prod_x T :=
  sub_ext_iff_mem fun x => by
    simp only [mem_submodule_inf_iff, tensor_submodule_membership, mem_sub_comap, mem_submodule_bot_iff, funext_iff, block_diag_mul_apply, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem from_rows_kernel_decomp [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ reindex_T (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ reindex_T k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← sub_map_inf_comap, sub_comap_comap, sub_map_map]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have T_r_determine_point : ∀ x ∈ (n ⊓ reindex_T k ⊥).1,
      base_tag_true M.W (Matrix.fromRows k p) x = base_tag_true M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [matrix_toLin_fromRows, matrix_toLin_fromRows, mulVec_zero_2, mem_submodule_bot_iff.1 (mem_sub_comap.1 hx.2)]
  exact sub_ext_iff_mem fun y => exists_congr fun x => and_congr_right fun hx => by rw [T_r_determine_point x hx]

theorem inf_kernels_eq_from_rows_kernel (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ reindex_T k ⊥ ⊓ reindex_T p ⊥ = n ⊓ reindex_T (Matrix.fromRows k p) ⊥ :=
  sub_ext_iff_mem fun x => by
    simp only [mem_submodule_inf_iff, mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_fromRows, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem from_rows_zero_one_kernel_bot [DecidableEq ι'] :
    reindex_T (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => mem_submodule_bot_iff.2 <| funext fun i => by
    simpa [matrix_toLin_fromRows] using congrFun (mem_submodule_bot_iff.1 (mem_sub_comap.1 hx)) (.inr i)

end Elements

section section_name_23
variable {M : finite_strict_complete_distance.{u} R}

theorem rank_prod_sub_symm (S : M.Sub ι) (T : M.Sub κ) : log_cubed_bound (M := M) (T.rel_prod_x S) = log_cubed_bound (M := M) (S.rel_prod_x T) := by
  rw [swap_comap, rank_invariant_under_permutation_matrix]

def prod_sub_rank_multiplicative (T : M.Sub κ) (S : M.Sub ι) : Prop := log_cubed_bound (M := M) (S.rel_prod_x T) = log_cubed_bound S * log_cubed_bound T

theorem rank_prod_sub_decomp (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    log_cubed_bound (M := M) (S.rel_prod_x T) =
      log_cubed_bound (M := M) ((S.rel_prod_x T).map (block_diag_matrix_block_diag_submodule_rank κ t)) + log_cubed_bound (M := M) ((S ⊓ reindex_T t ⊥).rel_prod_x T) := by
  rw [← block_diag_inf_prod_sub, ← entropy_map_add_comap]

theorem submodule_map_complement_bound (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    log_cubed_bound (M := M) (S.rel_prod_x T) ≤ log_cubed_bound (M := M) ((S.map t).rel_prod_x T) + log_cubed_bound (M := M) ((S ⊓ reindex_T t ⊥).rel_prod_x T) := by
  rw [rank_prod_sub_decomp t]
  exact add_le_add_left (val_strictMono_x.monotone (tensorProd_map_le t S T)) _

variable {T : M.Sub κ}

theorem submodule_map_complement_multiplicative (t : Matrix ι' ι R) {S : M.Sub ι} (hS : prod_sub_rank_multiplicative T S) (hK : prod_sub_rank_multiplicative T (S ⊓ reindex_T t ⊥)) :
    log_cubed_bound (M := M) ((S.rel_prod_x T).map (block_diag_matrix_block_diag_submodule_rank κ t)) = log_cubed_bound (M := M) (S.map t) * log_cubed_bound T := by
  have e := rank_prod_sub_decomp t S T
  rw [hS, hK, entropy_map_add_comap t S] at e
  linarith

theorem submodule_map_complement_lower_bound (t : Matrix ι' ι R) {S : M.Sub ι} (hS : prod_sub_rank_multiplicative T S) (hK : prod_sub_rank_multiplicative T (S ⊓ reindex_T t ⊥)) :
    log_cubed_bound (M := M) (S.map t) * log_cubed_bound T ≤ log_cubed_bound (M := M) ((S.map t).rel_prod_x T) :=
  (submodule_map_complement_multiplicative t hS hK).ge.trans (val_strictMono_x.monotone (tensorProd_map_le t S T))

theorem composed_map_complement_bound (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : prod_sub_rank_multiplicative T n)
    (hK : prod_sub_rank_multiplicative T (n ⊓ reindex_T (π * q) ⊥)) (hq : prod_sub_rank_multiplicative T (n.map q)) :
    log_cubed_bound (M := M) ((n.map q ⊓ reindex_T π ⊥).rel_prod_x T) ≤ log_cubed_bound (M := M) (n.map q ⊓ reindex_T π ⊥) * log_cubed_bound T := by
  have image : log_cubed_bound (M := M) (n.map (π * q)) * log_cubed_bound T ≤ log_cubed_bound (M := M) (((n.map q).rel_prod_x T).map (block_diag_matrix_block_diag_submodule_rank κ π)) := by
    rw [← submodule_map_complement_multiplicative _ hn hK, ← block_diag_map_compose]
    exact val_strictMono_x.monotone (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (tensorProd_map_le q n T))
  have e := rank_prod_sub_decomp π (n.map q) T
  rw [hq, entropy_map_add_comap π (n.map q), matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map] at e
  linarith

theorem complement_map_preserves_complementarity {n : M.Sub ι}
    (rational_submodule_of_morphism : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), prod_sub_rank_multiplicative T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), prod_sub_rank_multiplicative T (n ⊓ reindex_T t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : prod_sub_rank_multiplicative T ((n ⊓ reindex_T k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (submodule_map_complement_lower_bound p (kernels k) (by rw [inf_kernels_eq_from_rows_kernel]; exact kernels _))
  have hn : prod_sub_rank_multiplicative T n := by simpa using rational_submodule_of_morphism (1 : Matrix ι ι R)
  have upper := composed_map_complement_bound (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (rational_submodule_of_morphism _)
  rw [from_rows_kernel_decomp, rank_map_eq_rank_of_ker_trivial from_rows_zero_one_kernel_bot] at upper
  have lower := submodule_map_complement_bound (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ reindex_T k ⊥).map p) T
  rw [from_rows_zero_one_kernel_bot, inf_bot_eq, tensorProd_bot_left, val_bot_eq_zero_matroid_filtration_valuation, add_zero] at lower
  exact lower.trans upper

end section_name_23

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.block_diag_submodule_rank
