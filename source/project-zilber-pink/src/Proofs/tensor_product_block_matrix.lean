module

public import Proofs.mass_distribution_step_fn
public import Proofs.submodule_rank_reindex

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.block_diag_submodule_rank
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R}

theorem mem_product_submodule_iff {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.pair_map_from_product T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  classical
  have h : multiplicative_action_instance M.W (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then (1 : R) else 0) x =
      fun p => x p.swap :=
    matrix_selection_composition Prod.swap _ (fun _ => by simp) (fun p q h => by
      rw [ite_eq_right_iff]; rintro rfl; simp at h) x
  exact and_congr mem_sub_iSup (mem_preimage_iff_x.trans (h ▸ mem_sub_iSup))

theorem tensor_product_swap (S : M.Sub ι) (T : M.Sub κ) :
    T.pair_map_from_product S = (S.pair_map_from_product T).preimage_2 (ite_choice R (Equiv.prodComm ι κ)) :=
  sub_ext_submodule_lattice_operations fun x => by rw [sub_comap_of_linearMap_mem, mem_product_submodule_iff, mem_product_submodule_iff]; exact and_comm

theorem bot_tensor_product_is_bot (T : M.Sub κ) : (⊥ : M.Sub ι).pair_map_from_product T = ⊥ :=
  sub_ext_submodule_lattice_operations fun x => by
    simp only [mem_product_submodule_iff, mem_bot_iff_x]
    refine ⟨fun h => funext fun p => congrFun (h.1 p.2) p.1, ?_⟩
    rintro rfl
    exact ⟨fun _ => rfl, fun _ => T.1.zero_mem⟩

open Classical in
def block_diag_matrix_block_diag_submodule_rank (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem matrix_map_commutes_block_diag_submodule_rank (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    multiplicative_action_instance M.W (block_diag_matrix_block_diag_submodule_rank κ t) x p = multiplicative_action_instance M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  rw [mulVec_apply_x, mulVec_apply_x, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [block_diag_matrix_block_diag_submodule_rank, ite_smul, zero_smul]
  exact (Finset.sum_eq_single p.2 (fun b _ hb => ite_eq_right_iff.2 fun h => (hb h.symm).elim)
    (by simp)).trans (ite_eq_left_iff.2 fun h => (h rfl).elim)

theorem map_composition_matrix_product (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (block_diag_matrix_block_diag_submodule_rank κ t)).map (block_diag_matrix_block_diag_submodule_rank κ s) = X.map (block_diag_matrix_block_diag_submodule_rank κ (s * t)) := by
  have h (y : ι × κ → M.W) :
      multiplicative_action_instance M.W (block_diag_matrix_block_diag_submodule_rank κ s * block_diag_matrix_block_diag_submodule_rank κ t) y = multiplicative_action_instance M.W (block_diag_matrix_block_diag_submodule_rank κ (s * t)) y := by
    funext p; simp only [action_composition_group_action_height_bounds_2, matrix_map_commutes_block_diag_submodule_rank]
  rw [sub_map_map_comp]
  exact sub_ext_submodule_lattice_operations fun y => by simp only [mem_map_iff_exists, h]

theorem prod_sub_map_kronecker_le (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.pair_map_from_product T).map (block_diag_matrix_block_diag_submodule_rank κ t) ≤ (S.map t).pair_map_from_product T := by
  rw [le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map_iff_exists.1 hy
  rw [mem_product_submodule_iff] at hx ⊢
  refine ⟨fun k => mem_map_iff_exists.2 ⟨_, hx.1 k, funext fun j => (matrix_map_commutes_block_diag_submodule_rank t x (j, k)).symm⟩,
    fun j => ?_⟩
  have e : (fun k => multiplicative_action_instance M.W (block_diag_matrix_block_diag_submodule_rank κ t) x (j, k)) = ∑ i, t j i • fun k => x (i, k) := by
    funext k; rw [matrix_map_commutes_block_diag_submodule_rank, mulVec_apply_x]; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx.2 i)

theorem comap_inf_kernel_eq_map_inf (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.pair_map_from_product T ⊓ preimage_2 (block_diag_matrix_block_diag_submodule_rank κ t) ⊥ = (S ⊓ preimage_2 t ⊥).pair_map_from_product T :=
  sub_ext_submodule_lattice_operations fun x => by
    have h : multiplicative_action_instance M.W (block_diag_matrix_block_diag_submodule_rank κ t) x = 0 ↔ ∀ k, multiplicative_action_instance M.W t (fun i => x (i, k)) = 0 := by
      simp only [funext_iff, Prod.forall, matrix_map_commutes_block_diag_submodule_rank, Pi.zero_apply]
      exact forall_comm
    simp only [submodule_inf_membership, mem_product_submodule_iff, mem_preimage_iff_x, mem_bot_iff_x, h, forall_and]
    tauto

theorem fromRows_kernel_comap_identity [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R)
    (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ preimage_2 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ preimage_2 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← sub_map_inf_comap_eq, sub_comap_compose, Matrix.fromCols_mul_fromRows, sub_map_map_comp, Matrix.fromRows_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, add_zero]
  refine sub_ext_submodule_lattice_operations fun y => ?_
  simp only [mem_map_iff_exists]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [matrix_toLin_fromRows, matrix_toLin_fromRows, mem_bot_iff_x.1 (mem_preimage_iff_x.1 (submodule_inf_membership.1 hx).2), graded_map_preserves_zero]

theorem inf_kernel_fromRows_decompose (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ preimage_2 k ⊥ ⊓ preimage_2 p ⊥ = n ⊓ preimage_2 (Matrix.fromRows k p) ⊥ :=
  sub_ext_submodule_lattice_operations fun x => by
    simp [matrix_toLin_fromRows, funext_iff, Sum.forall, and_assoc]

theorem kernel_fromRows_zero_id_is_bot [DecidableEq ι'] :
    preimage_2 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  sub_ext_submodule_lattice_operations fun x => by
    simp [matrix_toLin_fromRows, funext_iff, Sum.forall]

end Elements

section section_name_80
variable {M : finite_strict_complete_distance.{u} R}

theorem comap_symm_x (S : M.Sub ι) (T : M.Sub κ) :
    theta_log_map (M := M) (T.pair_map_from_product S) = theta_log_map (M := M) (S.pair_map_from_product T) := by
  rw [tensor_product_swap]; exact rank_eq_of_equiv_reindex _ _

def prod_sub_rank_multiplicative (T : M.Sub κ) (S : M.Sub ι) : Prop := theta_log_map (M := M) (S.pair_map_from_product T) = theta_log_map S * theta_log_map T

theorem comap_decomposition_block_diag_submodule_rank (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    theta_log_map (M := M) (S.pair_map_from_product T) =
      theta_log_map (M := M) ((S.pair_map_from_product T).map (block_diag_matrix_block_diag_submodule_rank κ t)) + theta_log_map (M := M) ((S ⊓ preimage_2 t ⊥).pair_map_from_product T) := by
  rw [← comap_inf_kernel_eq_map_inf]; exact rank_map_decomposition _ _

variable {T : M.Sub κ}

theorem map_mul_comap (t : Matrix ι' ι R) {S : M.Sub ι} (hS : prod_sub_rank_multiplicative T S)
    (hK : prod_sub_rank_multiplicative T (S ⊓ preimage_2 t ⊥)) :
    theta_log_map (M := M) ((S.pair_map_from_product T).map (block_diag_matrix_block_diag_submodule_rank κ t)) = theta_log_map (M := M) (S.map t) * theta_log_map T := by
  have h := congrArg (· * theta_log_map T) (rank_map_decomposition (M := M) t S)
  simp only [block_diag_submodule_rank.prod_sub_rank_multiplicative] at hS hK h
  linarith [comap_decomposition_block_diag_submodule_rank t S T]

theorem bound_product_block_diag_submodule_rank (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : prod_sub_rank_multiplicative T n)
    (hK : prod_sub_rank_multiplicative T (n ⊓ preimage_2 (π * q) ⊥)) (hq : prod_sub_rank_multiplicative T (n.map q)) :
    theta_log_map (M := M) ((n.map q ⊓ preimage_2 π ⊥).pair_map_from_product T) ≤ theta_log_map (M := M) (n.map q ⊓ preimage_2 π ⊥) * theta_log_map T := by
  have h1 := map_mul_comap (π * q) hn hK
  rw [← map_composition_matrix_product] at h1
  have h2 := val_strictMono_x.monotone (sub_map_mono (block_diag_matrix_block_diag_submodule_rank κ π) (prod_sub_map_kronecker_le q n T))
  have h3 := congrArg (· * theta_log_map T) (rank_map_decomposition (M := M) π (n.map q))
  simp only [block_diag_submodule_rank.prod_sub_rank_multiplicative, sub_map_map_comp] at hq h3
  linarith [comap_decomposition_block_diag_submodule_rank π (n.map q) T]

theorem independence_preserved_under_kernel_map {n : M.Sub ι}
    (rational_submodule_of_morphism : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), prod_sub_rank_multiplicative T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), prod_sub_rank_multiplicative T (n ⊓ preimage_2 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : prod_sub_rank_multiplicative T ((n ⊓ preimage_2 k ⊥).map p) := by
  classical
  set X := (n ⊓ preimage_2 k ⊥).map p
  have hn : prod_sub_rank_multiplicative T n := by simpa [Sub.map_one_eq_self] using rational_submodule_of_morphism (1 : Matrix ι ι R)
  have hK := kernels (Matrix.fromRows k p)
  rw [← inf_kernel_fromRows_decompose] at hK
  have ge := val_strictMono_x.monotone (prod_sub_map_kronecker_le p (n ⊓ preimage_2 k ⊥) T)
  rw [map_mul_comap p (kernels k) hK] at ge
  have le := bound_product_block_diag_submodule_rank (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R))
    (Matrix.fromRows k p) hn (by simpa [Matrix.fromCols_mul_fromRows] using kernels k)
    (rational_submodule_of_morphism _)
  rw [fromRows_kernel_comap_identity, rank_map_of_ker_trivial kernel_fromRows_zero_id_is_bot] at le
  have e := comap_decomposition_block_diag_submodule_rank (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T
  rw [kernel_fromRows_zero_id_is_bot, inf_bot_eq, bot_tensor_product_is_bot, rank_bot_zero, add_zero] at e
  have m := val_strictMono_x.monotone
    (prod_sub_map_kronecker_le (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T)
  exact le_antisymm (by linarith) ge

end section_name_80

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.block_diag_submodule_rank
