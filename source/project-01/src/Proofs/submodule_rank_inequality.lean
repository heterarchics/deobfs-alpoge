module

public import Proofs.submodule_rank_lattice

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def sub_mod_rank (A : M.Sub ι) : ℝ := r_log_bound (⊤ : M.Sub ι) - r_log_bound A

theorem sub_mod_rank_antitone {A B : M.Sub ι} (h : A ≤ B) : sub_mod_rank B ≤ sub_mod_rank A := sub_le_sub_left (val_strictMono_2.monotone h) _

theorem sub_mod_rank_map_eq (t : Matrix κ ι K) (B : M.Sub κ) :
    sub_mod_rank (M := M) (B.reindex_T t) = sub_mod_rank B - sub_mod_rank (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := entropy_map_add_comap t (⊤ : M.Sub ι)
  have h₂ := entropy_map_add_comap (M := M) t (B.reindex_T t)
  have h₃ := modular_law (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [sub_map_comap, inf_eq_right.2 (sub_comap_mono t bot_le)] at h₂
  simp only [sub_mod_rank]
  linarith

theorem sub_mod_rank_matrix_ineq {t : Matrix κ ι K} {t' : Matrix κ' ι' K} {J : Matrix κ' κ K} {B : M.Sub κ} {B' : M.Sub κ'}
    (mvpoly_eq_sum_monomials_from_support : map J (⊤ : M.Sub κ) = ⊤) (ht : map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB : B.map J ≤ B') :
    sub_mod_rank B' - sub_mod_rank (M := M) (B'.reindex_T t') ≤ sub_mod_rank B - sub_mod_rank (M := M) (B.reindex_T t) := by
  have h₁ := sub_mod_rank_map_eq (M := M) J (map t' ⊤ ⊔ B')
  have h₂ : sub_mod_rank (M := M) (reindex_T J (map t' ⊤ ⊔ B')) ≤ sub_mod_rank (M := M) (map t ⊤ ⊔ B) :=
    sub_mod_rank_antitone (sub_map_le_iff_le_comap.1 (by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2]; exact sup_le_sup ht hB))
  rw [mvpoly_eq_sum_monomials_from_support, top_sup_eq, sub_mod_rank.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [sub_mod_rank_map_eq, sub_mod_rank_map_eq t]
  linarith

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] {f : ∀ j, τ j → ι}

theorem sub_mod_rank_bijective_sum (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2) (A : ∀ j, M.Sub (τ j)) :
    sub_mod_rank (cocycle_rotation_degree_bounds.indexed_comap_iInf f A) = ∑ j, sub_mod_rank (A j) := by
  have top : cocycle_rotation_degree_bounds.indexed_comap_iInf f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (cocycle_rotation_degree_bounds.mem_indexed_comap_iInf_iff f).2 fun _ => top_sub_contains_all _
  simp only [sub_mod_rank, Finset.sum_sub_distrib]
  rw [← top, cocycle_rotation_degree_bounds.rank_sup_eq_sum_rank hf, cocycle_rotation_degree_bounds.rank_sup_eq_sum_rank hf]

theorem sub_mod_rank_pi_sum (A : J → M.Sub ι) : sub_mod_rank (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A) = ∑ j, sub_mod_rank (A j) := by
  have e : matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A = cocycle_rotation_degree_bounds.indexed_comap_iInf (fun j i => (i, j)) A :=
    sub_ext_iff_mem fun _ => mem_sub_iSup.trans (cocycle_rotation_degree_bounds.mem_indexed_comap_iInf_iff _).symm
  rw [e]
  exact sub_mod_rank_bijective_sum ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks

theorem sub_mod_rank_main_ineq {L X V τ : Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E : L → M.Sub ι) (ℓ : X → V → L) (hℓ : ∀ x, Function.Injective (ℓ x)) (J : X → Matrix τ ι K)
    (S : X → Matrix ι τ K) (hS : ∀ x y, J x * S y = if x = y then 1 else 0) (B : X → V → M.Sub τ)
    (hB : ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, sub_mod_rank (B x v) - sub_mod_rank (⨅ v, B x v)) ≤ ∑ l, sub_mod_rank (E l) - sub_mod_rank (⨅ l, E l) := by
  classical
  let 𝒥 : Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have term_idxmeu (F : ι × L → M.W) (φ : X × V) :
      (fun j => H_det_one M.W 𝒥 F (j, φ)) = H_det_one M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, mulVec_apply_x, Fintype.sum_prod_type]
  have key := sub_mod_rank_matrix_ineq (M := M) (t := if_then_pick K (Prod.fst : ι × L → ι))
    (t' := if_then_pick K fun k : τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod E)
    (B' := matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun φ : X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e : reindex_T (if_then_pick K (Prod.fst : ι × L → ι)) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod E) = (⨅ l, E l : M.Sub ι) :=
      sub_ext_iff_mem fun F => sub_comap_of_linearMap_mem.trans (mem_sub_iSup.trans (cocycle_rotation_degree_bounds.mem_iInf_iff_forall_mem (x := F)).symm)
    have e' : reindex_T (if_then_pick K fun k : τ × X × V => (k.1, k.2.1)) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun φ : X × V => B φ.1 φ.2) =
        matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun x => (⨅ v, B x v : M.Sub τ) := sub_ext_iff_mem fun _ => by
      simp only [sub_comap_of_linearMap_mem, mem_sub_iSup, cocycle_rotation_degree_bounds.mem_iInf_iff_forall_mem, Prod.forall]
      rfl
    rwa [e, e', sub_mod_rank_pi_sum, sub_mod_rank_pi_sum, sub_mod_rank_pi_sum, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine sub_map_top_eq_top (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx : x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine sub_map_of_linearMap_mem.2 ⟨fun k => H_det_one M.W (J k.2) F k.1, top_sub_contains_all _, funext fun k => ?_⟩
    rw [reindex_map_apply_eq_comp]
    exact (congrFun (term_idxmeu (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact mem_sub_iSup.2 fun φ => term_idxmeu F φ ▸ hB φ.1 φ.2 ⟨_, mem_sub_iSup.1 hF _, rfl⟩

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
