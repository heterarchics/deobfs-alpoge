module

public import Proofs.cover_quotient_matroid
public import Proofs.ultraproduct_module_limits
import Proofs.submodule_rank_monotone

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure matrix_rank_structure (R : Type) [CommRing R] (T : Type) [Preorder T] where
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  matroid_rank_zero_iff_all_algebraic : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0
  product_submodule_rank_bound : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c : μ → T) (b : κ → T) (a : ι → T)
    (s : Matrix μ κ R) (t : Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) →
    (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s * t) ≤ rk c b s ∧ rk c a (s * t) ≤ rk b a t
  rank_function : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → T)
    (b' : κ' → T)
    (a : ι → T) (a' : ι' → T) (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) →
    (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t + rk b' a' t' ∧
    rk b a t + rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
private def matrix_rank_structure.rank_to_instance {R T : Type} [CommRing R] [Preorder T] [OrderTop T]
    (r : matrix_rank_structure R T) :
    submodule_rank_annihilator.matrix_norm_class R T where
  N a t := r.rk (fun _ => ⊤) a t
  zero a := by rw [r.matroid_rank_zero_iff_all_algebraic, NNReal.coe_zero]
  row a s t := (r.product_submodule_rank_bound _ (fun _ => ⊤) a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
  col b a s t h := (r.product_submodule_rank_bound _ b a s t (fun _ _ _ => le_top) h).1
  diag a a' t t' := by
    have h := (r.rank_function (fun _ => ⊤) (fun _ => ⊤) a a' t t'
      0 (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).1
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h.le
  three_way_shifted_sum a a' t t' w := by
    have h := (r.rank_function (fun _ => ⊤) (fun _ => ⊤) a a' t t'
      w (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).2
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h
theorem matrix_rank_structure.exists_faithful_embedding {R T : Type} [CommRing R] [Preorder T] [OrderTop T]
    (r : matrix_rank_structure R T) :
    ∃ (M : finite_strict_complete_distance.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
        finite_strict_complete_distance.theta_log_map (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  r.rank_to_instance.exists_faithful_embedding
end entropy_decomposition_determinant
