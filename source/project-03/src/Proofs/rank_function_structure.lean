module

public import Proofs.approximable_valuation_place
public import Proofs.ultralimit_module_bound
import Proofs.submodule_rank_annihilator

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure rank_function_structure_entropy_decomposition_determinant_3 (R : Type) [CommRing R] (T : Type) [Preorder T] where
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  matroid_rank_zero_iff_all_algebraic : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0
  degree_identity_under_map : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c : μ → T) (b : κ → T) (a : ι → T)
    (s : Matrix μ κ R) (t : Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) → (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s * t) ≤ rk c b s ∧ rk c a (s * t) ≤ rk b a t
  rank_function : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → T) (b' : κ' → T)
    (a : ι → T) (a' : ι' → T) (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) → (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t + rk b' a' t' ∧
    rk b a t + rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
private def rank_function_structure_entropy_decomposition_determinant_3.rank_to_nondegenerate_rank {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : rank_function_structure_entropy_decomposition_determinant_3 R T) :
    submodule_rank_annihilator.matrix_norm_structure_submodule_rank_annihilator R T where
  N a t := r.rk (fun _ => ⊤) a t
  zero a := by rw [r.matroid_rank_zero_iff_all_algebraic, NNReal.coe_zero]
  row a s t := (r.degree_identity_under_map _ (fun _ => ⊤) a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
  col b a s t h := (r.degree_identity_under_map _ b a s t (fun _ _ _ => le_top) h).1
  diag a a' t t' := by
    have h := (r.rank_function (fun _ => ⊤) (fun _ => ⊤) a a' t t' 0 (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).1
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h.le
  triangular_map a a' t t' w := by
    have h := (r.rank_function (fun _ => ⊤) (fun _ => ⊤) a a' t t' w (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).2
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h
theorem rank_function_structure_entropy_decomposition_determinant_3.uniform_rank_formula {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : rank_function_structure_entropy_decomposition_determinant_3 R T) :
    ∃ (M : finite_strict_complete_distance.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
        finite_strict_complete_distance.log_cubed_bound (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  r.rank_to_nondegenerate_rank.uniform_rank_formula

end entropy_decomposition_determinant
