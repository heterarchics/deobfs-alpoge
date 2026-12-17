module
public import Proofs.height_bound_inequalities
public import Proofs.height_deletion_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K]

private theorem sup_fin_cons_le_sup_fin (f : K → ℝ) {n : ℕ} (α : Fin n → K) (l : Fin n) :
    ⨆ k : Fin (1 + 1), f ((Fin.cons 1 ![α l] : Fin (1 + 1) → K) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → K) k) := by
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → K) k)).bddAbove
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · exact le_ciSup_of_le hb 0 (by simp)
  · refine Fin.cases ?_ (fun j => j.elim0) k'
    exact le_ciSup_of_le hb l.succ (by simp)

theorem coordinate_height_le_total_height : coordinate_height_le_total := by
  intro K _ _ n α l
  exact height_comparison_all_places _ _ (fun w => sup_fin_cons_le_sup_fin (fun y => w y) α l)
    (fun v => sup_fin_cons_le_sup_fin (fun y => v y) α l)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
