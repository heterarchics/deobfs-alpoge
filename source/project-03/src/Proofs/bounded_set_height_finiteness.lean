module
public import Proofs.bounded_height_diophantine
public import Proofs.height_normalization
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

open Height

private theorem log_height_one_le_cons_height_and_lattice_definitions {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (m + 1) → K) := by
  have h : (![x i, 1] : Fin 2 → K) = (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![i.succ, 0] := by
    ext j
    fin_cases j <;> rfl
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private theorem log_height_one_le_finrank_mul {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ (Module.finrank ℚ K : ℝ) * height_with_unity_prepended x := by
  have kernel_nonzero : (Fin.cons 1 x : Fin (m + 1) → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [height_with_unity_prepended, height_normalization_conjecture_theorem.2 K _ _ kernel_nonzero, mul_div_cancel₀ _ hd.ne']
  exact log_height_one_le_cons_height_and_lattice_definitions x i

theorem bounded_set_finite_holds : bounded_set_finite_height_and_lattice_definitions := by
  intro K _ _ m B
  have hfin : (Set.univ.pi fun _ : Fin m =>
      {t : K | logHeight₁ t ≤ (Module.finrank ℚ K : ℝ) * B}).Finite :=
    Set.Finite.pi fun _ => NumberField.finite_setOfPred_logHeight₁_le K _
  refine hfin.subset fun x hx i _ => ?_
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  exact (log_height_one_le_finrank_mul x i).trans (mul_le_mul_of_nonneg_left hx hd)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
