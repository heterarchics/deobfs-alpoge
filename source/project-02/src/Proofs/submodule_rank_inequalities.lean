import Proofs.submodule_distance_ratio

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace submodule_rank_inequalities

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem dim_sup_plus_dim_inf (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem no_bad_pair_monotone {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem nonneg_submodule_rank_inequalities (A B : Submodule K W) : 0 ≤ relative_rank_complement A B := by
  have := no_bad_pair_monotone (le_sup_right : B ≤ A ⊔ B)
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem le_finrank (A B : Submodule K W) : relative_rank_complement A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem eq_zero_of_le {A B : Submodule K W} (h : A ≤ B) : relative_rank_complement A B = 0 := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; rw [sup_eq_right.2 h, sub_self]

theorem triangle_inequality_submodule_rank_inequalities (A B C : Submodule K W) : relative_rank_complement A C ≤ relative_rank_complement A B + relative_rank_complement B C := by
  have h1 := dim_sup_plus_dim_inf (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    no_bad_pair_monotone (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    no_bad_pair_monotone (le_inf le_sup_right le_sup_left)
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem inf_inequality (A B C : Submodule K W) : relative_rank_complement A (B ⊓ C) ≤ relative_rank_complement A B + relative_rank_complement A C := by
  have h1 := dim_sup_plus_dim_inf (A ⊔ B) (A ⊔ C)
  have h2 := dim_sup_plus_dim_inf B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    no_bad_pair_monotone (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    no_bad_pair_monotone (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem sup_inequality (A A' C : Submodule K W) : relative_rank_complement (A ⊔ A') C ≤ relative_rank_complement A C + relative_rank_complement A' C := by
  have h1 := dim_sup_plus_dim_inf (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    no_bad_pair_monotone (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    no_bad_pair_monotone (le_inf le_sup_right le_sup_right)
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem dual_annihilator (A A' : Submodule K W) :
    relative_rank_complement A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have h_finrank_sum_eq : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have finrank_dual_sum : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem div_add_div_le {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one' {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

end submodule_rank_inequalities

open submodule_rank_inequalities in
theorem eval_eq_dual_annihilator {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x : boolean_formula (move_type ι V)) :
    x.eval (zmod_to_submodule p dep N y) = (submodule_from_lattice p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (zmod_to_submodule p dep N y) ⊔ x'.eval (zmod_to_submodule p dep N y) = (submodule_from_lattice p dep N y x ⊓ submodule_from_lattice p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (zmod_to_submodule p dep N y) ⊓ x'.eval (zmod_to_submodule p dep N y) = (submodule_from_lattice p dep N y x ⊔ submodule_from_lattice p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

open submodule_rank_inequalities in
theorem main_result_hilbert_nullstellensatz_core : spectrum_map_composition := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) := Nat.cast_nonneg _
  have ev : ∀ w : boolean_formula (move_type ι V), w.eval (zmod_to_submodule p dep N y) = (submodule_from_lattice p dep N y w).dualAnnihilator :=
    eval_eq_dual_annihilator p dep N y
  refine ⟨ev x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold height_data_distance normalized_submodule_index; rw [ev, ev, dual_annihilator]
  · exact div_nonneg (nonneg_submodule_rank_inequalities _ _) hd
  · exact div_le_one' (le_finrank _ _) hd
  · intro h
    unfold height_data_distance
    rw [ev, ev, eq_zero_of_le (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold height_data_distance; exact div_add_div_le (triangle_inequality_submodule_rank_inequalities _ _ _) hd
  · unfold height_data_distance
    exact div_add_div_le (by
      show relative_rank_complement _ (x'.eval (zmod_to_submodule p dep N y) ⊓ x''.eval (zmod_to_submodule p dep N y)) ≤ _
      exact inf_inequality _ _ _) hd
  · unfold height_data_distance
    exact div_add_div_le (by
      show relative_rank_complement (x.eval (zmod_to_submodule p dep N y) ⊔ x'.eval (zmod_to_submodule p dep N y)) _ ≤ _
      exact sup_inequality _ _ _) hd

end bounded_height_framework.hilbert_nullstellensatz_core
