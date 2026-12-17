import Proofs.dual_annihilator_rank

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace dual_annihilator_axioms

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem dim_sup_inf_formula (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem dim_monotone_submodule_codim_dimension_identities {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem codim_nonneg (A B : Submodule K W) : 0 ≤ relative_rank_complement A B := by
  have := dim_monotone_submodule_codim_dimension_identities (le_sup_right : B ≤ A ⊔ B)
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem codim_le_total_dim (A B : Submodule K W) : relative_rank_complement A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

omit [FiniteDimensional K W] in
theorem codim_eq_zero_of_le {A B : Submodule K W} (h : A ≤ B) : relative_rank_complement A B = 0 := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; rw [sup_eq_right.2 h, sub_self]

theorem codim_triangle_inequality (A B C : Submodule K W) : relative_rank_complement A C ≤ relative_rank_complement A B + relative_rank_complement B C := by
  have h1 := dim_sup_inf_formula (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (le_inf le_sup_right le_sup_left)
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem codim_inf_subadditive (A B C : Submodule K W) : relative_rank_complement A (B ⊓ C) ≤ relative_rank_complement A B + relative_rank_complement A C := by
  have h1 := dim_sup_inf_formula (A ⊔ B) (A ⊔ C)
  have h2 := dim_sup_inf_formula B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem codim_sup_subadditive (A A' C : Submodule K W) : relative_rank_complement (A ⊔ A') C ≤ relative_rank_complement A C + relative_rank_complement A' C := by
  have h1 := dim_sup_inf_formula (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    dim_monotone_submodule_codim_dimension_identities (le_inf le_sup_right le_sup_right)
  unfold entropy_decomposition_determinant.module_map_teichmuller.relative_rank_complement; linarith

theorem codim_dual_annihilator (A A' : Submodule K W) :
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

theorem div_add_right_mono {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one_of_le_codim_dimension_identities {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem eval_dual_annihilator_identity_codim_dimension_identities_2 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_over_Zp p) (x : boolean_formula (move_type ι V)) :
    x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) = (term_to_submodule p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊔ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) =
      (term_to_submodule p dep N y x ⊓ term_to_submodule p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊓ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) =
      (term_to_submodule p dep N y x ⊔ term_to_submodule p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end dual_annihilator_axioms

open dual_annihilator_axioms in
theorem dual_annihilator_axioms_holds : dual_annihilator_axioms := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) := Nat.cast_nonneg _
  have he : ∀ w : boolean_formula (move_type ι V), w.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) = (term_to_submodule p dep N y w).dualAnnihilator :=
    eval_dual_annihilator_identity_codim_dimension_identities_2 p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold normalized_eval_ratio normalized_rank_ratio; rw [he, he, codim_dual_annihilator]
  · exact div_nonneg (codim_nonneg _ _) hd
  · exact div_le_one_of_le_codim_dimension_identities (codim_le_total_dim _ _) hd
  · intro h
    unfold normalized_eval_ratio
    rw [he, he, codim_eq_zero_of_le (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold normalized_eval_ratio; exact div_add_right_mono (codim_triangle_inequality _ _ _) hd
  · unfold normalized_eval_ratio
    exact div_add_right_mono (by
      show relative_rank_complement _ (x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊓ x''.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) ≤ _
      exact codim_inf_subadditive _ _ _) hd
  · unfold normalized_eval_ratio
    exact div_add_right_mono (by
      show relative_rank_complement (x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y) ⊔ x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) _ ≤ _
      exact codim_sup_subadditive _ _ _) hd

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
