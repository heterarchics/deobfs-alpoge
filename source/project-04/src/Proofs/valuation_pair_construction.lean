import Proofs.growth_lift_preservation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms.transcendence_basis_structure
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

variable {d : ℕ} (X : transcendence_basis_structure d)

theorem T_nonzero_pair_valuation_construction (i : Fin X.n) : X.T i ≠ 0 := fun h => X.basis.1.ne_zero i (by simp [h, X.zero])

theorem y_succ_nonzero (b : Fin (d + 1)) : X.y b.succ ≠ 0 := fun h => Fin.succ_ne_zero b (X.injective (h.trans X.zero.symm))

abbrev to_pair {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e)
    (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0) : Pair where
  K := X.K
  M := d
  x := X.y ∘ Fin.succ
  x_zero := X.one
  x_ne := X.y_succ_nonzero
  adjoin_eq_top_3 := by
    refine top_unique (X.top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [X.zero]
    exact zero_mem _
  n := X.n
  shift_deriv := X.D
  r := 1
  g _ := g
  deg _ := e
  homogeneous _ := hg
  proper := ⟨0, h₀⟩

def index (i : Fin X.n) : Fin (d + 1) := (X.T i).pred (X.T_nonzero_pair_valuation_construction i)

theorem index_compose_succ_eq_T {F : Type} (y : Fin (d + 2) → F) : (y ∘ Fin.succ) ∘ X.index = y ∘ X.T := by
  ext i
  simp [index]

variable {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e) (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0)

theorem for_pair_pair_valuation_construction_2 {s : ℕ} (h : X.good_tuple_structure_truncated_gauge_approximation s X.y) (hs : main_estimates_and_descent s g) : pair_good_condition s (X.to_pair hg h₀) X.index := by
  refine ⟨(Nat.le_succ _).trans h.1, ?_, fun b => ?_, fun _ => hs⟩ <;> simp only [X.index_compose_succ_eq_T]
  exacts [X.basis.1, h.2 _]

theorem for_pair_pair_valuation_construction_3 : height_bound_implication_chain.pair_orthogonality_condition (X.to_pair hg h₀) X.index := fun i j => by
  simpa [index, @eq_comm _ i j] using X.dual j i

theorem eq_D (u : Fin X.n → X.K) : (X.to_pair hg h₀).determinant_ratio u = multiplicity_limsup X.D u :=
  (Matrix.det_transpose _).symm

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms.transcendence_basis_structure
