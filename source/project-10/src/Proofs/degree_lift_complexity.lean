module
public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem poly_variable_degree_bound {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    main_estimates_and_descent g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

namespace size_bound_class

private theorem lift_succ_le {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 c))
  exact (h.1.1.monotone_iterate_of_le_map (hle b) (by norm_num : 1 ≤ 99)).trans (h.2 b)

theorem lift_preserves_coordinate_complexity_bound : lift_preserves_prop_n_bounded_complexity_framework_2 := by
  classical
  intro G G' hG h_last_component_2 polynomial_evaluation_main_result g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hf : ∀ o : Option ι,
      main_estimates_and_descent g ((fun o : Option ι => o.elim (X l) fun i => if i ∈ T then X i else ρ i) o) := by
    rintro (_ | i)
    · exact poly_variable_degree_bound hg l
    · dsimp only [Option.elim]
      split_ifs with hi
      · exact poly_variable_degree_bound hg i
      · exact hρ i hi
  have h := h_last_component_2 ι F T ρ x (X l) (G g) hx (polynomial_evaluation_main_result g ι _ hcard hf)
  rw [aeval_X] at h
  exact monotone_in_degree_parameter_height_bound_implication_chain (lift_succ_le hG g) h

end size_bound_class
end bounded_height_framework.V.algebraic_independence_bounding
