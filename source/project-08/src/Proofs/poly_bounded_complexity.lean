module
public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent e P) :
    main_estimates_and_descent e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : bounded_dependence_with_constant e y x) : bounded_dependence_with_constant e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hee hb, hz⟩

private theorem variable_bounded_complexity_framework {σ : Type} (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  classical
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

private theorem iterate_99_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G b ≤ G^[99] b := by
  have hlt : ∀ c, c ≤ G c := fun c => by
    have house_pow_le_pow_house : c + 2 < (c + 2) ^ (c + 2) := Nat.lt_pow_self (by omega)
    have cone_satisfaction := hG.2 c
    omega
  have hn : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hlt _)
  rw [Function.iterate_succ_apply']
  exact hG.1 (hn 98)

theorem lift_preserves_prop_n_bounded_complexity_framework_3 : lift_preserves_prop_n_bounded_complexity_framework_2 := by
  classical
  intro G G' hL h_last_component_2 polynomial_evaluation_main_result g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.mpr ⟨l⟩).trans_le hcard
  have hb : ∀ o : Option ι, main_estimates_and_descent g
      (o.elim (X l) fun i => if i ∈ T then X i else ρ i : MvPolynomial ι ℤ) := by
    rintro (_ | i)
    · exact integrality_degree_monotone_polynomial_homogenization_lift hg (variable_bounded_complexity_framework l)
    · by_cases hi : i ∈ T
      · simpa [hi] using integrality_degree_monotone_polynomial_homogenization_lift hg (variable_bounded_complexity_framework i)
      · simpa [hi] using hρ i hi
  have key := h_last_component_2 ι F T ρ x (X l) (G g) hx (polynomial_evaluation_main_result g ι _ hcard hb)
  rw [aeval_X] at key
  exact approximation_monotone_in_degree_approximation_ring_operations ((iterate_99_bound hL.1 g).trans (hL.2 g)) key

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
