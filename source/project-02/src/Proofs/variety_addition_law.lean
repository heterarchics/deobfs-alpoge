module
public import Proofs.dual_number_tangent
public import Proofs.kahler_differential_module

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial TrivSqZeroExt

theorem addition_law_exists_on_variety : addition_law_exists := by
  intro k _ r ι ρ T o e h0
  refine ⟨addition_law_exists.tangent_space_basis_from_zero T h0, ?_⟩
  have hex : ∀ b, ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, T.good_parametrization_structure b →
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.tree_truncation_data (DualNumber R)),
        T.solution_point_data P b (fun l => inl (x l) + inr (y l)) → T.solution_point_data Q b (fun l => inl (x l)) →
        T.solution_point_data (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
    intro b
    by_cases hb : T.good_parametrization_structure b
    · obtain ⟨c, hc⟩ := addition_law_exists.exists_equiv_data T h0 hb
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose c₀ hc₀ using hex
  let N : ℕ := Finset.univ.sup fun t : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) => (c₀ t.1 t.2.1 t.2.2).totalDegree
  have hN : ∀ b a l, (c₀ b a l).totalDegree ≤ N := fun b a l =>
    Finset.le_sup (f := fun t : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) => (c₀ t.1 t.2.1 t.2.2).totalDegree)
      (Finset.mem_univ (b, a, l))
  choose C h_homogeneous_8 h_homog_component using fun a b l : Fin (r + 1) => exists_homogeneous_component_matching_at_coordinate (c₀ b a l) b N (hN b a l)
  refine ⟨N + 1, fun a b l => X b * C a b l - if l = b then ∑ j, X j * C a b j else 0, ?_, ?_, ?_⟩
  · intro a b l
    refine IsHomogeneous.sub ?_ ?_
    · simpa [add_comm] using (isHomogeneous_X k b).mul (h_homogeneous_8 a b l)
    · split_ifs
      · exact IsHomogeneous.sum _ _ _ fun j _ => by simpa [add_comm] using (isHomogeneous_X k j).mul (h_homogeneous_8 a b j)
      · exact isHomogeneous_zero _ _ _
  · intro a b
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      sub_eq_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro R _ _ b x y P Q hP hQ
    by_cases hb : T.good_parametrization_structure b
    swap
    · exact addition_law_exists.has_root_trivial_when_no_constraint T hP hb _ _ _
    have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (T.valuation_condition_equiv_invariance hQ).1
    have hyb : y b = 0 := by simpa using congrArg TrivSqZeroExt.snd (T.valuation_condition_equiv_invariance hP).1
    refine addition_law_exists.taylor_coefficient_substitution T (hc₀ b hb R x y P Q hP hQ) (funext fun a => ?_)
    have h : ∀ l, aeval x (X b * C a b l - if l = b then ∑ j, X j * C a b j else 0) * y l =
        aeval x (c₀ b a l) * y l := by
      intro l
      by_cases hl : l = b
      · subst hl; simp [hyb]
      · simp [hl, hxb, h_homog_component a b l R x hxb]
    simp only [h]

end valuation_height_bounds_3.derivation_height_main
