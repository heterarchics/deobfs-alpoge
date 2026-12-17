module

public import Proofs.independent_uniform_measure
public import Proofs.crt_gauss_sum_decompose

@[expose] public section

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem modular_approximation_decomposition {ι Θ D : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype D] [DecidableEq D]
    {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : ι → product_finite_type → D → ZMod q} {T : product_finite_type → Θ}
    (hU : uniform_random_variable (shifted_pair (fun o x => X x o) T)) :
    ∃ (F₀ : ι → product_finite_type → D → ZMod m) (Q : ι → product_finite_type → D → Fin (q / m)),
      uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) T) ∧
      ∀ x j, probability_x (fun o => (((X x o j).val : ℕ) : ℤ) ≠ (((F₀ x o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤
        (m : ℝ) / q := by
  classical
  obtain ⟨hX, hT, h_norm_le_t⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  have hX' : uniform_random_variable fun o (α : ι × D) => X α.1 o α.2 :=
    independent_family_measure.indep_equiv_map hX (Equiv.curry ι D (ZMod q)).symm
  have h_proper_analytic_action_3 : Indep (fun o (α : ι × D) => X α.1 o α.2) T :=
    h_norm_le_t.mono (fun o o' h => by
      funext α
      exact congrFun (congrFun h α.1) α.2) (independent_family_measure.indep_self T)
  obtain ⟨E, shifted_polynomial_power, h_adjoin_le_q, hind, hb⟩ := additive_combinatorics_sieve.field_ext_pigeonhole_decoding (σ := ι × D) (q := fun _ => q)
    (X := fun α o => X α.1 o α.2) hX' hT.1 h_proper_analytic_action_3 (m := m) (fun _ => hm)
  let e : ((ι × D) → ZMod m × Fin (q / m)) ≃ (ι → D → ZMod m) × (ι → D → Fin (q / m)) :=
    { toFun := fun g => (fun x j => (g (x, j)).1, fun x j => (g (x, j)).2)
      invFun := fun p α => (p.1 α.1 α.2, p.2 α.1 α.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have affine_theta_formula : uniform_random_variable (shifted_pair (fun o x j => E (x, j) o) fun o x j => shifted_polynomial_power (x, j) o) :=
    independent_family_measure.indep_equiv_map h_adjoin_le_q e
  have h_indep_shifted_6 : Indep (shifted_pair (fun o x j => E (x, j) o) fun o x j => shifted_polynomial_power (x, j) o) T := by
    refine hind.mono (fun o o' h => ?_) (independent_family_measure.indep_self T)
    have h1 : (fun α => E α o) = fun α => E α o' := congrArg (fun p => p.2.1) h
    have h2 : (fun α => shifted_polynomial_power α o) = fun α => shifted_polynomial_power α o' := congrArg (fun p => p.2.2) h
    simp only [shifted_pair, Prod.mk.injEq]
    exact ⟨funext fun x => funext fun j => congrFun h1 (x, j), funext fun x => funext fun j => congrFun h2 (x, j)⟩
  refine ⟨fun x o j => E (x, j) o, fun x o j => shifted_polynomial_power (x, j) o, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨affine_theta_formula, hT, h_indep_shifted_6⟩, fun x j => ?_⟩
  exact hb (x, j)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
