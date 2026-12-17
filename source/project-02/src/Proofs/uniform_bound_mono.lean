module
public import Proofs.halving_descent_bounds
public import Proofs.bivariate_height_bound_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField IsDedekindDomain diophantine_approximation_height_bounds Module

private lemma exists_bounded_irreducible_poly.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : exists_bounded_irreducible_poly F K n B) (hB : B ≤ B') : exists_bounded_irreducible_poly F K n B' := by
  obtain ⟨z, G, hz, hG, witness_exists_4, total_coeff_degree, h_approx_bound_16⟩ := h
  exact ⟨z, G, hz, hG, witness_exists_4, total_coeff_degree, h_approx_bound_16.trans hB⟩

theorem main_statement_implies_uniform_bound (h : filtration_height_bounds) : uniform_bound_exists_linear_recurrence_and_polynomial_bounds := by
  intro g d hg
  obtain ⟨c, C, -, hadm⟩ := h.exponent_bound_growth_step (d := d) hg
  obtain ⟨C', hC', pm_intertwining⟩ := uniform_height_bound_linear_recurrence_and_polynomial_bounds hg d
  refine ⟨C' * max 1 C * (1 + Real.log c.factorial), ?_⟩
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', h_eq_11, term_lghnva, hsize⟩ := conductor_enlargement_bound c S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    transcendental_element_existence_linear_recurrence_and_polynomial_bounds hg F hd K L hgen S' fun l hl => hS l fun h => hl (h_eq_11 h)
  obtain ⟨e', coroot_commutes_with_other_e⟩ := hadm (geometric_setup_linear_recurrence_and_polynomial_bounds.mk F K L hd hgen x hx S' r) term_lghnva ⟨J, e, he⟩
  refine (pm_intertwining _ _ e' coroot_commutes_with_other_e.tobounded_generation_structure).mono ?_
  have h1 := conductor_lower_bound_one S'
  have hmax : max 1 (C * conductor_bound F S') ≤ max 1 C * conductor_bound F S' :=
    max_le (by nlinarith [le_max_left 1 C]) (by nlinarith [le_max_right 1 C])
  calc C' * max 1 (C * conductor_bound F S') ≤ C' * (max 1 C * conductor_bound F S') :=
        mul_le_mul_of_nonneg_left hmax hC'
    _ ≤ C' * (max 1 C * ((1 + Real.log c.factorial) * conductor_bound F S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (by positivity)) hC'
    _ = C' * max 1 C * (1 + Real.log c.factorial) * conductor_bound F S := by ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
