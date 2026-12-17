module
public import Proofs.bivariate_bijection

@[expose] public section

namespace bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
open MvPolynomial bounded_height_framework.valid_construction.hilbert_irreducibility_main

private lemma set_monotone_in_alpha {q α : ℝ} (hq : 0 < q) (eval_eq_deriv : q ≤ α) : rational_line_region q ⊆ rational_line_region α := by
  rintro z ⟨h0, h1⟩
  have k_nonneg : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right eval_eq_deriv hx)⟩

private lemma not_under_conditions (hT : representability_implies_density) (hF : density_implies_missing_natural) {f : lie_adjoint_and_bilinear_forms} {α : ℝ} (hp : val_bij_on_line_region f α) :
    ¬ degenerate_or_pell_form f := by
  intro ht
  obtain ⟨n, hn⟩ := hF f (hT f ht)
  obtain ⟨z, -, hz⟩ := hp.2.surjOn ⟨n, rfl⟩
  exact hn ⟨z, hz⟩

private lemma nonneg_poly_positive_on_set (hR : degree_ge3_implies_one_of_two_properties) (hC : non_injectivity_on_fewpoints_set) (hT : representability_implies_density) (hF : density_implies_missing_natural)
    {f : lie_adjoint_and_bilinear_forms} {α : ℝ} (hp : val_bij_on_line_region f α) (hd : 3 ≤ f.totalDegree) {q : ℚ} (hq : 0 < q) (eval_eq_deriv : (q : ℝ) ≤ α) :
    bounded_value_set_cardinality f (rational_line_region q) := by
  have hsub := set_monotone_in_alpha (by exact_mod_cast hq) eval_eq_deriv
  rcases hR f q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC f _ h (hp.2.injOn.mono fun z hz => hsub hz)).elim
  · exact absurd h (not_under_conditions hT hF hp)
  · refine absurd ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩ hb
    obtain ⟨n, hn⟩ := hp.2.mapsTo (hsub hz)
    rw [← hn]
    exact Nat.cast_nonneg n

theorem degree_ge3_lattice_implication_main : degree_ge3_lattice_implication := by
  intro hL hR hY hC hT hF f α hp hd
  have hα := hp.1
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ :=
      (hY f α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right (not_under_conditions hT hF hp)
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans integral_valued_implies_bounded_denominator
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right integral_valued_implies_bounded_denominator hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _
      (nonneg_poly_positive_on_set hR hC hT hF hp hd (by exact_mod_cast hq) norm_inv_two_rat_le_one.le)
      ((hL f).2.1 _ _ hs ((hL f).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have k_nonneg : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have eval_rename_sum_inr_eq_aeval_map : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact nonneg_poly_positive_on_set hR hC hT hF hp hd (by exact_mod_cast hα) le_rfl

end bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting
