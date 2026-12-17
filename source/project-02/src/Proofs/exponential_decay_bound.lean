module
public import Proofs.positive_scaling_existence
public import Proofs.rooted_config_cover_construction

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

theorem reduced_family_structure.exponential_decay_bound_linear_recurrence_and_polynomial_bounds (h_intro_var_48 : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (V : reduced_family_structure hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le, a⟩ := by
  classical
  obtain ⟨R, A, ρ₁, h_psi_prop_5, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := V.existence_of_bounded_approximation_for_valuation hδ
  rcases isEmpty_or_nonempty Ω with sym_implies | ⟨⟨orthogonal_pair_l⟩⟩
  · exact ⟨1, one_pos, fun o => isEmptyElim o⟩
  have root : Fin s.β.r := ⟨0, by have := (V.C orthogonal_pair_l).two_le; omega⟩
  have h_good_regime : ∀ o, ((V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o))) →
      ∃ (τ : strategy_config_type s R) (hτ : τ.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation root),
        Nonempty ((V.C o).extended_spectrum_data (τ.degree_threshold_bound A root hτ) (V.lam o) (δ * V.J o)) := by
    rintro o ⟨hs, a, ha⟩
    obtain ⟨U, q, h⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting o hs
    exact h.existence_of_rooted_config_cover hT ha.le root
  choose τ hτ hF using h_good_regime
  let σ : Ω → Option (strategy_config_type s R) := fun o =>
    if h : (V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) then some (τ o h) else none
  refine uniform_radius_finite_fibers σ
    (P := fun ρ o => (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le, a⟩) ?_ ?_
  · intro ρ ρ' o _ hle hP hs
    exact hP (hs.trans (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (V.lam_ge_1 o))))
  rintro (_ | t)
  · refine ⟨ρ₁, h_psi_prop_5, fun o ho hs a => ?_⟩
    by_contra hlt
    have hb : (V.X o).size ≤ ρ₁ * V.J o ∧
        ∃ a, V.lam o ⟨valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) :=
      ⟨hs, a, not_le.1 hlt⟩
    simp [σ, hb] at ho
  by_cases ht : t.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation root
  swap
  · refine ⟨1, one_pos, fun o ho => ?_⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    cases Option.some_inj.1 ho
    exact absurd (hτ o hb) ht
  have key : ∀ o : {o // σ o = some t},
      Nonempty ((V.C o.1).extended_spectrum_data (t.degree_threshold_bound A root ht) (V.lam o.1) (δ * V.J o.1)) := by
    rintro ⟨o, ho⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    obtain rfl := Option.some_inj.1 ho
    exact hF o hb
  obtain ⟨ρ, hρ, hlt⟩ := (V.reindex_T (Subtype.val : {o // σ o = some t} → Ω)).existence_positive_scaling h_intro_var_48 hs
    (t.degree_threshold_bound A root ht) rfl (fun _ => rfl) hδ fun o => Classical.choice (key o)
  exact ⟨ρ, hρ, fun o ho hs => absurd hs (not_le.2 (hlt ⟨o, ho⟩))⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
