import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.symplectic_lattice_dichotomy
import Proofs.torsion_quadratic_form
import Proofs.symplectic_form_decomposition

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

theorem even_power_modular_form_vanishing_height_approximation_main_2 : symplectic_form_nondegeneracy := by
  intro g k Γ X U ν top w_measure hU
  obtain ⟨e, he, hW⟩ := exists_projection_onto_submodule_matrix_quadratic_forms X.symm_implies _ hU
  obtain ⟨⟨δ, δ₀, hδ⟩, u, hu, h_u_fourth_bound⟩ := symplectic_form_nondegeneracy.rational_linear_lift he top hW
  obtain ⟨F₁, F₂, h₁, h₂, z₁, n₁, n₂⟩ := symplectic_form_nondegeneracy.dual_basis_of_independent X.symm_implies (y := replace_form u) fun l hl =>
    hu (mem_lattice_iff_exists_pair.2 ⟨l, is_injective_matrix_quadratic_forms (by rw [hl, eval_pair_to_element])⟩)
  have int : ∀ m, ∃ m₁ m₂, (δ : ℝ) • (lattice_span m - e (lattice_span m)) = lattice_span m₁ ∧ (δ : ℝ) • e (lattice_span m) = lattice_span m₂ := fun m => by
    obtain ⟨m', hm'⟩ := hδ m
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hm'
    refine ⟨(δ : ℤ) • m + (-1 : ℤ) • m', m', ?_, hm'⟩
    rw [approximation_hypotheses_valuation_definitions.isogeny_addition_formula, approximation_hypotheses_valuation_definitions.embed_int_smul, approximation_hypotheses_valuation_definitions.embed_int_smul, ← hm', smul_sub]
    push_cast
    module
  have c₀ : ν * δ ≠ 0 := mul_ne_zero w_measure δ₀
  have parts : ∀ l ∈ X.lattice, (∃ m, ((ν * δ : ℕ) : ℝ) • (replace_form l - e (replace_form l)) = lattice_span m) ∧
      ∃ m, ((ν * δ : ℕ) : ℝ) • e (replace_form l) = lattice_span m := by
    intro l hl
    obtain ⟨m, rfl⟩ := mem_lattice_iff_exists_pair.1 (X.le hl)
    obtain ⟨m₁, m₂, hm₁, hm₂⟩ := int m
    rw [eval_pair_to_element]
    refine ⟨⟨(ν : ℤ) • m₁, ?_⟩, (ν : ℤ) • m₂, ?_⟩
    · rw [approximation_hypotheses_valuation_definitions.embed_int_smul, ← hm₁, Nat.cast_mul, mul_smul, Int.cast_natCast]
    · rw [approximation_hypotheses_valuation_definitions.embed_int_smul, ← hm₂, Nat.cast_mul, mul_smul, Int.cast_natCast]
  refine ⟨2 * (ν * δ), mul_ne_zero two_ne_zero c₀, even_two_mul _,
    fun x => F₁ (((ν * δ : ℕ) : ℝ) • (x - e x)) * F₂ (((ν * δ : ℕ) : ℝ) • e x), fun h0 => ?_,
    symplectic_form_nondegeneracy.holds_for_sq X.symm_implies he _ h₁ h₂ parts, fun x v ratio_le_sum_cross hx => ?_⟩
  · have nat_matrix_to_real : ((ν * δ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c₀
    have := congrFun h0 (((ν * δ : ℕ) : ℝ)⁻¹ • replace_form u)
    simp only [map_smul, h_u_fourth_bound, smul_zero, sub_zero, smul_inv_smul₀ nat_matrix_to_real, Pi.zero_apply] at this
    exact mul_ne_zero n₁ n₂ this
  · obtain ⟨l, hl, hl'⟩ := matrix_quadratic_forms_2.shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.1 hx
    obtain ⟨m₀, rfl⟩ := mem_lattice_iff_exists_pair.1 (X.le hl)
    obtain ⟨m₁, -, hm₁, -⟩ := int m₀
    have ev : e v = v := (hW v).2 ratio_le_sum_cross
    have key : ((ν * δ : ℕ) : ℝ) • (x - e x) = lattice_span m₁ := by
      rw [← hm₁, ← eval_pair_to_element, hl', map_sub, map_nsmul, ev, ← Nat.cast_smul_eq_nsmul ℝ ν x,
        ← Nat.cast_smul_eq_nsmul ℝ ν (e x), Nat.cast_mul]
      module
    have z := congrFun (h₁.2 _ (pair_maps_into_lattice m₁)) 0
    simp only [sqrt_eight_lambda_eta, eval_pair_to_element, zero_add, z₁] at z
    show F₁ _ * F₂ _ = 0
    rw [key, (mul_eq_zero.1 z).resolve_left (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), zero_mul]

end matrix_quadratic_forms_2.height_approximation_main
