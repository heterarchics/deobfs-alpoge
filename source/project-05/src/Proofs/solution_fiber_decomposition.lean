module
public import Proofs.coordinate_derivation_identities

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem solution_index_decomposition {ω : gluing_data_structure_derivation_height_main ρ} {L : Type} [Field L] [Algebra k L]
    {o' : Fin (dim S r + 1)} {x : Fin (dim S r + 1) → L} (hx : (eqns_step_construction S ω).base_point_condition o' x) :
    ∃ o, o' = stab_sup_pi S r (o, none) ∧ ω.Λ o = ∅ := by
  obtain ⟨h1, h2⟩ := empty_fiber_implies_none_and_empty (S := S) (Λ := ω.Λ) hx.1
  refine ⟨((stab_sup_pi S r).symm o').1, ?_, h2⟩
  rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem unit_product_at_fiber {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) {o : Fin (r + 1)} (ho : x (stab_sup_pi S r (o, none)) = 1) (s : S)
    (t : Fin 2) : x (stab_sup_pi S r (o, color_count s t)) * x (stab_sup_pi S r (o, den s t)) = 1 := by
  obtain ⟨h0, -, h2⟩ := coordinate_identities_for_index hx o s
  rw [ho, one_pow] at h0 h2
  fin_cases t
  · simpa [color_count, den] using h0
  · simpa [color_count, den] using h2

private theorem restrict_solution_to_base {ω : gluing_data_structure_derivation_height_main ρ} {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    {o : Fin (r + 1)} (hx : (eqns_step_construction S ω).base_point_condition (stab_sup_pi S r (o, none)) x) (hΛ : ω.Λ o = ∅) :
    ω.base_point_condition o (fun l => x (stab_sup_pi S r (l, none))) := by
  refine ⟨hΛ, hx.2.1, fun i => ?_⟩
  simpa [eqns, aeval_rename, Function.comp_def] using hx.2.2 (.inr (.inl (i, none)))

theorem preserve_under_construction_valuation_decomposition_conditions_2 {ω : gluing_data_structure_derivation_height_main ρ} (h : ω.derivation_vanishing_property_good_points_derivations) : (eqns_step_construction S ω).derivation_vanishing_property_good_points_derivations := by
  intro L _ _ o' x hx D hD
  obtain ⟨o, rfl, h_nonvanishing_2⟩ := solution_index_decomposition hx
  have hx1 := hx.2.1
  have hrel := unit_product_at_fiber hx.2.2 hx1
  have hDz : ∀ l, D (x (stab_sup_pi S r (l, none))) = 0 := by
    refine h L o _ (restrict_solution_to_base hx h_nonvanishing_2) D fun a => ?_
    simpa [evaluation_at_none_coord ω a o hx1] using hD (sum_equiv_fin S ω.g (.inl a))
  have hnum : ∀ s t, D (x (stab_sup_pi S r (o, color_count s t))) = 0 := by
    intro s t
    have h0 := hD (sum_equiv_fin S ω.g (.inr (s, t)))
    rw [derivation_action_on_basis_element ω s t o hx1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (right_ne_zero_of_mul_eq_one (hrel s t))
  have hden : ∀ s t, D (x (stab_sup_pi S r (o, den s t))) = 0 := by
    intro s t
    have h0 := congrArg D (hrel s t)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnum, smul_zero, add_zero, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (left_ne_zero_of_mul_eq_one (hrel s t))
  have hcol : ∀ κ, D (x (stab_sup_pi S r (o, κ))) = 0 := by
    rintro (_ | ⟨s, t⟩)
    · exact hDz o
    · fin_cases t
      · exact hnum s 0
      · exact hden s 0
      · exact hnum s 1
      · exact hden s 1
  intro j
  obtain ⟨⟨l, κ⟩, rfl⟩ := (stab_sup_pi S r).surjective j
  rw [coordinate_multiplicative_property hx.2.2 hx1 l κ, Derivation.leibniz, hDz, hcol, smul_zero, smul_zero, add_zero]

theorem preserve_under_construction_valuation_decomposition_conditions_3 {ω : gluing_data_structure_derivation_height_main ρ} (h : ω.ring_like_structure_on_relation) : (eqns_step_construction S ω).ring_like_structure_on_relation := by
  intro L _ _ o' x hx a D D'
  obtain ⟨o, rfl, h_nonvanishing_2⟩ := solution_index_decomposition hx
  have hx1 := hx.2.1
  obtain ⟨e, rfl⟩ := (sum_equiv_fin S ω.g).surjective a
  rcases e with a | ⟨s, t⟩
  · simp only [evaluation_at_none_coord ω a o hx1]
    exact h L o _ (restrict_solution_to_base hx h_nonvanishing_2) a D D'
  · have hrel := unit_product_at_fiber hx.2.2 hx1 s t
    simp only [derivation_action_on_basis_element ω s t o hx1]
    set v := x (stab_sup_pi S r (o, color_count s t))
    set u := x (stab_sup_pi S r (o, den s t))
    have e1 := congrArg D hrel
    have e2 := congrArg D' hrel
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e1 e2
    rw [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    linear_combination (u * D' v) * e1 - (u * D v) * e2 - (D u * D' v - D' u * D v) * hrel

end valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
