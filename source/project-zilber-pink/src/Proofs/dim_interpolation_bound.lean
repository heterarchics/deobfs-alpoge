import Proofs.alg_closure_adjoin_properties

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height
open approximation_growth_bounds (growth_param_conditions E definable_set_via_polynomials complex_structure_matrix Le approximate_function le_one_of_le_enum E_geq_R_monotone_lower_bound E_mono_left E_add_cancel)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem ext_galois_basis (G : composite_prop_bundle) {𝒯} (monomial_to_poly : F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) {V : Set A} (hV : F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) V) {e : ℕ}
    (hd : parametric_algebraic_dependence θ (F.dim Y (F.theta_specialization θ) V) e V) : F.dim Y (F.theta_specialization θ) V ≤ Fintype.card κ ∧
    ∃ (c₀ : κ) (I : Fin (F.dim Y (F.theta_specialization θ) V) → κ), (∀ D f, matrix_entries_are_polynomials_of_degree_le D f → (∃ y, f y ≠ 0) →
      ∃ T ∈ V, θ T c₀ ≠ 0 ∧ f (fun i => F.proportional_entries_from θ c₀ T (I i)) ≠ 0) ∧ ∀ c, ∃ f, matrix_entries_are_polynomials_of_degree_le e f ∧ (∃ y, f y ≠ 0) ∧
      ∀ T ∈ V, θ T c₀ ≠ 0 → f (fun o : Option _ => o.elim (F.proportional_entries_from θ c₀ T c) fun i => F.proportional_entries_from θ c₀ T (I i)) = 0 := by
  obtain ⟨T₀, h₀⟩ := hV.2.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (monomial_to_poly.ne T₀ (theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x hV.1 h₀))
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ n ∈ {n | ∃ j : Fin n → κ, F.faithful_variable_substitution (F.affine_substitution θ c₀ V) j}, n ≤ Fintype.card κ := fun n ⟨j, hj⟩ => by
    simpa using Fintype.card_le_of_injective j fun a b e => X_injective (R := ℂ) (sub_eq_zero.1 (hj _ (by simp [e])))
  have m := Nat.sSup_mem (s := {n | ∃ j : Fin n → κ, F.faithful_variable_substitution (F.affine_substitution θ c₀ V) j}) ⟨0, Fin.elim0, fun P h => MvPolynomial.funext fun y => by
    have : eval _ (rename Fin.elim0 P) = 0 := h _ ⟨T₀, ⟨h₀, hc⟩, rfl⟩
    rw [eval_rename] at this
    rw [map_zero, ← this, Subsingleton.elim y]⟩ ⟨_, extract_witness_from_existential_bounded_field_degree_framework⟩
  rw [show sSup {n | ∃ j : Fin n → κ, F.faithful_variable_substitution (F.affine_substitution θ c₀ V) j} = F.dim Y (F.theta_specialization θ) V from
    ((G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).2 V c₀ hV ⟨T₀, h₀, hc⟩).symm] at m
  refine ⟨extract_witness_from_existential_bounded_field_degree_framework _ m, ?_⟩
  obtain ⟨I, hI⟩ := m
  refine ⟨c₀, I, fun D f ⟨P, _, p⟩ ⟨y, hy⟩ => by_contra fun hn => hy ?_, fun c => ?_⟩
  · rw [p, hI P ?_, map_zero]
    rintro _ ⟨T, t, rfl⟩
    exact (eval_rename I _ P).trans ((p _).symm.trans (by_contra fun z => hn ⟨T, t.1, t.2, z⟩))
  obtain ⟨P, p0, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, -⟩, p1⟩ := hd (Fin.cons c₀ (Fin.cons c I))
  have sc : ∀ x : Fin _ → ℂ, x 0 ≠ 0 → ∀ y : Option _ → ℂ, y none = x 1 / x 0 → (∀ i, y (some i) = x i.succ.succ / x 0) →
      aeval (fun k => Sum.elim id y (Fin.cons (α := fun _ => ℂ ⊕ Option _) (.inl 1)
        (Fin.cons (α := fun _ => ℂ ⊕ Option _) (.inr none) fun i => .inr (some i)) k)) P = (x 0)⁻¹ ^ k * eval x P :=
    fun x z y one_le_y_x y2 => by
      rw [← hom_preserves_smul matrix_left_inverse]
      refine congrArg (eval · P) (funext fun i => ?_)
      refine Fin.cases (by simp [z]) (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp [one_le_y_x, div_eq_inv_mul]
      · simp [y2, div_eq_inv_mul]
  refine ⟨_, aeval_is_polynomial_function (matrix_left_inverse.totalDegree_le.trans matrix_right_inverse) _, ?_, fun T t z =>
    (sc (θ T ∘ Fin.cons c₀ (Fin.cons c I)) z _ rfl fun _ => rfl).trans (by rw [p1 T t, mul_zero])⟩
  obtain ⟨x, hx⟩ : ∃ x, eval x (X 0 * P) ≠ 0 := by_contra fun hn => mul_ne_zero (X_ne_zero 0) p0
    (MvPolynomial.funext fun x => not_not.1 fun z => hn ⟨x, z⟩)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hx
  exact ⟨fun o => o.elim (x 1 / x 0) fun i => x i.succ.succ / x 0,
    (sc x hx.1 _ rfl fun _ => rfl).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx.1)) hx.2)⟩
end theta_series_lie_algebra.lie_ideal_dimension_bounds
