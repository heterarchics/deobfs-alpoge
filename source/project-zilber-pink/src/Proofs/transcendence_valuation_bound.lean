import Proofs.transcendence_height_bounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_growth_height_transcendence
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.H.countability_and_automorphisms
open approximation_growth_bounds hiding mv_poly_height_bound_mono
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds hiding rho_structure mvPolynomial_eval_ring_hom mvPolynomial_eval_ring_hom_eq_aeval mvPolynomial_eval_mem_subring
attribute [local irreducible] approximation_growth_bounds.E
variable {κ L : Type} [Fintype κ] [Field L] [CharZero L] [IsAlgClosed L] {r m X Z N : ℕ} {T : Fin r → L} {ξ : Fin m → L}
  {ev : integral_closure_with_rationals T →+* ℂ} {S : Fin m → ℂ}

theorem K_d_leq_m {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this
theorem polynomial_inequality_bound_bounded_growth_height_transcendence (hX : approximation_growth_bounds.growth_param_conditions X) : (X + 1) * X ≤ E 1 X := single_index hX
theorem transcendence_basis_finrank_bound (hT : IsTranscendenceBasis ℚ T) (i : Fin m) :
    degree_2 T (N * ξ i) ≤ Module.finrank (kernel_sub T) (IntermediateField.adjoin (kernel_sub T) (Set.range ξ)) := by
  have := hT.isAlgebraic_field
  have := adjoin_finite_algebraic_is_finite_dim (K := kernel_sub T) ξ
  have q := IntermediateField.subset_adjoin (kernel_sub T) _ (Set.mem_range_self (f := ξ) i)
  generalize IntermediateField.adjoin (kernel_sub T) (Set.range ξ) = F at *
  exact K_d_leq_m (K := kernel_sub T) (E := F) (F.mul_mem (F.natCast_mem N) q)
theorem valuation_bound_for_scaled_basis (hX : approximation_growth_bounds.growth_param_conditions X) (M : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (i : Fin m) : theta_function_properties_trace_identities_and_valuation_bounds T (N * ξ i) (E 1 X) :=
  theta_function_properties_trace_identities_and_valuation_bounds.mono (finSuccEquiv_degree_bounded (T := T) (a := N * ξ i) (Y := X) M.basis (M.hs i) (le_trans (transcendence_basis_finrank_bound M.basis i) M.rank)) (polynomial_inequality_bound_bounded_growth_height_transcendence hX)
theorem exists_polynomial_representing_basis_element (M : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (e : κ ≃ Fin m) (i : Fin r) : ∃ f : MvPolynomial κ ℤ, polynomial_height_bounds_2.analytic_path_structure f X ∧ aeval (fun i => ξ (e i)) f = T i :=
  let ⟨f, a, b⟩ := M.poly i
  ⟨rename e.symm f, rename_preserves_coeff_bound _ a, by
    rw [aeval_rename, show (fun i => ξ (e i)) ∘ e.symm = ξ from _root_.funext fun i => congrArg ξ (e.apply_symm_apply i), b]⟩
theorem E_bound_composition {k c R : ℕ} (l : c ≤ R) (h : X ≤ E ((k + 7 + c + 2) * c) R) : E 1 X ≤ E ((k + R + 9) * (R + 1)) R := by
  have := Nat.mul_le_mul (show k + 7 + c + 2 ≤ k + R + 9 by omega) l
  refine (E_monotone 1 h).trans ((E_add_cancel _ _ _).trans_le (E_mono_left ?_ _))
  rw [mul_add_one]; omega
theorem valuation_implies_nonzero {k : ℕ} (hX : approximation_growth_bounds.growth_param_conditions X) (M : presentation_data_descent_data_frobenius_lifting S X (E (k + 7) X) T ξ ev N) {i : ℕ} (l : i ≤ k + 5) (a : L)
    (h : theta_function_properties_trace_identities_and_valuation_bounds T a (E i (E 1 X))) : val ev a = 0 → a = 0 :=
  independent_transcendence_vanishing ((hX.E 1).E i) (indep_decrease_index M.indep (by rw [E_add_cancel, E_add_cancel]; exact E_mono_left (by omega) _)) a h
theorem existence_of_G_with_property {s : κ → ℂ} {ξ : κ → L} (hX : approximation_growth_bounds.growth_param_conditions X) (hT : IsTranscendenceBasis ℚ T) (triangular_action_conditions : 0 < N) (height_bound_implications : N ≤ X) (r1 : r ≤ X)
    (c : Fintype.card κ ≤ X) (int : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds T (N * ξ i) X) (to_mvpolynomial : ∀ i, ∃ f : MvPolynomial κ ℤ, polynomial_height_bounds_2.analytic_path_structure f X ∧ aeval ξ f = T i)
    (v : (fun i => val ev (ξ i)) = s) (g : ∀ a, theta_function_properties_trace_identities_and_valuation_bounds T a Z → val ev a = 0 → a = 0)
    (g' : ∀ a, theta_function_properties_trace_identities_and_valuation_bounds T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) : ∃ G pt, G.n = r ∧ transcendence_structure_bounded_growth_height_transcendence s G pt X Z := by
  obtain ⟨j, hj⟩ := bounded_conjugation_integral hT ev
  subst v
  have p1 : ∀ i, (N : L) * T i ∈ (eval_ring_hom_transcendence_valuation_bounds_3 ξ).range := fun i => let ⟨f, _, b⟩ := to_mvpolynomial i; mul_mem (natCast_mem _ _) ⟨f, b⟩
  have p2 : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds ξ (T i) X := fun i => by
    obtain ⟨f, a, b⟩ := to_mvpolynomial i
    rw [← b]; exact ideal_smul_adjoin_characterization hX a
  have rel : ∀ f : MvPolynomial κ ℤ, polynomial_height_bounds_2.analytic_path_structure f X → aeval (fun i => val ev (ξ i)) f = 0 → aeval ξ f = 0 := fun f =>
    mem_open_map_mul hX (fun a h => g' a (((h.up 1).up 1).up 1)) c triangular_action_conditions height_bound_implications int
  have alg : ∀ P : MvPolynomial κ ℂ, analytic_path_structure X P → eval (fun i => val ev (ξ i)) P = 0 → eval (fun i => j (ξ i)) P = 0 := fun P =>
    eval_transfer_via_ring_homomorphism hX c triangular_action_conditions height_bound_implications int g' hj
  exact ⟨⟨r, L, j, T, ξ, N, hT, triangular_action_conditions, fun i => (int i).bounded_mem, p1⟩, ev, rfl, ⟨r1, height_bound_implications⟩, int, p2, fun _ => rfl, g, rel, alg⟩

theorem val_power_bound : transcendence_existence_prop := by
  intro κ _ s k R hR c
  replace hR : approximation_growth_bounds.growth_param_conditions R := hR
  obtain ⟨e⟩ : Nonempty (κ ≃ Fin (Fintype.card κ)) := ⟨Fintype.equivFin κ⟩
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, multiplicative_theta_operator_algebra, h_pt, integral_closure_ratio_property, M⟩ := transcendence_existence _ (k + 7) (s ∘ e.symm) R hR
  have h₀ := hR.mono h_pt
  have b : 2 ^ X ≤ E 1 X := le_one_of_le_enum h₀ (Le.pow (j := 97) .rational_num_bound (.le_of_le_R le_rfl))
  have l := h_pt.trans (E_geq_R_monotone_lower_bound 1 X)
  have weight_decomposition_proximity : E 1 (E 1 (E 1 (E 1 (E 1 X)))) = E 4 (E 1 X) := by simp only [E_add_cancel]
  obtain ⟨G, pt, q, g⟩ := existence_of_G_with_property (s := s) (ξ := fun i => ξ (e i)) (ev := ev) (h₀.E 1) M.basis M.pos (M.le.trans b) (multiplicative_theta_operator_algebra.trans (c.trans l))
    (c.trans l) (fun i => valuation_bound_for_scaled_basis h₀ M (e i)) (fun i => (exists_polynomial_representing_basis_element M e i).imp fun _ h => ⟨mv_poly_height_bound_mono h.1 (E_geq_R_monotone_lower_bound 1 X), h.2⟩)
    (_root_.funext fun i => (M.eval_linear_map_equals_eval (e i)).trans (congrArg s (e.symm_apply_apply i))) (valuation_implies_nonzero h₀ M (Nat.le_add_right k 5))
    fun a h => valuation_implies_nonzero h₀ M (i := 4) (by omega) a (h.mono weight_decomposition_proximity.le)
  exact ⟨G, pt, _, l, E_bound_composition c integral_closure_ratio_property, q.le.trans (multiplicative_theta_operator_algebra.trans c), g⟩

end fast_growing_bounds_algebraic.bounded_growth_height_transcendence
