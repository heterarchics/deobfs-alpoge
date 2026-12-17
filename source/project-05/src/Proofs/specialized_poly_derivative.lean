module
public import Proofs.height_bound_degree_split
public import Proofs.double_exponential_growth_bounds
import Proofs.mv_polynomial_l1_norm_2
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding algebraic_independence_bounding.partial_derivative_coefficient_bounds

section OneVariable

private lemma unique_alg_equiv_aeval_eq {A : Type} [CommRing A] [Algebra ℤ A] (a : A)
    (Q : MvPolynomial Unit ℤ) :
    Polynomial.aeval a (uniqueAlgEquiv ℤ Unit Q) = aeval (fun _ => a) Q := by
  rw [Polynomial.aeval_def, MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv]

private lemma unique_alg_equiv_commutes_derivative (Q : MvPolynomial Unit ℤ) :
    Polynomial.derivative (uniqueAlgEquiv ℤ Unit Q) = uniqueAlgEquiv ℤ Unit (pderiv () Q) := by
  have hX : uniqueAlgEquiv ℤ Unit (X ()) = Polynomial.X := by simp
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, map_add, map_add]
  | mul_X p u hp =>
    cases u
    rw [map_mul, Polynomial.derivative_mul, hp, hX, Polynomial.derivative_X, pderiv_mul,
      pderiv_X_self, map_add, map_mul, map_mul, hX, map_one]

end OneVariable

theorem exists_specialized_polynomial_with_nonvanishing_derivative {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {w_type : Type} [Fintype w_type] {ρ : w_type → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data ρ}
    (hD : bounded_complexity_condition_derivation_height_main g θ ρ ω) (F : Type) [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_cross_block : z o = 1) :
    ∃ (ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ) (P : Polynomial ℤ),
      bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding ((Finset.univ.erase o).map ⟨some, Option.some_injective _⟩) ρ₀
        (fun i => i.elim (algebraMap k F θ) z) ∧
      (∀ i, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (algebraic_independence_bounding.square_plus_two g) (ρ₀ i)) ∧ ρ₀ (some o) = X (some o) - 1 ∧
      ρ₀ none = Polynomial.aeval (X none) P ∧
      (P.map (Int.castRingHom k)).derivative.eval θ ≠ 0 := by
  obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hD.exists_nonzero_poly_vanishing_at_theta
  obtain ⟨H, ⟨⟩, h_second_component_16, h0, h1⟩ :=
    mu_factor.exists_derivative_nonvanishing_factor hμ0 poly_vanishing_at_theta (g' := algebraic_independence_bounding.square_plus_two g) (by unfold algebraic_independence_bounding.square_plus_two; nlinarith)
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z
  set T : Finset (Option (Fin (r + 1))) := (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩
    with hT
  let ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun i => i.elim (rename (fun _ : Unit => none) H) fun l => if l = o then X (some o) - 1 else 0
  have rho_zero_eq : ρ₀ (some o) = X (some o) - 1 := by simp [ρ₀]
  have rho_pow_pos : ρ₀ none = rename (fun _ : Unit => none) H := rfl
  have norm_eq_self : none ∉ T := by simp [hT]
  have h_mul_le_13 : ∀ l, some l ∈ T ↔ l ≠ o := fun l => by simp [hT]
  have h_val_ge_one_2 : ∀ Q : MvPolynomial Unit ℤ, aeval x (rename (fun _ : Unit => none) Q) =
      algebraMap k F (aeval (fun _ : Unit => θ) Q) := fun Q => by
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  refine ⟨ρ₀, uniqueAlgEquiv ℤ Unit H, ⟨fun i hi => ?_, fun v boolean_component_weight existence_of_differentiable_determinant_function => ?_⟩, fun i => ?_, rho_zero_eq,
    ?_, ?_⟩
  · rcases i with _ | l
    · rw [rho_pow_pos, h_val_ge_one_2, h0, map_zero]
    · change aeval x (if l = o then X (some o) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change z o - 1 = 0
        rw [h_cross_block, sub_self]
      · exact map_zero _
  · have key : ∀ i ∉ T, directional_derivative_form_partial_derivative_coefficient_bounds x v (ρ₀ i) = 0 := existence_of_differentiable_determinant_function
    have hvo : v (some o) = 0 := by
      have h := key (some o) fun h => (h_mul_le_13 o).mp h rfl
      rwa [rho_zero_eq, directional_derivative_sub_partial_derivative_coefficient_bounds, eval_single_variable, eval_one_is_zero, sub_zero] at h
    have v_none_eq_x : v none = 0 := by
      have h := key none norm_eq_self
      rw [rho_pow_pos, eval_rename_unit_derivative, h_val_ge_one_2] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero _).mpr h1)
    funext i
    rcases i with _ | l
    · exact v_none_eq_x
    · by_cases hl : l = o
      · rw [hl]
        exact hvo
      · exact boolean_component_weight _ ((h_mul_le_13 l).mpr hl)
  · have hg2 : 2 ≤ algebraic_independence_bounding.square_plus_two g :=
      (by omega : 2 ≤ g + 2).trans (Nat.le_self_pow two_ne_zero _)
    rcases i with _ | l
    · rw [rho_pow_pos]
      exact h_second_component_16.rename _
    · change bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (algebraic_independence_bounding.square_plus_two g) (if l = o then X (some o) - 1 else 0)
      split_ifs
      · exact ((poly_variable_degree_bound _).sub_2 (one_is_approximable_at_every_degree 1)).mono hg2
      · exact height_zero_polynomial_l1_norm_height _
  · rw [rho_pow_pos, unique_alg_equiv_aeval_eq, rename_eq_aeval]
    rfl
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
      unique_alg_equiv_commutes_derivative, unique_alg_equiv_aeval_eq]
    exact h1

end valuation_height_bounds_4.derivations_and_power_series_independence
