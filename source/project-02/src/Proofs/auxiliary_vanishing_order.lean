module
public import Proofs.pderiv_conditions
public import Proofs.jacobian_determinant_ratio
public import Proofs.aeval_option_substitution
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence.power_series_vanishing_and_divisibility
open NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {w_type : Type} [Fintype w_type]
  {ρ : w_type → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data ρ} {F : Type} [Field F] [Algebra k F]
  {ι T : Type} {x : ι → F} {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {arithmetic_expression_p_a_N : T → ι → MvPolynomial ι ℤ} {m weighted_j_derivative : ℕ}

theorem auxiliary_vanishing_order_one (hD : bounded_complexity_condition_derivation_height_main g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι) (linear_term_eq : x n_dim = algebraMap k F θ)
    (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim)) (h_param_power_bound : ∀ t l, bounded_height_number_field_structure weighted_j_derivative (arithmetic_expression_p_a_N t l))
    (h_denominator_bound : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (arithmetic_expression_p_a_N t l)) (a : Fin ω.g)
    (t : T) : field_extension_data w J 1 (2 * m + weighted_j_derivative) (pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl a t) := by
  have hr := hD.r_plus_one_le_g
  have hc := hD.every_omega_c_is_represented
  have h_deg : ∀ l, field_extension_data w J 0 g (aeval (fun l ↦ w (witt_index_inr_inr_inr_inl l)) (ω.c a o l)) := by
    intro l
    obtain ⟨q, hq, hs⟩ := hc a o l
    set y : Option (Fin (r + 1)) → MvPowerSeries T F := fun o' ↦ o'.elim (w n_dim) (w ∘ witt_index_inr_inr_inr_inl)
    have hy : y none = algebraMap k (MvPowerSeries T F) θ := by
      simp only [y, Option.elim_none, wt_eq_prod_formula, linear_term_eq, ← IsScalarTower.algebraMap_apply]
    have hspec := aeval_option_elimination (L := MvPowerSeries T F) θ q y hy
    rw [hs] at hspec
    have h_aeval_quotient : aeval y q = aeval w (rename (fun o' ↦ o'.elim n_dim witt_index_inr_inr_inr_inl) q) := by
      rw [aeval_rename]
      exact congrArg (fun z ↦ aeval z q) (funext fun o' ↦ by cases o' <;> rfl)
    have h_arg_eq_if : aeval (fun l ↦ w (witt_index_inr_inr_inr_inl l)) (ω.c a o l) =
        aeval w (rename (fun o' ↦ o'.elim n_dim witt_index_inr_inr_inr_inl) q) := by
      rw [← h_aeval_quotient]
      simp only [MvPolynomial.aeval_def, algebraMap_int_eq] at hspec ⊢
      rw [RingHom.ext_int (algebraMap ℤ (MvPowerSeries T F)) (Int.castRingHom _)]
      exact hspec.symm
    rw [h_arg_eq_if]
    exact of_polynomial (bounded_height_number_field_structure.rename _ hq)
  have log_height_bound : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), field_extension_data w J 1 (g + weighted_j_derivative)
      (aeval (fun l ↦ w (witt_index_inr_inr_inr_inl l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (witt_index_inr_inr_inr_inl l))) := by
    intro l _
    simpa using (h_deg l).mul (pderiv_satisfies_base h_param_power_bound h_denominator_bound t (witt_index_inr_inr_inr_inl l))
  have hsum := field_extension_data.growth_bound_finset_sum Finset.univ log_height_bound
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum.mono (by omega)

theorem auxiliary_vanishing_order_n (hD : bounded_complexity_condition_derivation_height_main g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι) (linear_term_eq : x n_dim = algebraMap k F θ)
    (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim)) (h_param_power_bound : ∀ t l, bounded_height_number_field_structure weighted_j_derivative (arithmetic_expression_p_a_N t l))
    (h_denominator_bound : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (arithmetic_expression_p_a_N t l)) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    field_extension_data w J n (n * (2 * m + weighted_j_derivative + n)) (jacobian_determinant_derivations_and_power_series_independence ω o w witt_index_inr_inr_inr_inl ν I) := by
  have h := field_extension_data.det (M := Matrix.of fun i j ↦ pderiv_eval_matrix_entry ω o w witt_index_inr_inr_inr_inl (I i) (ν j))
    (fun i j ↦ auxiliary_vanishing_order_one hD hgm o witt_index_inr_inr_inr_inl n_dim linear_term_eq wt_eq_prod_formula h_param_power_bound h_denominator_bound (I i) (ν j))
  simpa [jacobian_determinant_derivations_and_power_series_independence, Fintype.card_fin] using h

end valuation_height_bounds_3.derivations_and_power_series_independence.power_series_vanishing_and_divisibility
