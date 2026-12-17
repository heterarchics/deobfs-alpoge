import Proofs.valuation_approximation_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V WithZero smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data ultraproduct_valuation_hierarchy
open scoped Classical

namespace valuation_evaluation_multiplicativity
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [transcendence_cone_data K L] (x : place_type_measure_minkowski_constructions K L)

theorem evaluation_power_multiplicative {f : L} (h : x.1 f ≤ 1) (n : ℕ) : x.ev (f ^ n) = x.ev f ^ n := by
  obtain ⟨φ, e⟩ := x.ev_factors_through_ring_hom
  exact (e (⟨f, h⟩ ^ n)).symm.trans ((map_pow φ _ n).trans (congrArg (· ^ n) (e ⟨f, h⟩)))

theorem derivation_quotient_evaluation {d : Derivation K L L} (d0 : d ≠ 0) {τ u : L} (hτ : x.to_fin_conversion τ = 1) (hu : x.to_fin_conversion u = 1) :
    x.1 (d τ / d u) ≤ 1 ∧ x.ev (d τ / d u) = x.ev (τ / u) := by
  obtain ⟨u0, exists_derivative_operator⟩ := unit_valuation_implies_val_equal x hu
  obtain ⟨du, unit_nonzero_val⟩ := derivation_of_unit_nonzero_val d0 x hu
  have period_matrix_col0 : x.1 (τ / u) ≤ 1 := by
    rw [map_div₀, (unit_valuation_implies_val_equal x hτ).2, exists_derivative_operator]
    exact div_self_le_one _
  have e : d τ / d u = τ / u + u * (d (τ / u) / d u) := by
    have : d τ = d (τ / u * u) := by rw [div_mul_cancel₀ _ u0]
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ du, mul_div_assoc]
  have s : x.1 (u * (d (τ / u) / d u)) < 1 := by
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le ((x.valuation_of_over_prime_positive u0).1 (by omega)) ?_
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 du)), unit_nonzero_val]
    exact derivation_val_bound_by_generator d x period_matrix_col0
  rw [e, x.ev_add_tree_pullback_submodule period_matrix_col0 s.le, (x.residue_map_eq_zero_iff s.le).2 s, add_zero]
  exact ⟨x.1.map_add_le period_matrix_col0 s.le, rfl⟩

theorem distance_is_little_o {n : ℕ} {A : Fin n → L} {a : Fin n → K} (h : reduction_data_structure_perturbed_var_map_bounds x.1.valuationSubring A a) {i : Fin n}
    (hi : ∀ i', x.1.valuationSubring.valuation (A i') ≤ x.1.valuationSubring.valuation (A i)) :
    ∃ μ, x.1 (μ * A i) = 1 ∧ ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := by
  obtain ⟨a0, μ, hμ⟩ := h
  have q := x.1.isEquiv_valuation_valuationSubring
  have k : ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := fun i' =>
    have := q.lt_one_iff_lt_one.2 (hμ i')
    ⟨valuation_element_bound x this, x.valuation_residue_unique this⟩
  obtain ⟨i', h'⟩ := Function.ne_iff.1 a0
  refine ⟨μ, le_antisymm (k i).1 ?_, k⟩
  have : 1 ≤ x.1 (μ * A i') := not_lt.1 fun c => h' ((k i').2.symm.trans ((x.residue_map_eq_zero_iff c.le).2 c))
  refine this.trans ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' le_rfl ((q _ _).2 (hi i'))

end valuation_evaluation_multiplicativity
open valuation_evaluation_multiplicativity

theorem valuation_ratio_factorization_valuation_approximation_hierarchy_3 (_h : prop_level_19) : valuation_approximation_hierarchy.valuation_ratio_factorization_valuation_approximation_hierarchy_2 := by
  intro K L _ _ _ _ _ _ Φ d S x τ a b hτ ⟨t0, i₀, j₀, hi, hj, e⟩ valuation_subalgebra_aeval bool_flag_fin4
  obtain ⟨μ, μ1, hμ⟩ := distance_is_little_o x valuation_subalgebra_aeval hi
  obtain ⟨ν, nu_nonzero_parabolic, hν⟩ := distance_is_little_o x bool_flag_fin4 hj
  have d0 : d ≠ 0 := fun c => t0 (by simp [c])
  have weight_bound_mul : ν ≠ 0 := fun c => by simp [c] at nu_nonzero_parabolic
  rw [← map_pow, ← map_mul] at e
  have e' := x.1.isEquiv_valuation_valuationSubring.eq_iff.2 e
  have one : x.1 (d τ ^ Φ.k * μ / ν) = 1 := by
    have : x.1 (d τ ^ Φ.k * μ / ν) * x.1 (ν * S.B j₀) = 1 := by
      rw [← map_mul, ← mul_assoc, div_mul_cancel₀ _ weight_bound_mul, mul_right_comm, map_mul, ← e', ← map_mul, mul_comm, μ1]
    rwa [nu_nonzero_parabolic, mul_one] at this
  refine ⟨x.ev (d τ ^ Φ.k * μ / ν), fun c => ((x.residue_map_eq_zero_iff one.le).1 c).ne one, ?_⟩
  rintro u β hu ⟨i, a0, implies_sieve_eventually⟩
  refine ⟨i, fun j => ⟨_, (implies_sieve_eventually j).2, ?_⟩⟩
  obtain ⟨r, scaled_lambda⟩ := derivation_quotient_evaluation x d0 hτ hu
  have du := (derivation_of_unit_nonzero_val d0 x hu).1
  have p1 : x.1 (d u ^ Φ.k * S.B j / S.A i * (μ * S.A i)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' (implies_sieve_eventually j).1 (hμ i).1
  have p2 : x.1 ((d τ / d u) ^ Φ.k) ≤ 1 := by rw [map_pow]; exact pow_le_one' r _
  rw [← (hν j).2, ← (hμ i).2, ← scaled_lambda, ← evaluation_power_multiplicative x r, ← x.val_X_multiplicative one.le (hν j).1, ← x.val_X_multiplicative (implies_sieve_eventually j).1 (hμ i).1,
    ← x.val_X_multiplicative p1 p2]
  congr 1
  rw [div_pow]
  field_simp

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
