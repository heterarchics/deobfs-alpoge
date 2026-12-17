module
public import Proofs.bounded_approx_exponent
public import Proofs.bounded_polynomial_existence

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

abbrev strategy_state_type (r R : ℕ) : Type :=
  Bool × Set (gowers_sphere_energy_bounds (Fin r)) × (Fin r → Fin r → Fin (R + 1)) × (Fin r → Fin r → Fin (R + 1))

abbrev strategy_config_type (s : graph_data_with_weight_condition) (R : ℕ) : Type :=
  Fin (fiber_dim_formula s.σ.g (4 * (8 * s.σ.g - 8))) × Set (s.σ.Γ × s.σ.Γ) × Set (strategy_state_type s.β.r R)

variable {s : graph_data_with_weight_condition} {R : ℕ}

def strategy_config_type.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (τ : strategy_config_type s R) (root : Fin s.β.r) : Prop :=
  ∀ f ∈ τ.2.2, tree_data_witt_verschiebung_filtration_2.admissible_growth f.2.1 Finset.univ root ∧ ∀ q ∈ f.2.1, q.2.2.1 ≠ q.2.2.2

def strategy_config_type.degree_threshold_bound (τ : strategy_config_type s R) (A : ℕ) (root : Fin s.β.r) (h : τ.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation root) : extended_structure_with_pivot s τ.2.1 τ.2.2 where
  lines f := global_covering_structure.lift_index_set_to_sum f.1.2.1
  ε f := if f.1.1 then 1 else 0
  epsilon_upper_bound_one_over_hundred f := by split_ifs <;> simp
  A := A
  pivot := τ.1
  first p := p.1.1
  second p := p.1.2
  power := s.four_sigma_squared
  power_pos := by
    have := s.σ.sigma_field_degree_at_least_eight
    unfold graph_data_with_weight_condition.four_sigma_squared
    positivity
  pivot_target_set f := f.1.2.1
  root := root
  chain_from_atTop_convergence f := (h f.1 f.2).1
  ne_of_mem f := (h f.1 f.2).2
  inr_mem_lines f v frame_derivative_formula := ⟨v, frame_derivative_formula, rfl⟩
  raise f i j := f.1.2.2.1 i j
  lower f i j := f.1.2.2.2 i j

theorem global_covering_structure.spectrum_parameters.existence_of_rooted_config_cover (hT : combined_properties_bundle_structure) {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
    {e : Fin (basis_count_formula s.σ.g d) → X.K} {C : global_covering_structure la X e} {lam : fiber_index_type s.σ.g → ℝ} {B : ℝ} {A U q : ℕ}
    (h : C.spectrum_parameters lam B R A U q) {a : Fin (fiber_dim_formula s.σ.g (4 * (8 * s.σ.g - 8)))}
    (ha : lam ⟨valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (-B)) (root : Fin s.β.r) :
    ∃ (τ : strategy_config_type s R) (hτ : τ.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation root), Nonempty (C.extended_spectrum_data (τ.degree_threshold_bound A root hτ) lam B) := by
  classical
  have hfin : ∀ l ∈ X.S, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      bounded_difference_condition (FinitePlace.mk l).1 (U : X.F) C.a (fun i j => m i j) fun i j => n i j := by
    intro l hl
    have h_bound_49 : (U : X.F) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.U_ge_two; omega)
    exact bounded_log_diff_exponent_decomposition hT _ h_bound_49 (h.small l hl).1 C.injective (h.small l hl).2
  have hinf : ∀ v : InfinitePlace X.F, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      bounded_difference_condition v.1 (U : X.F)⁻¹ C.a (fun i j => m i j) fun i j => n i j := by
    intro v
    have hU : (2 : ℝ) ≤ U := by exact_mod_cast h.U_ge_two
    have hvU : v.1 (U : X.F) = U := InfinitePlace.map_natCast v U
    have hw : v.1 (U : X.F)⁻¹ = (U : ℝ)⁻¹ := by rw [map_inv₀, hvU]
    have h_bound_49 : (U : X.F)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by have := h.U_ge_two; omega))
    refine bounded_log_diff_exponent_decomposition hT _ h_bound_49 ?_ C.injective fun i j hij => ?_
    · rw [hw]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · rw [hw, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ U))]
      exact h.cubic_growth_dominance v i j hij
  choose coeff_lift_surjective approx_construction hmf using hfin
  choose sigma_fst_is_nat_fn upper_triangular_forces_zero_column hmi using hinf
  let strategy_state_def : ∀ l, l ∈ X.S → strategy_state_type s.β.r R := fun l hl => (false, C.height_one_index_set l, coeff_lift_surjective l hl, approx_construction l hl)
  let f_strategy_state : InfinitePlace X.F → strategy_state_type s.β.r R := fun v => (true, C.infinite_place_index_set v, sigma_fst_is_nat_fn v, upper_triangular_forces_zero_column v)
  let τ : strategy_config_type s R := (a, {p | ∃ l ∉ X.S, C.pair l = p},
    {f | (∃ l, ∃ hl : l ∈ X.S, strategy_state_def l hl = f) ∨ ∃ v, f_strategy_state v = f})
  have hτ : τ.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation root := by
    rintro f (⟨l, hl, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨C.height_one_index_set_nonempty hT l root, fun q hq => hq.1⟩
    · exact ⟨C.infinite_place_index_set_nonempty hT v root, fun q hq => hq.1⟩
  refine ⟨τ, hτ, ⟨{
    U := U
    q := q
    spectrum_decomp := fun l => if hl : l ∈ X.S then .inr ⟨strategy_state_def l hl, Or.inl ⟨l, hl, rfl⟩⟩
      else .inl ⟨C.pair l, l, hl, rfl⟩
    phi_map := fun v => ⟨f_strategy_state v, Or.inr ⟨v, rfl⟩⟩
    U_ge_two := h.U_ge_two
    prime_pow_ge_two := h.prime_pow_ge_two
    pow_le := h.pow_le
    lam_bound_exp := h.lam_bound_exp
    modified_energy_functional := h.modified_energy_functional
    h_lambda_bound_3 := ha
    good := fun l hl => ⟨⟨C.pair l, l, hl, rfl⟩, by simp [hl], rfl⟩
    used := fun p => by
      obtain ⟨l, hl, hp⟩ := p.2
      exact ⟨l, hl, hp⟩
    bad_locus := fun l hl => ⟨⟨strategy_state_def l hl, Or.inl ⟨l, hl, rfl⟩⟩, by simp [hl], rfl, rfl, hmf l hl⟩
    infinite := fun v => ⟨rfl, rfl, hmi v⟩ }⟩⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
