import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation)

private lemma cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma integral_bound_scales_measure {Y : Type} {m : ℕ} (R : structure_with_polynomial_data Y m) (g g' : Y → ℝ≥0∞) (K : ℝ≥0∞)
    (hK : K ≠ ⊤) (h : ∀ x ∈ R.Ω, g x ≤ K * g' x) : R.top_val g ≤ K * R.top_val g' := by
  unfold structure_with_polynomial_data.top_val
  rw [← lintegral_const_mul' K _ hK]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => h x x.2.1

private lemma exp_decay_bound_valuation_dimension_and_covering_bounds (k : ℕ) (hk : 0 < k) (m : ℕ) (s A t u v : ℝ) (frame_derivative_formula : v = t + m * u)
    (hs0 : 0 ≤ s) (hA : 0 < A) (hs : s ≤ A * Real.exp (k * t)) :
    ENNReal.ofReal (Real.exp (-v)) ≤
      ENNReal.ofReal (A ^ (k : ℝ)⁻¹) * (ENNReal.ofReal s ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal (Real.exp u ^ m)⁻¹) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hneg : -(k : ℝ)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hk')
  rcases hs0.eq_or_lt with hs' | hs'
  · rw [← hs', ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hneg, ENNReal.top_mul, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hA _)).ne'
    · exact (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos (Real.exp_pos u) m))).ne'
  · rw [ENNReal.ofReal_rpow_of_pos hs', ← ENNReal.ofReal_mul (Real.rpow_nonneg hs'.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have nonvanishing_log_representation : Real.log s ≤ Real.log A + k * t := by
      have := Real.log_le_log hs' hs
      rwa [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have gauss_valuation_on_polynomials := mul_le_mul_of_nonneg_right nonvanishing_log_representation (inv_nonneg.2 hk'.le)
    rw [add_mul, mul_comm (k : ℝ) t, mul_assoc, mul_inv_cancel₀ hk'.ne', mul_one] at gauss_valuation_on_polynomials
    rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hs', ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add, frame_derivative_formula]
    exact Real.exp_le_exp.2 (by linarith)

private lemma exists_linear_independent_basis {Y : Type} [TopologicalSpace Y] {m : ℕ} (R : structure_with_polynomial_data Y m) (w : Y → ℝ)
    (hS : (Submodule.span ℂ (R.bounded_function_subalgebra w) : Set (Y → ℂ)) = R.bounded_function_subalgebra w)
    [Module.Finite ℂ (Submodule.span ℂ (R.bounded_function_subalgebra w))] :
    ∃ W : Fin (dim (R.bounded_function_subalgebra w)) → Y → ℂ, (∀ i, W i ∈ R.bounded_function_subalgebra w) ∧ LinearIndependent ℂ W := by
  let b := Module.finBasis ℂ (Submodule.span ℂ (R.bounded_function_subalgebra w))
  refine ⟨fun i => (b i : Y → ℂ), fun i => ?_, ?_⟩
  · have h := (b i).2
    rw [← SetLike.mem_coe, hS] at h
    exact h
  · exact b.linearIndependent.map' (Submodule.span ℂ (R.bounded_function_subalgebra w)).subtype (Submodule.ker_subtype _)

private lemma square_bound_via_shift {Y : Type} [TopologicalSpace Y] {m r : ℕ} (R : structure_with_polynomial_data Y m) (w : Y → ℝ) (W : Fin r → Y → ℂ)
    (hW : ∀ i, W i ∈ R.bounded_function_subalgebra w) : ∃ A : ℝ, 0 < A ∧ ∀ x ∈ R.Ω, max_abs_value W x ≤ A * Real.exp (w x) := by
  choose C hC using fun i => (hW i).2.2
  refine ⟨∑ i, |C i| + 1, by positivity, fun x hx => ?_⟩
  calc max_abs_value W x = ∑ i, ‖W i x‖ ^ 2 := rfl
    _ ≤ ∑ i, |C i| * Real.exp (w x) := Finset.sum_le_sum fun i _ =>
        (hC i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    _ ≤ (∑ i, |C i| + 1) * Real.exp (w x) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma pullback_preserves_membership {n r k : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (U : structure_with_polynomial_data X (n + 1)) (π : X' → X) (W : Fin r → X → ℂ) (φ ψ : X → ℝ) (A : ℝ) (hk : 0 < k) (hA : 0 < A)
    (hφ : ∀ x, φ x = ψ x + (2 * n + 4) * U.α x)
    (hW : ∀ x ∈ U.Ω, max_abs_value W x ≤ A * Real.exp (k * (ψ x + U.α x))) (F : X' → ℂ)
    (hF : F ∈ (U.pull π).degree_submodule ((U.pull π).integrand (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * (n + 1) + 1))) :
    F ∈ (U.pull π).submatrix_adjugate_row (φ ∘ π) := by
  obtain ⟨h_f_prop, hF0, h_measurable_2⟩ := hF
  refine ⟨h_f_prop, hF0, lt_of_le_of_lt (integral_bound_scales_measure _ _ _ (ENNReal.ofReal (A ^ (k : ℝ)⁻¹))
    ENNReal.ofReal_ne_top ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_measurable_2)⟩
  intro x hx
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le)
  show ENNReal.ofReal (Real.exp (-φ (π x))) ≤ _
  have h_exp_eq_one_plus : 1 + squared_norm_sum_main_multivariable_approximation (U.p (π x)) = Real.exp (U.α (π x)) :=
    (Real.exp_log (add_pos_of_pos_of_nonneg one_pos (cone_squared_norm_nonnegativity _))).symm
  have h := exp_decay_bound_valuation_dimension_and_covering_bounds k hk (2 * (n + 1) + 1) (max_abs_value W (π x)) A (ψ (π x) + U.α (π x)) (U.α (π x))
    (φ (π x)) (by rw [hφ]; push_cast; ring) (cone_squared_norm_nonnegativity _) hA (hW _ hx)
  rw [← h_exp_eq_one_plus] at h
  exact h

theorem cone_circle_average_bound_valuation_dimension_and_covering_bounds : finite_place_valuation_bounds := by
  intro l valuation_dim_covering_bounds diamond n d X X' _ _ U π φ hU hπ hφ
  have has_good_limit_14 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α := Submodule.subset_span (l.weakly_differentiable_of_norm_bounded (n + 1) X U hU).2.2.2.2.2.2.1
  obtain ⟨ψ, eventually_eq_at_zero, hψφ⟩ : ∃ ψ : X → ℝ, ψ = φ - (2 * n + 4 : ℝ) • U.α ∧
      ∀ x, φ x = ψ x + (2 * n + 4) * U.α x :=
    ⟨_, rfl, fun x => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  rw [← eventually_eq_at_zero]
  have hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ := eventually_eq_at_zero ▸ Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ has_good_limit_14)
  obtain ⟨pullback_pos_def_instance, -, -, -, -, h_pullback_cover, -⟩ := l.cover (n + 1) X X' U π d hU hπ
  have : Module.Finite ℂ (Submodule.span ℂ ((U.pull π).submatrix_adjugate_row (φ ∘ π))) :=
    ((l.chart_growth_finiteness (n + 1) X' (U.pull π) pullback_pos_def_instance).2 _ (h_pullback_cover φ hφ)).1
  have key : ∀ c, c < U.atom_2 ψ → (d : ℝ) * c ≤ (n + 1).factorial * dim ((U.pull π).submatrix_adjugate_row (φ ∘ π)) := by
    intro c hc
    obtain ⟨k, orthogonality_condition, from_membership⟩ :=
      (((valuation_dim_covering_bounds n X U ψ c hU hψ).2 hc 1 one_pos).and_eventually (eventually_ge_atTop 1)).exists
    have hk : 0 < k := from_membership
    have main_approximation_existence_e7_padic_matrix_and_dense_action : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ has_good_limit_14))
    have : Module.Finite ℂ (Submodule.span ℂ (U.bounded_function_subalgebra ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) :=
      ((l.chart_growth_finiteness (n + 1) X U hU).2 _ main_approximation_existence_e7_padic_matrix_and_dense_action).2.1
    obtain ⟨W, prod_pow_in_set, indep_composed⟩ := exists_linear_independent_basis U ((k : ℝ) • (ψ + (1 : ℝ) • U.α))
      ((l.mass (n + 1) X U hU).2.2.1 _)
    have h_lin_indep_19 : LinearIndependent ℂ fun i => U.Ω.indicator (W i) := by
      have h : (fun i => U.Ω.indicator (W i)) = W := by
        funext i x
        by_cases hx : x ∈ U.Ω
        · exact Set.indicator_of_mem hx _
        · rw [Set.indicator_of_notMem hx, (prod_pow_in_set i).2.1 x hx]
      rw [h]
      exact indep_composed
    obtain ⟨s, F, hds, h_f_exists, h_weight_le⟩ :=
      diamond (n + 1) k _ d X X' U π W hU hπ hk (fun i => (prod_pow_in_set i).1) h_lin_indep_19
    obtain ⟨A, hA, h_prod_bound_3⟩ := square_bound_via_shift U ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) W prod_pow_in_set
    have h_quotient_bound_2 : ∀ x ∈ U.Ω, max_abs_value W x ≤ A * Real.exp (k * (ψ x + U.α x)) := fun x hx => by
      have h := h_prod_bound_3 x hx
      simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul] using h
    have h_adjoin_2 : ∀ j, F j ∈ (U.pull π).submatrix_adjugate_row (φ ∘ π) := fun j =>
      pullback_preserves_membership U π W φ ψ A hk hA hψφ h_quotient_bound_2 (F j) (h_weight_le j)
    have h_pow : s ≤ dim ((U.pull π).submatrix_adjugate_row (φ ∘ π)) := by
      have h1 := finrank_span_eq_card h_f_exists
      rw [Fintype.card_fin] at h1
      rw [← h1]
      exact Submodule.finrank_mono (Submodule.span_mono (range_subset_iff.2 h_adjoin_2))
    have h_k_pos : (0 : ℝ) < (k : ℝ) ^ (n + 1) := by positivity
    have h1 : (d : ℝ) * dim (U.bounded_function_subalgebra ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) ≤ (k : ℝ) ^ (n + 1) * s := by
      exact_mod_cast hds
    have h2 : (s : ℝ) ≤ dim ((U.pull π).submatrix_adjugate_row (φ ∘ π)) := by exact_mod_cast h_pow
    have h3 : c * (k : ℝ) ^ (n + 1) ≤
        (n + 1).factorial * (dim (U.bounded_function_subalgebra ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ) := by exact_mod_cast orthogonality_condition
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have rational_in_zmultiples_implies_zero : (0 : ℝ) ≤ (n + 1).factorial := Nat.cast_nonneg _
    refine le_of_mul_le_mul_right ?_ h_k_pos
    calc (d : ℝ) * c * (k : ℝ) ^ (n + 1) = d * (c * (k : ℝ) ^ (n + 1)) := by ring
      _ ≤ d * ((n + 1).factorial * (dim (U.bounded_function_subalgebra ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 moller_character_formula
      _ = (n + 1).factorial * (d * dim (U.bounded_function_subalgebra ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) := by ring
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * s) := mul_le_mul_of_nonneg_left h1 rational_in_zmultiples_implies_zero
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * dim ((U.pull π).submatrix_adjugate_row (φ ∘ π))) := by gcongr
      _ = (n + 1).factorial * dim ((U.pull π).submatrix_adjugate_row (φ ∘ π)) * (k : ℝ) ^ (n + 1) := by ring
  by_contra hlt
  push Not at hlt
  have hd : (0 : ℝ) < d := by
    rcases (Nat.cast_nonneg (α := ℝ) d).eq_or_lt with h | h
    · rw [← h, zero_mul] at hlt
      exact absurd hlt (not_lt.2 (by positivity))
    · exact h
  have hq : ((n + 1).factorial * (dim ((U.pull π).submatrix_adjugate_row (φ ∘ π)) : ℝ)) / d < U.atom_2 ψ :=
    (div_lt_iff₀ hd).2 (by linarith)
  obtain ⟨c, hc1, norm_inv_two_complex_le_one⟩ := exists_between hq
  have h1 := (div_lt_iff₀ hd).1 hc1
  have h2 := key c norm_inv_two_complex_le_one
  linarith

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
