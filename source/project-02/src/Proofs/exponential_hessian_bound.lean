module
public import Proofs.fiberwise_height_bounds
public import Proofs.place_sum_finite_fibers
public import Proofs.height_power_approximation
public import Proofs.global_section_diagonalizer
public import Proofs.place_value_bounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

theorem auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.lower_bound_on_X_size (h_intro_var_48 : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) {V : reduced_family_structure hT s d Ω}
    {pivot : Fin (fiber_dim_formula s.σ.g 4)} {A : ℕ} {c δ : ℝ} (hδ : 0 < δ) {Λ : Set (configuration_data s)}
    (h : ∀ o, auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c δ o) (hΛ : ∀ o, (h o).pair_from_finset = Λ) :
    ∃ ρ > (0 : ℝ), ∀ o, ¬(V.X o).size ≤ ρ * V.J o := by
  obtain ⟨D, hD⟩ := auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.exists_diagonalizer_with_conditions hs h hΛ
  obtain ⟨c', h_ratio_bound_7, hc'⟩ := auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.infinite_place_exp_bound_linear_recurrence_and_polynomial_bounds s c
  obtain ⟨ρ₀, h_q_pow_le_rho, hρ⟩ := cell_solution_data.bounded_height_fiberwise_phi h_intro_var_48 (fun o => (V.X o).finrank_eq) V.lam_ge_1
    (configuration_data.degree_threshold_bound Λ A pivot) D (fun o => (hD o).1) (div_pos hδ (by norm_num : (0 : ℝ) < 8))
  refine ⟨min ρ₀ (ρ₀ / c'), lt_min h_q_pow_le_rho (div_pos h_q_pow_le_rho h_ratio_bound_7), fun o hsize => ?_⟩
  have left_kernel_of_one_minus_eps := V.lam_ge_1 o
  have h_phi_in_intermediate_field : ∀ l, (h o).spectrum_to_set l ∈ Λ := fun l => hΛ o ▸ Or.inl ⟨l, rfl⟩
  have h_mem_iff_mul_eq_zero : ∀ v, (h o).place_to_set v ∈ Λ := fun v => hΛ o ▸ Or.inr ⟨v, rfl⟩
  have size_bound : (V.X o).size ≤ ρ₀ * V.J o :=
    hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have h_extra_bound_7 : c' * (V.X o).size ≤ ρ₀ * V.J o := by
    have := hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ h_ratio_bound_7] at this
    linarith
  have hlt := hρ o (fun v => ⟨_, h_mem_iff_mul_eq_zero v⟩) (fun w => ⟨_, h_phi_in_intermediate_field w.maximalIdeal⟩)
    ((geometric_setup_linear_recurrence_and_polynomial_bounds.degree_le_size _).trans size_bound)
    (fun w z hz => by
      have := ((hD o).2.fiber_finite_v2 (h_phi_in_intermediate_field w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => ((hc' (hD o).2 (h_mem_iff_mul_eq_zero v)).1 z hz).trans (Real.exp_le_exp.2 h_extra_bound_7))
  have hU := (h o).u_pos_2
  have hq := (h o).q_pos
  rw [place_sum_log_formula hU (r := (((h o).U * (h o).q : ℕ) : ℚ)⁻¹) (by positivity)
    (fun w => ((hD o).2.fiber_finite_v2 (h_phi_in_intermediate_field w.maximalIdeal)).2)
    (fun v => (hc' (hD o).2 (h_mem_iff_mul_eq_zero v)).2)] at hlt
  have nonvanishing_log_representation : Real.log (((((h o).U * (h o).q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) + Real.log (h o).U = -Real.log (h o).q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [nonvanishing_log_representation] at hlt
  have hd : (1 : ℝ) ≤ finrank ℚ (V.X o).F := by exact_mod_cast Module.finrank_pos
  have hq' := (h o).log_q_lower_bound
  have hlq : 0 ≤ Real.log (h o).q := le_trans (by positivity) hq'
  nlinarith [mul_le_mul_of_nonneg_right hd hlq]

private def auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.restrict_embedding_to_smaller_subalgebra {V : reduced_family_structure hT s d Ω} {pivot : Fin (fiber_dim_formula s.σ.g 4)} {A : ℕ}
    {c δ : ℝ} {p : Ω → Prop} {o : Subtype p} (h : auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pivot A c δ o.1) :
    auxiliary_data_structure_linear_recurrence_and_polynomial_bounds (V.reindex_T Subtype.val) pivot A c δ o where
  q := h.q
  U := h.U
  t := h.t
  spectrum_to_set := h.spectrum_to_set
  place_to_set := h.place_to_set
  q_pos := h.q_pos
  u_pos_2 := h.u_pos_2
  single_one_ne_zero := h.single_one_ne_zero
  log_denominator_bound := h.log_denominator_bound
  log_numerator_bound_linear_recurrence_and_polynomial_bounds := h.log_numerator_bound_linear_recurrence_and_polynomial_bounds
  h_height_bound_31 := h.h_height_bound_31
  log_q_lower_bound := h.log_q_lower_bound
  z24_over_m12D2k_bound := h.z24_over_m12D2k_bound
  finite_place_cond := h.finite_place_cond
  infinite_place_cond := h.infinite_place_cond

theorem reduced_family_structure.lam_exponential_bound (h_intro_var_48 : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds) (V : reduced_family_structure hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (δ * V.J o) := by
  classical
  obtain ⟨A, c, -, hch⟩ := V.exists_nonempty_lam_bound hδ
  obtain ⟨ρ, hρ, hP⟩ := uniform_radius_finite_fibers (S := Fin (fiber_dim_formula s.σ.g 4) × Set (configuration_data s)) id
    (P := fun ρ pl => ∀ o : {o : Ω // ∃ h : auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pl.1 A c δ o, h.pair_from_finset = pl.2},
      ¬(V.X o.1).size ≤ ρ * V.J o.1)
    (fun ρ ρ' pl _ rho_le_rho_prime hP o hle => hP o
      (hle.trans (mul_le_mul_of_nonneg_right rho_le_rho_prime (by linarith [V.lam_ge_1 o.1]))))
    (fun pl => by
      obtain ⟨ρ, hρ, hP⟩ := auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.lower_bound_on_X_size h_intro_var_48 hs (V := V.reindex_T Subtype.val) hδ
        (Λ := pl.2)
        (fun (o : {o : Ω // ∃ h : auxiliary_data_structure_linear_recurrence_and_polynomial_bounds V pl.1 A c δ o, h.pair_from_finset = pl.2}) =>
          auxiliary_data_structure_linear_recurrence_and_polynomial_bounds.restrict_embedding_to_smaller_subalgebra (Classical.choose o.2))
        (fun o => Classical.choose_spec o.2)
      exact ⟨ρ, hρ, fun conditional_index intertwining_structured_decomposition_partition_3 => by obtain rfl : conditional_index = pl := intertwining_structured_decomposition_partition_3; exact hP⟩)
  refine ⟨ρ, hρ, fun o hsize a => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ := Finite.exists_max fun b => V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, b⟩
  obtain ⟨hc⟩ := hch o pivot hmax (hlt.le.trans (hmax a))
  exact hP (pivot, hc.pair_from_finset) ⟨o, hc, rfl⟩ hsize

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
