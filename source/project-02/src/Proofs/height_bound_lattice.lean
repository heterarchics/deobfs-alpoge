module
public import Proofs.exponential_hessian_bound
public import Proofs.exponential_decay_bound
public import Proofs.monotone_bound_tower_ext
public import Proofs.weight_index_construction
import Proofs.conductor_discriminant_bound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type}

private theorem reduced_basis_structure.monotone_in_Q_in_lattice_condition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : reduced_basis_structure E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v t, 0 ≤ N v t) :
    reduced_basis_structure E Λ N Q' f lam := by
  obtain ⟨N₀, hN₀, prod_monic, hc⟩ := h.index
  exact
    { linearIndependent := h.linearIndependent
      span_eq := h.span_eq
      mem := h.mem
      index := ⟨N₀, hN₀, prod_monic.trans hQ, hc⟩
      norm_le := h.norm_le
      coordinate_norm_upper_bound := fun v c a => (h.coordinate_norm_upper_bound v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _)) }

theorem reduced_family_structure.bounded_lam_implies_bounded_height (V : reduced_family_structure hT s d Ω) (o : Ω) {B : ℝ} (hB : 0 ≤ B)
    (hQ : V.lift_scale_factor * ((discr (V.X o).F).natAbs : ℝ) ^ V.lift_scale_factor ≤ Real.exp B)
    (h : ∀ a, V.lam o ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩ ≤ Real.exp B)
    (h' : ∀ a, Real.exp (-B) ≤ V.lam o ⟨valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le, a⟩) : (V.X o).integrality_condition_matrix_quadratic_forms_3 B := by
  set C := V.C o
  have hN : ∀ k v t, 0 ≤ (C.build_covering_data hT).norm s.local_height_error_bound k v t := fun _ _ _ => frame_indexing_data.norm_nonneg_schneider_lakserman_estimate _
  have h4 := (V.reduced o (valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le)).monotone_in_Q_in_lattice_condition hQ (hN _)
  have z_sub_x_ne_zero := (V.reduced o (valuation_subring_structure.pivot_count_bound s.σ.g s.σ.two_le)).monotone_in_Q_in_lattice_condition hQ (hN _)
  refine ⟨_, _, _, _, _, _, _, _, _, h4, z_sub_x_ne_zero, fun l hl => ?_, fun t ht => ?_, fun v t _ => hN _ v t,
    fun v t ht => ?_, h, h'⟩
  · have hb := global_covering_structure.coordinate_evaluation_identity C (V.admissible o) hl hT 4
    refine ⟨fun t ht => hb ▸ frame_indexing_data.mem_spectrum_iff_forall_levels.1 ht l, fun t ht => ?_⟩
    rw [← hb] at ht
    exact frame_indexing_data.avoid_prime_in_span_module h4.span_eq h4.mem ht
  · exact frame_indexing_data.product_mem_spectrum_mul_level ht (valuation_submodule_finprod fun i => frame_indexing_data.mem_spectrum_implies_mem_E (ht i))
  · calc _ ≤ ∏ i, (C.build_covering_data hT).norm s.local_height_error_bound 4 v (t i) := frame_indexing_data.norm_prod_inequality t
      _ ≤ _ := le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hN _ v _) (Real.one_le_exp hB)

theorem admissible_family_structure.size_bound_implies_height_bound (h_intro_var_48 : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) (hT : combined_properties_bundle_structure) (hs : s.admissible_data_condition_linear_recurrence_and_polynomial_bounds)
    (V : admissible_family_structure s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).integrality_condition_matrix_quadratic_forms_3 (δ * V.J o) := by
  obtain ⟨W, rfl⟩ := V.tower_extension_exists hT
  obtain ⟨ρ₁, h_psi_prop_5, h₁⟩ := W.lam_exponential_bound h_intro_var_48 hs hδ
  obtain ⟨ρ₂, rho_two_exists, h₂⟩ := W.exponential_decay_bound_linear_recurrence_and_polynomial_bounds h_intro_var_48 hs hδ
  set L : ℝ := (W.lift_scale_factor : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have nonvanishing_log_representation : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  set h_rho_result_2 := δ / (L + Real.log (L + 1) + 1)
  have h_pos : 0 < h_rho_result_2 := div_pos hδ (by positivity)
  have h_log_bound_24 : h_rho_result_2 * (L + Real.log (L + 1)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min ρ₁ (min ρ₂ h_rho_result_2), lt_min h_psi_prop_5 (lt_min rho_two_exists h_pos), fun o ho => ?_⟩
  have left_kernel_of_one_minus_eps := W.lam_ge_1 o
  have hs₁ := ho.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hs₂ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  have hs₃ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
  have hsize := (W.X o).size_L_at_least_one
  have hD : 1 + Real.log |(discr (W.X o).F : ℝ)| ≤ (W.X o).size := conductor_lower_bound_discriminant _
  have hpos : (0 : ℝ) < ((discr (W.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (W.X o).F)
  have h_log_nonneg_14 : Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ h_rho_result_2 * W.J o := by
    rw [Nat.cast_natAbs]
    push_cast
    linarith
  refine W.bounded_lam_implies_bounded_height o (by positivity) ?_ (h₁ o hs₁) (h₂ o hs₂)
  calc L * ((discr (W.X o).F).natAbs : ℝ) ^ W.lift_scale_factor
      ≤ Real.exp (Real.log (L + 1)) * Real.exp (L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := by
        rw [Real.exp_log (by linarith), ← Real.log_rpow hpos, Real.exp_log (by positivity), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp (Real.log (L + 1) + L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (δ * W.J o) := by
        apply Real.exp_le_exp.2
        have h1 : Real.log (L + 1) ≤ Real.log (L + 1) * (h_rho_result_2 * W.J o) :=
          le_mul_of_one_le_right nonvanishing_log_representation (by linarith)
        have h2 : L * Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ L * (h_rho_result_2 * W.J o) :=
          mul_le_mul_of_nonneg_left h_log_nonneg_14 hL
        nlinarith

theorem opaque_main_result_4 (h_intro_var_48 : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) (hT : combined_properties_bundle_structure) : filtration_height_bounds := by
  intro g d hg δ hδ
  refine ⟨degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g, ?_⟩
  by_contra H
  have H' : ∀ n : ℕ, ∃ X : geometric_setup_linear_recurrence_and_polynomial_bounds g d, X.coprime_to_exceptional_primes (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g) ∧ ∃ (J : ℝ) (e : Fin (basis_count_formula g d) → X.K),
      X.generating_condition_with_local J e ∧ X.size ≤ 1 / ((n : ℝ) + 1) * J ∧ ¬X.integrality_condition_matrix_quadratic_forms_3 (δ * J) := by
    intro n
    by_contra hn
    push Not at hn
    exact H ⟨1 / ((n : ℝ) + 1), by positivity, fun X hX J e he hs => hn X hX J e he hs⟩
  choose X hX J e he hs hnb using H'
  have hJ₀ : ∀ n, 0 ≤ J n := fun n =>
    (mul_nonneg_iff_of_pos_left (by positivity)).1 (zero_le_one.trans ((X n).size_L_at_least_one.trans (hs n)))
  have left_kernel_of_one_minus_eps : ∀ n, (X n).size ≤ J n := fun n =>
    (hs n).trans (mul_le_of_le_one_left (hJ₀ n) (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity)))
  obtain ⟨ρ, hρ, hb⟩ := uniform_size_to_vanishing_transfer hg
    (fun _ _ hs' _ V => admissible_family_structure.size_bound_implies_height_bound h_intro_var_48 hT hs' V hδ) X J e hX left_kernel_of_one_minus_eps he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  exact hnb n (hb n ((hs n).trans (mul_le_mul_of_nonneg_right hn.le (hJ₀ n))))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
