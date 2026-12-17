module

public import Proofs.fiber_count_torsion

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ}
  {s : zeta_measure_structure Nat_index_type ρ κ}

theorem good_parameters_structure_coupling_entropy_bounds.lower_bound_coupling_entropy_bounds [Nonempty ρ] {φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} {j n : ℕ} {L K : ℝ}
    {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}
    (h : good_parameters_structure_coupling_entropy_bounds φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ cardinality_weighted_objective φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ error_term_definition φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := existence_of_partition h.ne
  have hβ := (hπ.nonnegativity_of_normalized_coupling h.pos h.ne).stochastic_matrix_weighted_sum_bound s.β
  simp only [hπ.normalized_coupling_column_sum_equals_tau_div_n] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ error_term_definition φ s I j L n τ + ∑ i, tau_at_kappa τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

theorem upper_bound_log (hs : s.is_basis_x (modular_action_structure I E)) :
    ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → coeff_sum_abbreviation s I E j n τ ≠ 0 → valid_coupling s.v τ π →
    error_term_definition (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - row_marginal_entropy (normalize_coupling π n)) := by
  classical
  obtain ⟨K, hK⟩ := flat_function_upper_bound hs
  refine ⟨K, fun F j n L τ π hj hL hn h hπ => ?_⟩
  rw [error_term_definition, entropy_val_simp, hπ.entropy_of_normalized_coupling, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.2 hn)]
  linarith [hK F j n L τ hj hL hn h]

theorem limit_matrix_convergence [Nonempty ρ] (F : Flat) (hs : s.is_basis_x (modular_action_structure I E))
    (Φ : ℕ × ℕ → height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E))
    (hΦ : ∀ p {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (mk_problem_instance T (test_vector E p.2 p.1)))
    (J : functional_on_states_type Nat_index_type)
    (left_kernel_of_one_minus_eps : ∀ β, Tendsto (fun p => cardinality_weighted_objective (Φ p) (s.replace_coefficients_basis_system_property_preservation β) I p.2 p.1) ultrafilter_on_pairs (𝓝 (J (s.replace_coefficients_basis_system_property_preservation β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → bool_or_finset_sum E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in ultrafilter_on_pairs, good_parameters_structure_coupling_entropy_bounds (Φ p) s I p.2 p.1 (n p) (τ p) ∧ valid_coupling s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, doubly_stochastic_support s.v (fun i => ∑ r, w r i) w ∧ convexity_wrt_functional J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (entropy_like_sum s.v (normalize_coupling (π p) (n p)) -
        row_marginal_entropy (normalize_coupling (π p) (n p)))) ultrafilter_on_pairs
        (𝓝 (entropy_like_sum s.v w)) := by
  classical
  obtain ⟨K, hK⟩ := upper_bound_log hs
  have hs0 : Tendsto (fun p => cardinality_weighted_objective (Φ p) s I p.2 p.1) ultrafilter_on_pairs (𝓝 (J s)) := left_kernel_of_one_minus_eps s.β
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ p in ultrafilter_on_pairs, sub_probability_distribution s.v (normalize_coupling (π p) (n p)) ∧ (p.1 : ℝ) *
      (Real.log (Fintype.card ρ) - row_marginal_entropy (normalize_coupling (π p) (n p))) ≤
        K + |1 - J s| + ∑ i, |s.β i| + 1 := by
    filter_upwards [h, filter_le_2 (filter_eventually_first_ge_two_and_second_ge_I (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ h_not_le
    have h1 := ht.lower_bound_coupling_entropy_bounds (K := |1 - J s|) (by linarith) (by linarith [le_abs_self (1 - J s)])
    rw [abs_abs] at h1
    exact ⟨hπ.nonnegativity_of_normalized_coupling ht.pos ht.ne, by linarith [h1.trans (le_trans (by
      unfold error_term_definition; gcongr; exact hΦ p _ (integral_of_transformed _ (polynomial_integrable_indexed_norm_entropy_fiber s p.2) _ _) ht.ne)
      (hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ))]⟩
  obtain ⟨w, hw, hcol, height_bound_4⟩ := ultrafilter_limit_entropy_convergence ultrafilter_on_pairs (fst_tendsto_atTop.mono_left filter_le_2) homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨w, hw, fun β => ?_, height_bound_4⟩
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    (const_div_fst_tendsto_zero (Fintype.card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (left_kernel_of_one_minus_eps β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp only [hπ.normalized_coupling_column_sum_equals_tau_div_n, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith [count_lower_bound_with_beta (Φ p) s p.1 ht.pos ht.ne β, ht.top, mul_one_div (Fintype.card ρ : ℝ) p.1]

theorem existence_of_approximation_bound_coupling_entropy_bounds [Nonempty ρ] (C : minimal_flat_with_liouville_property) (hs : s.is_basis_x (modular_action_structure I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L →
      -K₀ ≤ cardinality_weighted_objective (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)) s I j L →
      ∃ n τ π, good_parameters_structure_coupling_entropy_bounds (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)) s I j L n τ ∧ valid_coupling s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j) → ℚ,
            (ψ ℓ).val T = cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ (Flat.eval_subst_valuation (test_vector E j L)) T (test_vector E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (cardinality_weighted_objective (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)) s I j L -
            cardinality_weighted_objective (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (entropy_like_sum s.v (normalize_coupling π n) - row_marginal_entropy (normalize_coupling π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := main_theorem_with_prime_sum_bound C hs
  refine ⟨1 + K * (|K₀| + ∑ i, |s.β i| + 2), fun j L hj hL h0 => ?_⟩
  obtain ⟨n, τ, ht, nonvanishing_log_representation⟩ := existence_of_good_parameters_coupling_entropy_bounds (L := L) (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)) hs hj
    (by linarith) K
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 ht.pos
  have hD := ht.lower_bound_coupling_entropy_bounds (by linarith) h0
  rw [error_term_definition, entropy_val_simp, le_sub_iff_add_le, le_div_iff₀ hn] at hD
  obtain ⟨π, hsupp, height_bound_bilinear, hcol, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  have hπ : valid_coupling s.v τ π := ⟨hsupp, height_bound_bilinear, hcol⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  specialize hd P hP
  rw [← hπ.entropy_of_normalized_coupling] at hd
  change _ ≤ n * (entropy_like_sum s.v (normalize_coupling π n) - row_marginal_entropy (normalize_coupling π n)) + _ + _ at hd
  have hper : ∀ ℓ ∈ P, Real.log ℓ * (cardinality_weighted_objective (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)) s I j L -
      cardinality_weighted_objective (ψ ℓ) s I j L) ≤
      Fintype.card ρ / n * (Real.log ℓ * (C.F.val (mk_problem_instance (coeff_sum_abbreviation s I E j n τ) (test_vector E j L)) -
        cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ (Flat.eval_subst_valuation (test_vector E j L)) (coeff_sum_abbreviation s I E j n τ) (test_vector E j L))) +
        Fintype.card ρ / L * Real.log ℓ := by
    intro ℓ hℓ
    have h1 : _ ≤ cardinality_weighted_objective (ψ ℓ) s I j L := count_lower_bound_with_beta (ψ ℓ) s L ht.pos ht.ne s.β
    calc _ ≤ Real.log ℓ * (Fintype.card ρ *
          (error_term_definition (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_3 (test_vector E j L)) s I j L n τ -
          error_term_definition (ψ ℓ) s I j L n τ + 1 / L)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.top]) (Real.log_natCast_nonneg ℓ)
      _ = _ := by simp only [error_term_definition, entropy_val_simp, hψ ℓ hℓ]; ring
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  calc _ ≤ _ := hsum
    _ ≤ Fintype.card ρ / n * (n * (entropy_like_sum s.v (normalize_coupling π n) - row_marginal_entropy (normalize_coupling π n)) + n / L +
          K * (n * (|K₀| + ∑ i, |s.β i| + 1) + n) / L) +
          Fintype.card ρ / L * ∑ ℓ ∈ P, Real.log ℓ := by
      gcongr; linarith
    _ = _ := by field_simp; ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
