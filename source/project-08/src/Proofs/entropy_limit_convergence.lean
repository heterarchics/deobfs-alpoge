module

public import Proofs.entropy_integral_filter

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {s : zeta_function_structure Nat_index_type ρ κ}

theorem good_configuration_coupling_entropy_bounds.lower_bound_on_quantity [Nonempty ρ] {φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} {j n : ℕ} {L K : ℝ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}
    (h : good_configuration_coupling_entropy_bounds φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ entropy_like_expression_def φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ error_term_definition φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := existence_of_coupling h.ne
  have h1 := (hπ.normalized_coupling_is_stochastic h.pos h.ne).column_weighted_sum_bound s.β
  simp only [hπ.col_sum_normalized_coupling] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (error_term_definition φ s I j L n τ + ∑ i, tau_at_kappa τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem uniform_upper_bound_exists (hs : s.valid_basis_conditions (modular_action_structure I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → coeff_sum_abbreviation s I E j n τ ≠ 0 → valid_coupling s.v τ π →
    error_term_definition (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - row_marginal_entropy (normalize_coupling π n)) := by
  classical
  obtain ⟨K, hK⟩ := flat_val_bound_by_entropy hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [error_term_definition, hπ.entropy_of_normalized_coupling, sub_le_iff_le_add, div_le_iff₀' hn', entropy_val_simp]
  linarith [hK F j n L τ hj hL hn h0]

theorem prime_decomposition_existence [Nonempty ρ] (F : Flat) (hs : s.valid_basis_conditions (modular_action_structure I E)) (Φ : ℕ × ℕ → valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E))
    (hΦ : ∀ p {X : bool_or_finset_sum E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T (test_vector E p.2 p.1)))
    (J : functional_on_states_type Nat_index_type)
    (left_kernel_of_one_minus_eps : ∀ β, Tendsto (fun p => entropy_like_expression_def (Φ p) (s.replace_coefficients_basis_system_property_preservation β) I p.2 p.1) ultrafilter_on_pairs (𝓝 (J (s.replace_coefficients_basis_system_property_preservation β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → bool_or_finset_sum E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in ultrafilter_on_pairs, good_configuration_coupling_entropy_bounds (Φ p) s I p.2 p.1 (n p) (τ p) ∧ valid_coupling s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, doubly_stochastic_support s.v (fun i => ∑ r, w r i) w ∧ convexity_wrt_functional J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (entropy_like_sum s.v (normalize_coupling (π p) (n p)) - row_marginal_entropy (normalize_coupling (π p) (n p)))) ultrafilter_on_pairs
        (𝓝 (entropy_like_sum s.v w)) := by
  obtain ⟨K, hK⟩ := uniform_upper_bound_exists hs
  have hJs : Tendsto (fun p => entropy_like_expression_def (Φ p) s I p.2 p.1) ultrafilter_on_pairs (𝓝 (J s)) := left_kernel_of_one_minus_eps s.β
  obtain ⟨w, hw, hcol, height_bound_2⟩ := ultrafilter_limit_matrix_and_entropy (v := s.v) ultrafilter_on_pairs (π := fun p => normalize_coupling (π p) (n p))
    (filter_first_component_tendsto_atTop.mono_left filter_le_x) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, filter_le_x (filter_eventually_first_ge_two_and_second_ge_I (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ ideal_restriction_norm_bound
      refine ⟨hπ.normalized_coupling_is_stochastic ht.pos ht.ne, ?_⟩
      have h1 := ht.lower_bound_on_quantity (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : error_term_definition (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          error_term_definition (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (integral_preserved_under_construction_coupling_entropy_bounds _ (integral_indexed_norm_entropy_fiber s p.2) (n p) (τ p)) ht.ne
        simp only [error_term_definition, entropy_val_simp]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, height_bound_2⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((constant_over_first_tendsto_zero 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (left_kernel_of_one_minus_eps β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := upper_bound_via_weighted_sum (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.col_sum_normalized_coupling, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem prime_sum_inequality_bound [Nonempty ρ] (C : minimal_flat_with_liouville_property) (hs : s.valid_basis_conditions (modular_action_structure I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ entropy_like_expression_def (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E j L)) s I j L →
      ∃ n τ π, good_configuration_coupling_entropy_bounds (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E j L)) s I j L n τ ∧ valid_coupling s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j) → ℚ,
            (ψ ℓ).val T = cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ (Flat.eval_subst_valuation (test_vector E j L)) T (test_vector E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (entropy_like_expression_def (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E j L)) s I j L - entropy_like_expression_def (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (entropy_like_sum s.v (normalize_coupling π n) - row_marginal_entropy (normalize_coupling π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := existence_of_transport_plan C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL ideal_restriction_norm_bound => ?_⟩
  have l_pos : 0 < L := by linarith
  obtain ⟨n, τ, ht, nonvanishing_log_representation⟩ := existence_of_good_configuration_coupling_entropy_bounds (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E j L)) hs hj l_pos K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have valuation_bound_estimate_discriminant_solution_decomposition := ht.lower_bound_on_quantity (by linarith) ideal_restriction_norm_bound
  rw [error_term_definition, le_sub_iff_add_le, le_div_iff₀' hn, entropy_val_simp] at valuation_bound_estimate_discriminant_solution_decomposition
  obtain ⟨π, h1, h2, h3, h_ih_result_3⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : valid_coupling s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := coeff_sum_abbreviation s I E j n τ
  have house_one_le_one_house_function_and_theta_polynomials (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      entropy_like_expression_def (entropy_structure_instance C.F.tovaluation_class_entropy_decomposition_determinant_2 (test_vector E j L)) s I j L - entropy_like_expression_def (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (mk_valuation_data_entropy_decomposition_determinant x (test_vector E j L)) -
          cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ (Flat.eval_subst_valuation (test_vector E j L)) x (test_vector E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ entropy_like_expression_def (ψ ℓ) s I j L := upper_bound_via_weighted_sum (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [error_term_definition, entropy_val_simp, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((h_ih_result_3 P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right nonvanishing_log_representation _) _)
    (c := n * (entropy_like_sum s.v (normalize_coupling π n) - row_marginal_entropy (normalize_coupling π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.entropy_of_normalized_coupling]
      simp only [entropy_like_sum, normalize_coupling]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (house_one_le_one_house_function_and_theta_polynomials ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.coupling_entropy_bounds
