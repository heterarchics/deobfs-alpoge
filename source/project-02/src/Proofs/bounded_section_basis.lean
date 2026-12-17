module
public import Proofs.homogeneous_poly_substitution
public import Proofs.monic_truncation_bivariate_kernel
public import Proofs.bivariate_poly_expansion

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

variable {g d : ℕ} {Ω : Type} {X : Ω → geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : Ω → ℝ} {e : ∀ o, Fin (basis_count_formula g d) → (X o).K} {c : ℕ}
  {la la' : Fin 3 → Fin (basis_count_formula g d) → Fin (c + 1)}

variable (X J e la) in
structure bounded_section_structure (k : ℕ) (s : ∀ o, (X o).K) : Prop where
  mem : ∀ o, s o ∈ (X o).core_K_indexed k
  bounded : (fun o => s o / dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ k) ∈
    localized_ring_of_ratios (fun o => (X o).F) J (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la))
      fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)

variable (hg : 2 ≤ g) (he : ∀ o, (X o).bounded_generation_structure (J o) (e o))
include hg he

theorem bounded_section_structure.bounded_section_degree_bound (h : ∀ o, ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G)
    {G' : (bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (X o).F) J)[X][Y]}
    (h' : ∀ o, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la' (G'.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)))) {k : ℕ} (hk : 0 < k)
    {s : ∀ o, (X o).K} (hs : bounded_section_structure X J e la k s) :
    ∃ N : (bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (X o).F) J)[X][Y], N.degree < (8 * g - 8 : ℕ) ∧
      poly_degree_le (k * (8 * g - 8) ^ 2) N ∧ ∀ o, (X o).auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la'))
        (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la')) (G'.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))) k (s o)
        (N.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))) := by
  obtain ⟨rank_bound_condition_rank_bound_group_action, -, -, approx_comap_prop⟩ := existence_monic_polynomial_family hg he h
  have hG := fun o => (approx_comap_prop o).poly_c_g_satisfies_condition
  obtain ⟨hu', hv'⟩ := evaluation_pair_membership hg he h la'
  have hD := localized_ring_of_ratios.kernel_closed_under_derivation_quotient hG (fun o => dual_derivation (X o).F (X o).x) hu'
  have hY := localized_ring_of_ratios.eval_two_var_in_ring hu' hv' (derivative G')
  have hw := localized_ring_of_ratios.division_in_ring (mul_mem hs.bounded (pow_mem hY (k * (8 * g - 8)))) (pow_mem hD k)
  have hN : ∀ o, ∃ q : (X o).F[X][Y], q.degree < (8 * g - 8 : ℕ) ∧ poly_degree_le (k * (8 * g - 8) ^ 2) q ∧
      (s / (fun o => dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ k) *
        (fun o => eval_ring_hom_linear_recurrence_and_polynomial_bounds (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la')) (fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la')) o
          (derivative G')) ^ (k * (8 * g - 8)) /
        (fun o => dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la')) /
          dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la))) ^ k) o =
        aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la')) q := by
    intro o
    obtain ⟨N, hN⟩ := (h' o).existence_of_approximation_bound_diophantine_approximation_bounds_5 hg hk (hs.mem o)
    refine ⟨N, hN.degree_lt, hN.good_polynomial_divisibility, ?_⟩
    obtain ⟨G, h_order_monotone⟩ := h o
    have h1 := h_order_monotone.map_ne_zero_2.2.2
    have h2 := (h' o).map_ne_zero_2.2.2
    have he := hN.eq
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, ← derivative_map]
    rw [eq_comm, ← mul_left_inj' (pow_ne_zero k h2), he]
    simp only [div_pow]
    field_simp
  obtain ⟨q, hq, hq_remaining, h_approx_4⟩ := localized_ring_of_ratios.kernel_bivariate_poly_lifting hG hu' hv' hw hN
  refine ⟨q, hq, hq_remaining, fun o => ⟨(degree_map_le).trans_lt hq, hq_remaining.map _, ?_⟩⟩
  obtain ⟨G, h_order_monotone⟩ := h o
  have h1 := h_order_monotone.map_ne_zero_2.2.2
  have h2 := (h' o).map_ne_zero_2.2.2
  have hq := h_approx_4 o
  simp only [Pi.mul_apply, Pi.pow_apply, eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds] at hq
  rw [derivative_map, ← hq]
  simp only [div_pow]
  field_simp

theorem linear_independent_basis_of_bounded_sections (h : ∀ o, ∃ G G', (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G ∧ (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la' G' ∧
      (X o).ratio_set_condition (e o) la la' G G') {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : Fin ((2 * k - 1) * (g - 1)) → ∀ o, (X o).K, (∀ a, bounded_section_structure X J e la k (b a)) ∧ ∀ o,
      LinearIndependent (X o).F (fun a => b a o) ∧
        Submodule.span (X o).F (Set.range fun a => b a o) = (X o).core_K_indexed k := by
  have hla : ∀ o, ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have h_le_result : ∀ o, ∃ G', (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨rank_bound_condition_rank_bound_group_action, -, -, approx_comap_prop⟩ := existence_monic_polynomial_family hg he hla
  have hG := fun o => (approx_comap_prop o).poly_c_g_satisfies_condition
  obtain ⟨monic_family_witness, -, -, h_monic_family⟩ := existence_monic_polynomial_family hg he h_le_result
  have hcov : ∀ o, (X o).ratio_set_condition (e o) la la' (rank_bound_condition_rank_bound_group_action.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)))
      (monic_family_witness.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))) := fun o => by
    obtain ⟨G, G', h1, h2, h3⟩ := h o
    rwa [h1.poly_c_g_satisfies_condition.unique_2 (approx_comap_prop o).poly_c_g_satisfies_condition, h2.poly_c_g_satisfies_condition.unique_2 (h_monic_family o).poly_c_g_satisfies_condition] at h3
  obtain ⟨hu', hv'⟩ := evaluation_pair_membership hg he hla la'
  have hq := localized_ring_of_ratios.kernel_closed_under_derivation_quotient hG (fun o => dual_derivation (X o).F (X o).x) hu'
  have hY := localized_ring_of_ratios.eval_poly_in_ring (F := fun o => (X o).F) (H := J) (x := fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la))
    (y := fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) (derivative rank_bound_condition_rank_bound_group_action)
  have hY' := localized_ring_of_ratios.eval_two_var_in_ring hu' hv' (derivative monic_family_witness)
  have hmono : ∀ {u v : ∀ o, (X o).K} {D n : ℕ} (t : Fin (D + 1) × Fin n),
      u ∈ localized_ring_of_ratios (fun o => (X o).F) J (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la))
        (fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) →
      v ∈ localized_ring_of_ratios (fun o => (X o).F) J (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la))
        (fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) →
      (fun o => monomial_pair_value D n (u o) (v o) t) ∈ localized_ring_of_ratios (fun o => (X o).F) J
        (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) (fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) := fun {u v D n} t hu frame_derivative_formula => by
    by_cases ht : (t.1 : ℕ) + t.2 ≤ D
    · simp only [monomial_pair_value, ht, ↓reduceIte]
      exact mul_mem (pow_mem hu _) (pow_mem frame_derivative_formula _)
    · simp only [monomial_pair_value, ht, ↓reduceIte]
      exact zero_mem _
  have hf : ∀ i, (fun o => geometric_setup_linear_recurrence_and_polynomial_bounds.elem_construction (e o) la la' (rank_bound_condition_rank_bound_group_action.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)))
      (monic_family_witness.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))) k i) ∈ localized_ring_of_ratios (fun o => (X o).F) J
        (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) (fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) := by
    rintro (t | t)
    · have := localized_ring_of_ratios.division_in_ring (hmono t localized_ring_of_ratios.x_in_ring localized_ring_of_ratios.y_in_ring_localized_ring_evaluation)
        (pow_mem hY (k * (8 * g - 8)))
      simpa [geometric_setup_linear_recurrence_and_polynomial_bounds.elem_construction, eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, derivative_map] using this
    · have := localized_ring_of_ratios.division_in_ring (mul_mem (hmono t hu' hv') (pow_mem hq k)) (pow_mem hY' (k * (8 * g - 8)))
      convert neg_mem this using 1
      funext o
      simp [geometric_setup_linear_recurrence_and_polynomial_bounds.elem_construction, eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, derivative_map]
  obtain ⟨z, hz⟩ := localized_ring_of_ratios.kernel_double_index_span hG (fun (_ : Unit) => _) fun _ => hf
  have construction_bound := fun o => geometric_setup_linear_recurrence_and_polynomial_bounds.span_eq_2 hg (approx_comap_prop o) (h_monic_family o) (hcov o) (by omega) (fun a i => (z a i).1 o)
    fun c => by simpa using hz o c
  have hD : ∀ o, dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ k ≠ 0 := fun o => pow_ne_zero _ (approx_comap_prop o).map_ne_zero_2.2.2
  have hinj : ∀ o, Function.Injective (LinearMap.mulRight (X o).F (dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ k)) :=
    fun o x y hxy => mul_right_cancel₀ (hD o) (by simpa using hxy)
  have hw := fun a => localized_ring_of_ratios.weighted_sum_in_module (fun t => z a (Sum.inl t)) fun t => hf (Sum.inl t)
  obtain ⟨b, hb, hbo⟩ := localized_ring_of_ratios.exists_power_basis _ hw (r := (2 * k - 1) * (g - 1)) fun o => by
    rw [(Submodule.equivMapOfInjective _ (hinj o) _).finrank_eq, ← span_mul_right_eq_map, construction_bound o,
      power_submodule_rank_formula (hx := (X o).transcendental) (hn := hk) (hg := by rw [(X o).v_rank_eq_g]; exact hg), (X o).v_rank_eq_g]
  have is_unit_preserved_under_ring_map : ∀ o, Submodule.span (X o).F (Set.range fun a => b a o * dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ k) = (X o).core_K_indexed k := fun o => by
    rw [span_mul_right_eq_map, (hbo o).2, ← span_mul_right_eq_map, construction_bound o]
  refine ⟨fun a o => b a o * dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ k, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨?_, is_unit_preserved_under_ring_map o⟩⟩
  · rw [← is_unit_preserved_under_ring_map o]
    exact Submodule.subset_span ⟨a, rfl⟩
  · convert hb a using 1
    funext o
    exact mul_div_cancel_right₀ _ (hD o)
  · exact (hbo o).1.map' _ (LinearMap.ker_eq_bot.2 (hinj o))

theorem scaling_to_bounded_sections (h : ∀ o, ∃ G G', (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G ∧
      (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la' G' ∧ (X o).ratio_set_condition (e o) la la' G G') :
    ∃ t : ∀ o, (X o).F, (∀ o, t o ≠ 0) ∧ ∀ a, bounded_section_structure X J e la 4 fun o => t o • e o a := by
  have hla : ∀ o, ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have h_le_result : ∀ o, ∃ G', (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨rank_bound_condition_rank_bound_group_action, -, -, approx_comap_prop⟩ := existence_monic_polynomial_family hg he hla
  have hG := fun o => (approx_comap_prop o).poly_c_g_satisfies_condition
  obtain ⟨b, hb, hbo⟩ := linear_independent_basis_of_bounded_sections hg he h (k := 4) (by norm_num)
  have hρ := normalized_coefficient_membership hg he hla
  have hD : ∀ o, dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ 4 ≠ 0 := fun o => pow_ne_zero _ (approx_comap_prop o).map_ne_zero_2.2.2
  have hs0 : ∀ o, triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 ≠ 0 := fun o => (approx_comap_prop o).map_ne_zero_2.1
  let psi_alpha : Fin (basis_count_formula g d) → Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (basis_count_formula g d) × Fin ((2 * 4 - 1) * (g - 1))) →
      ∀ o, (X o).K := fun a => Sum.elim (fun i o => b i o / dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ 4 * (e o a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0))
    fun p o => if p.1 = a then -(b p.2 o / dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ 4) else 0
  have hu : ∀ a i, psi_alpha a i ∈ localized_ring_of_ratios (fun o => (X o).F) J (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la))
      (fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) := by
    rintro a (i | ⟨a', i⟩)
    · exact mul_mem (hb i).bounded (hρ a)
    · by_cases ha : a' = a
      · simp only [psi_alpha, ha, ↓reduceIte, Sum.elim_inr]
        exact neg_mem (hb i).bounded
      · simp only [psi_alpha, ha, ↓reduceIte, Sum.elim_inr]
        exact zero_mem _
  obtain ⟨z, hz⟩ := localized_ring_of_ratios.kernel_double_index_span hG psi_alpha hu
  have hsum : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (basis_count_formula g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) a,
      ∑ i, c i • psi_alpha a i o = ((∑ i, c (Sum.inl i) • b i o) * (e o a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0) -
        ∑ i, c (Sum.inr (a, i)) • b i o) / dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ 4 := by
    intro o c a
    simp only [psi_alpha, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, smul_ite, smul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul, smul_mul_assoc, smul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg, div_mul_eq_mul_div]
    simp only [add_div, neg_div, Finset.sum_div, smul_div_assoc]
  have hrel : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (basis_count_formula g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F),
      c ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ↔ ∀ a,
        (∑ i, c (Sum.inl i) • b i o) * (e o a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0) = ∑ i, c (Sum.inr (a, i)) • b i o := by
    intro o c
    rw [← hz o c]
    refine forall_congr' fun a => ?_
    rw [hsum, div_eq_zero_iff, or_iff_left (hD o), sub_eq_zero]
  have hex : ∀ o, ∃ a, ∑ i, (z a (Sum.inl i)).1 o • b i o ≠ 0 := by
    intro o
    by_contra hex
    have cubic_diophantine_bound_for_helper_fn : ∀ a, ∑ i, (z a (Sum.inl i)).1 o • b i o = 0 := fun a => by_contra fun kernel_nonzero => hex ⟨a, kernel_nonzero⟩
    have hmem : ∀ s ∈ (X o).core_K_indexed 4, s ∈ Submodule.span (X o).F (Set.range fun i => b i o) := by
      rw [(hbo o).2]
      exact fun s hs => hs
    have h_component_weight_4 : ∀ a, e o a ∈ (X o).core_K_indexed 4 := fun a => (he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
    have h_weighted_sum_in_core : triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 ∈ (X o).core_K_indexed 4 := by
      rw [← (he o).span_eq]
      simp only [triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← nsmul_eq_mul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ h_weighted_sum_in_core)
    choose γ hγ using fun a => (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ (h_component_weight_4 a))
    let ψ : (Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (basis_count_formula g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) →ₗ[(X o).F]
        (X o).K := ∑ i, (LinearMap.proj (R := (X o).F) (φ := fun _ => (X o).F)
          (Sum.inl i : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (basis_count_formula g d) × Fin ((2 * 4 - 1) * (g - 1))))).smulRight
            (b i o)
    have hψ : ∀ c, ψ c = ∑ i, c (Sum.inl i) • b i o := fun c => by simp [ψ]
    have hle : Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (hψ _).trans (cubic_diophantine_bound_for_helper_fn a)
    have hc : Sum.elim c0 (fun p => γ p.1 p.2) ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) := by
      rw [hrel]
      intro a
      simp only [Sum.elim_inl, Sum.elim_inr, hc0, hγ]
      exact mul_div_cancel₀ _ (hs0 o)
    have := (hψ _).symm.trans (hle hc)
    simp only [Sum.elim_inl, hc0] at this
    exact hs0 o this
  choose a0 ha0 using hex
  have hmul : ∀ o a, (∑ i, (z (a0 o) (Sum.inl i)).1 o • b i o) * (e o a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0) =
      ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o =>
    (hrel o _).1 (Submodule.subset_span ⟨a0 o, rfl⟩)
  choose t ht using fun o => geometric_setup_linear_recurrence_and_polynomial_bounds.scalar_ratio_in_span_implies_proportionality hg (he o).span_eq (hs0 o) fun a =>
    (hmul o a).symm ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  have key : ∀ o a, t o • e o a = ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o a => by
    rw [← hmul, ht o, smul_mul_assoc, mul_div_cancel₀ _ (hs0 o)]
  refine ⟨t, fun o h0 => ha0 o (by rw [ht o, h0, zero_smul]), fun a => ⟨fun o => ?_, ?_⟩⟩
  · rw [key]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  · convert localized_ring_of_ratios.choice_function_in_family _ (fun a' => localized_ring_of_ratios.weighted_sum_in_module
      (fun i => z a' (Sum.inr (a, i))) fun i => (hb i).bounded) a0 using 1
    funext o
    simp only [key, Finset.sum_div, smul_div_assoc]

theorem bounded_section_structure.modular_form_decomposition (h : ∀ o, ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G) {k : ℕ} {ι : Type} [Fintype ι]
    {b : ι → ∀ o, (X o).K} (hb : ∀ i, bounded_section_structure X J e la k (b i)) {s : ∀ o, (X o).K}
    (hs : bounded_section_structure X J e la k s)
    (h_deformation : ∀ o, s o ∈ Submodule.span (X o).F (Set.range fun i => b i o)) :
    ∃ t : ι → bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (X o).F) J, ∀ o, s o = ∑ i, (t i).1 o • b i o := by
  obtain ⟨rank_bound_condition_rank_bound_group_action, -, -, approx_comap_prop⟩ := existence_monic_polynomial_family hg he h
  have hG := fun o => (approx_comap_prop o).poly_c_g_satisfies_condition
  have kernel_nonzero : ∀ o, dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ k ≠ 0 := fun o =>
    pow_ne_zero _ (h o).choose_spec.map_ne_zero_2.2.2
  obtain ⟨t, ht⟩ := localized_ring_of_ratios.modular_form_decomposition hG
    (fun i o => b i o / dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ k) (fun i => (hb i).bounded) hs.bounded fun o => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h_deformation o)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, ?_⟩
    simp only [← hc, Finset.sum_div, smul_div_assoc]
  refine ⟨t, fun o => ?_⟩
  have := congrArg (· * dual_derivation (X o).F (X o).x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ^ k) (ht o)
  simpa only [div_mul_cancel₀ _ (kernel_nonzero o), Finset.sum_mul, smul_mul_assoc] using this

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
