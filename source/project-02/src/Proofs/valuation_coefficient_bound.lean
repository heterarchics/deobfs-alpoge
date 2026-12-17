import Proofs.hahn_series_dual_coefficient

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module WithZero hahn_series_dual_coefficient
open scoped Classical LaurentSeries

namespace coefficient_valuation_maximal_bound
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L] {W : ValuationSubring K}
  {f : L} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L}

theorem coefficient_valuation_bound_coefficient_valuation_maximal_bound (h : prop_level_4_valuation_approximation_hierarchy_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q) (ht : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) (i : Fin m)
    {J : L →ₐ[K] K⸨X⸩} (left_kernel_of_one_minus_eps : compatible_extension (Q i) (evaluation_residual (Q i) f) J) {d : Derivation K L L} {C : valuation_finsupp_type K L} (hd : d ≠ 0)
    (hC : derivation_valuation_condition_valuation_derivation_degree d C) {n : ℕ} (hn : 2 * genus_2 K L ≤ n + 1) {φ : L} (hφ : φ ∈ bounded_element_submodule C) (h0 : φ ≠ 0) : ∃ j : Fin n, ∀ l,
      W.valuation ((J (φ / d f)).coeff l) ≤ W.valuation ((J (φ / d f)).coeff j) := by
  obtain ⟨-, -, two_pow_le_ack_three, pow_four_le_two_pow, -⟩ := h.valuation_data_axioms_2 K L W hW f m Q ν ht i
  have pair_zero_eq_encode_decode_state := nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr
  obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 (ν.log_val_sum_bound i).1).2.1 (φ / d f)
  have a0 : a ≠ 0 := by rintro rfl; simp [h0, pair_zero_eq_encode_decode_state] at ha
  obtain ⟨z, hz⟩ : ∃ z, φ / d f = a • z := ⟨a⁻¹ • (φ / d f), by rw [smul_inv_smul₀ a0]⟩
  have derivation_pair_in_closure : (ν.log_val_sum_bound i).1.V.valuation z = 1 := by
    rwa [hz, Algebra.smul_def, map_mul, mul_eq_left₀ (by simpa using a0)] at ha
  have g_function_construction : z ∈ bounded_element_submodule (C + monomial_weight K (d f)) := by
    rw [← Submodule.smul_mem_iff _ a0, ← hz, div_eq_mul_inv]
    refine divisor_shift_mul hφ ((mem_divisor_module_iff (inv_ne_zero pair_zero_eq_encode_decode_state)).2 ?_)
    rw [← p_adic_val_times_p_pow_m (inv_ne_zero pair_zero_eq_encode_decode_state) pair_zero_eq_encode_decode_state, inv_mul_cancel₀ pair_zero_eq_encode_decode_state, valuation_zero_iff_algebraic.2 ⟨1, map_one _⟩]
  have norm_quotient_bound : ∀ P, admissible_analytic_path ν i P → (C + monomial_weight K (d f)) P = 0 := fun P hP => by
    have := (derivation_of_unit_nonzero_val hd P (pow_four_le_two_pow P hP).1).2
    rw [map_sub, d.map_algebraMap, sub_zero] at this
    rw [Finsupp.add_apply, hC P, valuation_of_element, place_type_measure_minkowski_constructions.to_fin_conversion, place_type_measure_minkowski_constructions.to_fin_conversion, this, neg_add_cancel]
  have c := h.bounded_depth_valuation K L W hW f m Q ν ht i _ z g_function_construction derivation_pair_in_closure norm_quotient_bound
  rw [map_add, valuation_degree_zero, (hC.defect_bound_expression hd).degree_2.1] at c
  have r : ∀ P, admissible_analytic_path ν i P → P.1 z ≤ exp 0 := fun P hP => norm_quotient_bound P hP ▸ mem_bounded_iff_valuation_bound.1 g_function_construction P
  obtain ⟨c1, c2⟩ := h.coeff_val_equiv K L W hW f m Q ν ht i J left_kernel_of_one_minus_eps z
    ((two_pow_le_ack_three z).2 ⟨((ν.log_val_sum_bound i).1.V.valuation_le_one_iff z).1 derivation_pair_in_closure.le, r⟩)
  have : ¬ ∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1 := by
    rw [c2, place_type_measure_minkowski_constructions.v_factors_through_W _ ((ν.log_val_sum_bound i).1.valuation_eq_one_iff_unit_map_nonzero.2 derivation_pair_in_closure), exp_le_exp]
    omega
  push Not at this
  obtain ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := this
  have ring_int_embedding : 0 ≤ j := by
    by_contra t
    rw [(((h.has_laurent_expansion K L _ _).2 J left_kernel_of_one_minus_eps z).1 0).1 (r _ (ν.centre i).symm) j (by omega)] at j_cusp_form_discriminant_decay
    simp at j_cusp_form_discriminant_decay
  refine ⟨⟨j.toNat, by omega⟩, fun l => ?_⟩
  rw [hz, alg_hom_smul_coeff, alg_hom_smul_coeff, map_mul, map_mul, Int.toNat_of_nonneg ring_int_embedding]
  exact mul_le_mul_right (((W.valuation_le_one_iff _).2 (c1 l)).trans j_cusp_form_discriminant_decay) _

end coefficient_valuation_maximal_bound

theorem opaque_implication_valuation_approximation_hierarchy (h : prop_level_4_valuation_approximation_hierarchy_2) : valuation_approximation_hierarchy.divisor_chart_data := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J left_kernel_of_one_minus_eps k hk
  rcases k with _ | n
  · refine ⟨1, mem_bounded_iff_valuation_bound.2 fun P => by simp, by simp, fun l _ => ?_⟩
    rw [map_one, HahnSeries.coeff_one]
    split_ifs
    exacts [W.one_mem, W.zero_mem]
  obtain ⟨t, t1, t2⟩ := exists_separating_evaluation (k := K) (F := L)
  obtain ⟨d, d1⟩ := existence_of_derivation_sending_transcendental_to_one t1
  have hd : d ≠ 0 := by rintro rfl; simp at d1
  obtain ⟨C, hC⟩ := existence_of_witness_for_nonzero_derivation hd
  obtain ⟨a, a1, a2⟩ := h.main_implication_19 K (bounded_element_submodule C) W n (dual_coefficient_map J (d f) C n) (fun j => dual_coefficient_map J (d f) C j) fun φ => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact .inl (map_zero _)
    · exact .inr ((coefficient_valuation_maximal_bound.coefficient_valuation_bound_coefficient_valuation_maximal_bound h hW ν ht i left_kernel_of_one_minus_eps hd hC hk φ.2 (by simpa using h0)).imp fun _ t => t n)
  obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := h.is_trivial K L _ _ J left_kernel_of_one_minus_eps d C hd hC (n + 1) (Fin.snoc (fun j => -a j) 1) fun φ hφ => by
    have := LinearMap.congr_fun a2 ⟨φ, hφ⟩
    rw [LinearMap.sum_apply] at this
    simp only [LinearMap.smul_apply, dual_coefficient_map_apply, smul_eq_mul] at this
    rw [map_sub, d.map_algebraMap, sub_zero, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, one_mul, this, neg_mul,
      Finset.sum_neg_distrib, neg_add_cancel]
  have power_p_minus_one_in_closure : ∀ j : Fin (n + 1), (J z).coeff (-j - 1) ∈ W := fun j => by
    rw [total_scale]
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact W.one_mem
    | cast j => rw [Fin.snoc_castSucc]; exact neg_mem (a1 j)
  refine ⟨z - algebraMap K L ((J z).coeff 0), sub_mem derivation_pair_in_closure (mem_bounded_iff_valuation_bound.2 fun P => (valuation_unit_bound_valuation_derivation_degree P _).trans ?_), ?_,
    fun l hl => ?_⟩
  · rw [← exp_zero, exp_le_exp]
    exact (nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) (n + 1) : (0 : valuation_finsupp_type K L) ≤ _) P
  · have := total_scale (Fin.last n)
    rw [Fin.snoc_last, Fin.val_last] at this
    rw [map_sub, hahn_series_algebra_map_image, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, ← this]
    congr 1
    omega
  · rw [map_sub, hahn_series_algebra_map_image, HahnSeries.coeff_sub]
    rcases hl.eq_or_lt with rfl | hl
    · simp
    rw [HahnSeries.coeff_single_of_ne hl.ne, sub_zero]
    rcases lt_or_ge l (-(n + 1 : ℕ)) with t | t
    · rw [(((h.has_laurent_expansion K L _ _).2 J left_kernel_of_one_minus_eps z).1 _).1 (by simpa using mem_bounded_iff_valuation_bound.1 derivation_pair_in_closure (Q i)) l t]
      exact W.zero_mem
    · have := power_p_minus_one_in_closure ⟨(-l - 1).toNat, by omega⟩
      rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin (n + 1)) : ℕ) : ℤ) - 1 = l by simp only; omega] at this

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
