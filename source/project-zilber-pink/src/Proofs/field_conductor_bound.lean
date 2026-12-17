module
public import Proofs.z_function_integrability

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem pairwise_determinant_nonzero_field_valuation_galois {K : Type} [Field K] (V : Finset (OnePoint K)) : Pairwise fun v w : Fin V.card =>
    one_point_matrix_matrix_step_filtration_foundations (V.equivFin.symm v).1 0 0 * one_point_matrix_matrix_step_filtration_foundations (V.equivFin.symm w).1 0 1 ≠
      one_point_matrix_matrix_step_filtration_foundations (V.equivFin.symm v).1 0 1 * one_point_matrix_matrix_step_filtration_foundations (V.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have kernel_nonzero : (V.equivFin.symm v).1 ≠ (V.equivFin.symm w).1 := fun h =>
    hvw (V.equivFin.symm.injective (Subtype.ext h))
  generalize (V.equivFin.symm v).1 = s at kernel_nonzero ⊢
  generalize (V.equivFin.symm w).1 = t at kernel_nonzero ⊢
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp_all [one_point_matrix_matrix_step_filtration_foundations, eq_comm]

theorem step_function_integrable_field_valuation_galois {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (c : step_function_structure_matrix_step_filtration_foundations M) (f : integral_element_structure M → ℝ)
    (htop : f (integral_element_structure.const ⊤) = 0) (hbot : f (integral_element_structure.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have entry_valuation_bound : ∀ 𝔟 : integral_element_structure M, 𝔟 ≤ integral_element_structure.const ⊤ := fun 𝔟 =>
    integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_top_eval]; exact le_top
  have h_bot_le_all : ∀ 𝔟 : integral_element_structure M, integral_element_structure.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_bot_eval_is_bot]; exact bot_le
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = integral_element_structure.const ⊤ :=
        le_antisymm (entry_valuation_bound _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = integral_element_structure.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (h_bot_le_all _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, house_zero_eq_zero_house_function_and_theta_polynomials a ha, norm_zero]

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem sum_of_ratios_bound {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (V : Finset (OnePoint (algebraic_closure_zmod P))) (q : ℕ) :
    (Z.restrict_basis 𝔟).digit_weighted_with_piecewise_gamma + ∑ x ∈ V, Z.prime_exponent_existence 𝔟 x q ≤ 𝔟.digit_weighted_with_piecewise_gamma := by
  classical
  obtain ⟨hfd, hrk, -, hsub⟩ := Z.restrict_basis_properties h
  have differentiability_of_matrix_determinant : ∀ s : OnePoint (algebraic_closure_zmod P), (one_point_matrix_matrix_step_filtration_foundations s).det ≠ 0 := fun s => by
    rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  set Q : ℕ := ∑ _i : Fin V.card, q with hQ
  have hK := (Z.restrict_basis 𝔟).tendsto_meet_intersection (fun i : Fin V.card => one_point_matrix_matrix_step_filtration_foundations (V.equivFin.symm i).1)
    (fun _ => differentiability_of_matrix_determinant _) (pairwise_determinant_nonzero_field_valuation_galois V) (fun _ => q)
    (fun i => Z.field_supremum_map 𝔟 (V.equivFin.symm i).1 q)
  have hL : ∑ i : Fin V.card, finite_strict_complete_distance.theta_log_map (M := R) ((Z.restrict_basis 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations (V.equivFin.symm i).1) q ⊓
      Z.field_supremum_map 𝔟 (V.equivFin.symm i).1 q) = Q * 𝔟.rank_in_subset - ∑ x ∈ V, Z.prime_exponent_existence 𝔟 x q := by
    have hs : ∑ i : Fin V.card, Z.prime_exponent_existence 𝔟 (V.equivFin.symm i).1 q = ∑ x ∈ V, Z.prime_exponent_existence 𝔟 x q := by
      rw [← Finset.sum_coe_sort V (fun x => Z.prime_exponent_existence 𝔟 x q)]
      exact Equiv.sum_comp V.equivFin.symm (fun x => Z.prime_exponent_existence 𝔟 x.1 q)
    rw [← hs, hQ, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inf_eq_right.2 (Z.z_bound_by_sup h _ q), prime_exponent_existence]
    ring
  rw [hL] at hK
  have hle : ∀ e : ℕ, finite_strict_complete_distance.theta_log_map (M := M) (𝔟.b (e + Q)) ≤ finite_strict_complete_distance.theta_log_map (M := R) ((Z.restrict_basis 𝔟).b (e + Q) ⊓
      ⨅ i : Fin V.card, (Z.field_supremum_map 𝔟 (V.equivFin.symm i).1 q).preimage_2
        (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (V.equivFin.symm i).1) q (e + Q))) := by
    intro e
    refine (Z.preserves_lattice_configuration_box_element _).symm.le.trans (finite_strict_complete_distance.val_strictMono_x.monotone (le_inf (hsub (e + Q)) (le_iInf fun i => ?_)))
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
    exact le_iSup (fun m => (Z.basis_to_module_map 𝔟 m).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (V.equivFin.symm i).1) q m)) (e + Q)
  have hX := h.limit_converges_to_c.comp (Filter.tendsto_add_atTop_nat Q)
  have hY : Filter.Tendsto (fun e : ℕ => e * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (M := R) ((Z.restrict_basis 𝔟).b e)) Filter.atTop
      (nhds (Z.restrict_basis 𝔟).digit_weighted_with_piecewise_gamma) := by
    have := hfd.limit_converges_to_c
    rwa [hrk] at this
  have hlim := le_of_tendsto_of_tendsto' (hY.sub hX) (hK.sub_const ((Q : ℝ) * 𝔟.rank_in_subset)) fun e => by
    have := hle e
    simp only [Function.comp]
    push_cast
    linarith
  linarith

theorem counting_estimate_sieve (c : step_function_structure_matrix_step_filtration_foundations M) (V : Finset (OnePoint (algebraic_closure_zmod P))) (q : ℕ) :
    (Z.field_construction_from_M c).digit_weighted_with_piecewise_gamma + ∑ x ∈ V, Z.integrated c x q ≤ c.digit_weighted_with_piecewise_gamma := by
  have h_main_bound_2 : MeasureTheory.Integrable fun a => (Z.restrict_basis (c.step a)).digit_weighted_with_piecewise_gamma :=
    step_function_integrable_field_valuation_galois (Z.field_construction_from_M c) integral_element_structure.digit_weighted_with_piecewise_gamma (integral_element_structure.const_satisfies_with_zero_limit _).2 (integral_element_structure.const_satisfies_with_zero_limit _).2
  have hc : MeasureTheory.Integrable fun a => (c.step a).digit_weighted_with_piecewise_gamma :=
    step_function_integrable_field_valuation_galois c integral_element_structure.digit_weighted_with_piecewise_gamma (integral_element_structure.const_satisfies_with_zero_limit _).2 (integral_element_structure.const_satisfies_with_zero_limit _).2
  have hs : MeasureTheory.Integrable fun a => ∑ x ∈ V, Z.prime_exponent_existence (c.step a) x q :=
    MeasureTheory.integrable_finsetSum V fun x _ => Z.integrated_integrable c x q
  unfold step_function_structure_matrix_step_filtration_foundations.digit_weighted_with_piecewise_gamma integrated
  change (∫ a, (Z.restrict_basis (c.step a)).digit_weighted_with_piecewise_gamma) + _ ≤ _
  rw [← MeasureTheory.integral_finsetSum V fun x _ => Z.integrated_integrable c x q,
    ← MeasureTheory.integral_add h_main_bound_2 hs]
  exact MeasureTheory.integral_mono (h_main_bound_2.add hs) hc fun a => Z.sum_of_ratios_bound (c.deg a) V q

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
