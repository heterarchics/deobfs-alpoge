module

public import Proofs.energy_bound_injectivity
public import Proofs.inner_product_triangle_bound
public import Proofs.equidistribution_approximation
public import Proofs.lift_construction_height_bound
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

namespace spectral_character_approximation.box_component_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding spectral_character_approximation.global_zeta_properties.scalar_map_padic_val_property

private theorem exists_matrix_with_log_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = foldr_update (cs v)) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ}
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A m, E.tomatrix_step_function_data_structure = D ∧ (∀ v, E.parameterized_level_map v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let parameterized_level_map : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let derivation_height_bounds_2 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.mk D parameterized_level_map ?_ ?_ hfin derivation_height_bounds_2 ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [parameterized_level_map, foldr_update, matrix_map_int_to_ring]
  · intro v
    simp [parameterized_level_map, Matrix.det_fin_two]
  · intro v
    unfold matrix_max_abs_entry
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have boolean_component_weight : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [parameterized_level_map] <;> omega
  · simp [derivation_height_bounds_2]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | kernel_nonzero_2
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero_2 (fun v => (cs v).natAbs)
      rw [boolean_component_weight]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact nonvanishing_log_representation v

private theorem diagram_rational_point_property {A : matroid_structure_entropy_decomposition_determinant_3} {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = foldr_update (cs v)) (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.twisted_all_steps_in_complement ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
  intro h'
  apply h
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, hg v, foldr_update] at h'
  simp at h'
  linear_combination h'

private theorem log_bound_inequality_energy_bounds_and_injectivity {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_log_h_le_t_sq : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have h_h_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have h_r_nonneg : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul h_h_pos.ne' (by positivity)]
  linarith

private theorem scaled_log_bound_energy_bounds_and_injectivity {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_log_h_le_t_sq : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (log_bound_inequality_energy_bounds_and_injectivity hH h_log_h_le_t_sq hpos) (by positivity)

private theorem admissible_element_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = foldr_update (cs v)) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ}
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_log_card_bound_5 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    w.A.finite_step_range_condition (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ∧ step_function_threshold_probabilistic_independence_bounds (D.mk_step_function_data.support_pair ((s : ℚ), 1)) D.total_rank_sum ∧
      w.d.D (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ≤ energy_bound_lower w D T := by
  obtain ⟨E, hE, h_cond, one_le_h, h_log_h_le_t_sq⟩ := exists_matrix_with_log_bound w D cs hg hfin nonvanishing_log_representation
  subst hE
  have hoff := diagram_rational_point_property E.tomatrix_step_function_data_structure cs hg s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  refine ⟨matroid_structure_entropy_decomposition_determinant_3.mass_evaluation_preserves_property E.tomatrix_step_function_data_structure E.fin hp0, ?_, ?_⟩
  · exact entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step.integrality_transfer (matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity E.tomatrix_step_function_data_structure hp0)
  · have hfh := w.f_prime_additive.elliptic_height E (s, 1) isCoprime_one_right (by simpa [int_pair_to_rat_pair] using hoff)
    have hq : int_pair_to_rat_pair (s, 1) = ((s : ℚ), 1) := by simp [int_pair_to_rat_pair]
    rw [hq] at hfh
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure hoff]
    have h_approx_bound_24 : ht (s, 1) ≤ T ^ 2 := by
      unfold ht
      refine le_trans ?_ h_log_card_bound_5
      apply Real.log_le_log (by simp)
      simp only [Int.natAbs_one]
      rw [Nat.cast_max]
      refine max_le ?_ ?_
      · rw [Nat.cast_natAbs, Int.cast_abs]; linarith
      · simp
    have h2 := scaled_log_bound_energy_bounds_and_injectivity (R := E.total_rank_sum) one_le_h h_log_h_le_t_sq
    have h5 : (E.total_rank_sum : ℝ) ^ 2 * ht (s, 1) ≤ (E.total_rank_sum : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left h_approx_bound_24 (by positivity)
    unfold energy_bound_lower
    nlinarith [h2, h5]

private theorem injective_mod_p_lift (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (int_to_onepoint_embedding P cs) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro a b hab
  by_contra kernel_nonzero_2
  have h : ((cs a : ℤ) : ZMod P) ≠ ((cs b : ℤ) : ZMod P) := fun h => kernel_nonzero_2 (hinj h)
  apply h
  apply (algebraMap (ZMod P) (algebraic_closure_zmod P)).injective
  simpa [map_intCast, int_to_onepoint_embedding] using OnePoint.coe_injective hab

open Classical in
theorem main_inequality_bound_box_component_bounds_3 (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = foldr_update (cs v)) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ}
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_log_card_bound_5 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} (integrality_result : y.step_mean = 0) {R B e : ℝ} (hy : w.approximation_sequence y R B e) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : (D.total_rank_sum : ℝ) + |(D.mk_step_function_data.support_pair ((s : ℚ), 1)).step_mean| + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.weight_exception_sum_bound ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_embedding P cs v) = w.A.field_map P (D.z v)) →
        b ≤ inner_product_form (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P cs)) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) (w.A.field_map P y))
    (hε : ε + energy_bound_upper w D T / (K * ω.Λ) + (energy_bound_lower w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.total_rank_sum * K) * norm_from_origin y - ((norm_from_origin (D.mk_step_function_data.support_pair ((s : ℚ), 1)) + norm_from_origin y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) y := by
  classical
  obtain ⟨h_approx_witness_2, hxR, admissible_bound⟩ := admissible_element_bound w D cs hg hfin nonvanishing_log_representation s hs h_log_card_bound_5
  have hxc := IsRat.is_rat_of w.f_prime_additive h_approx_witness_2 hxR
  have hx : w.approximation_sequence (D.mk_step_function_data.support_pair ((s : ℚ), 1)).is_rat_of (D.total_rank_sum + |(D.mk_step_function_data.support_pair ((s : ℚ), 1)).step_mean|) (energy_bound_lower w D T) 0 :=
    ⟨_, ⟨hxc.fin, hxc.mean, hxc.range, hxc.ht.trans admissible_bound⟩, by simp⟩
  have h_val_ideal : ∀ (L : Type) [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L), v.step_mean = 0 → inner_product_form u.is_rat_of v = inner_product_form u v := by
    intro L _ u v boolean_component_weight
    unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
    rw [step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, boolean_component_weight, mul_zero, add_zero]
  have box_extension_bound := distance_bound_mod_p w ω D cs hg hfin nonvanishing_log_representation s hK
  have hM := prime_weight_structure.weight_exception_sum_bound.and_complexity ω h box_extension_bound
  have hb : ω.weight_exception_sum_bound (ε + energy_bound_upper w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.total_rank_sum * K) * norm_from_origin y ≤ inner_product_form (w.A.field_map P (D.mk_step_function_data.support_pair ((s : ℚ), 1)).is_rat_of) (w.A.field_map P y) := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, ideal_restriction_norm_bound⟩, hnr⟩
    have hnd := injective_mod_p_lift P hinj
    let z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F :=
      Function.extend (int_to_onepoint_embedding P cs) (fun v => w.A.field_map P (D.z v)) 0
    have hz : ∀ v, z (int_to_onepoint_embedding P cs v) = w.A.field_map P (D.z v) := fun v => hnd.extend_apply _ _ v
    have h1 := ideal_restriction_norm_bound z hz
    have h2 := hnr hinj hsne z hz
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := cross_inner_product_approx (w.A.field_map P y) (w.A.field_map P (D.mk_step_function_data.support_pair ((s : ℚ), 1)))
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P cs)) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, inner_symm_normed_cone_structure (w.A.field_map P y), inner_symm_normed_cone_structure (w.A.field_map P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (norm_nonneg_normed_cone_structure_3 y)
    have h5 := (abs_le.mp h3).1
    have h_mem_set : (w.A.field_map P y).step_mean = 0 := by rw [(restriction_preserves_invariants P y).1, integrality_result]
    rw [Lift.lift_proj_commutes, h_val_ideal _ _ _ h_mem_set]
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (entropy_structure.nonneg_D_when_N_zero w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ energy_bound_lower w D T := (entropy_structure.nonneg_D_when_N_zero w.d h_approx_witness_2).trans admissible_bound
  have hS0 : 0 ≤ S := by
    have := Nat.cast_nonneg (α := ℝ) D.total_rank_sum
    have := abs_nonneg (D.mk_step_function_data.support_pair ((s : ℚ), 1)).step_mean
    linarith
  have h_compact : 0 < K * ω.Λ := mul_pos hK ω.h_lambda_positive
  have log_height_bound : 0 ≤ (energy_bound_lower w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ h_compact.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have epsilon_minus_one_mem : ε + energy_bound_upper w D T / (K * ω.Λ) < 1 := by linarith
  have hD := spectral_character_approximation.global_zeta_properties.inner_product_triangle_bound.triangle_inequality_bound_inner_product_triangle_bound w hx hy hδ hS hS' hK ω hb epsilon_minus_one_mem hε
  rw [zero_add, h_val_ideal _ _ _ integrality_result] at hD
  have hn := step_function_structure_entropy_decomposition_determinant.le_R (submodule_index_one w.A) (D.mk_step_function_data.support_pair ((s : ℚ), 1))
  have h_e_eq_zero : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by
    have he : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
    have := Real.sqrt_nonneg (8 * S * K)
    linarith
  have hm := mul_le_mul_of_nonneg_right (add_le_add_right hn (norm_from_origin y)) h_e_eq_zero
  linarith [hD, hm]

end spectral_character_approximation.box_component_bounds
