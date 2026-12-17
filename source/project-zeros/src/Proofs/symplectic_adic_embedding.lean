module

public import Proofs.energy_bound_injectivity
public import Proofs.equidistribution_approximation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.symplectic_adic_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding spectral_character_approximation.global_zeta_properties.scalar_map_padic_val_property

private def symplectic_matrix_2x2_symplectic_adic_approximation : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

private theorem symplectic_matrix_is_infty : matrix_map_int_to_ring ℚ symplectic_matrix_2x2_symplectic_adic_approximation = matrix_step_filtration_foundations.matrix_from_fin3 (OnePoint.infty : OnePoint ℚ) := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [symplectic_matrix_2x2_symplectic_adic_approximation, matrix_map_int_to_ring, matrix_step_filtration_foundations.matrix_from_fin3]

private theorem distinct_mod_prime_implies_distinct_in_adic_closure (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : algebraic_closure_zmod P) ≠ (b : algebraic_closure_zmod P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (algebraic_closure_zmod P)).injective
  simpa [map_intCast] using hab

private def int_to_onepoint_extend (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) : Fin (m + 1) → OnePoint (algebraic_closure_zmod P) :=
  Fin.snoc (α := fun _ => OnePoint (algebraic_closure_zmod P)) (int_to_onepoint_embedding P cs) OnePoint.infty

private theorem snoc_infinity_injective (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (int_to_onepoint_extend P cs) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b => simp [int_to_onepoint_extend, int_to_onepoint_embedding] at hab
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [int_to_onepoint_extend, int_to_onepoint_embedding] at hab
    | cast b =>
      simp only [int_to_onepoint_extend, Fin.snoc_castSucc, int_to_onepoint_embedding] at hab
      by_contra kernel_nonzero_2
      exact distinct_mod_prime_implies_distinct_in_adic_closure P (fun h => kernel_nonzero_2 (congrArg _ (hinj h))) (OnePoint.coe_injective hab)

open Classical in
private theorem range_snoc_infinity_eq_insert_infty (P : Nat.Primes) {m : ℕ} (cs : Fin m → ℤ) (t : OnePoint (algebraic_closure_zmod P)) :
    t ∈ insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P cs)) ↔ t ∈ Set.range (int_to_onepoint_extend P cs) := by
  constructor
  · intro ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨Fin.last m, by simp [int_to_onepoint_extend]⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨u.castSucc, by simp [int_to_onepoint_extend]⟩
  · rintro ⟨u, rfl⟩
    induction u using Fin.lastCases with
    | last => simp [int_to_onepoint_extend]
    | cast u => simp [int_to_onepoint_extend]

private theorem log_bound_2HR {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_log_h_le_t_sq : Real.log H ≤ T ^ 2) (hR : 1 ≤ R) :
    Real.log (2 * H * R) ≤ T ^ 2 + Real.log (2 * R) := by
  have h_h_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have h_r_nonneg : (0 : ℝ) < R := by exact_mod_cast hR
  rw [show (2 : ℝ) * H * R = H * (2 * R) by ring, Real.log_mul h_h_pos.ne' (by positivity)]
  linarith

private theorem scaled_log_bound_2HR {H R : ℕ} {T : ℝ} (hH : 1 ≤ H) (h_log_h_le_t_sq : Real.log H ≤ T ^ 2) :
    (R : ℝ) ^ 2 * Real.log (2 * H * R) ≤ (R : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * R)) := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (log_bound_2HR hH h_log_h_le_t_sq hpos) (by positivity)

private theorem exists_matrix_extension_with_log_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = foldr_update (cs v)) (hgl : D.g (Fin.last m) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty)
    (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ} (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A (m + 1), E.tomatrix_step_function_data_structure = D ∧ (∀ v : Fin m, E.parameterized_level_map v.castSucc = !![1, -cs v; 0, 1]) ∧
      E.parameterized_level_map (Fin.last m) = symplectic_matrix_2x2_symplectic_adic_approximation ∧ 1 ≤ E.H ∧ Real.log E.H ≤ T ^ 2 := by
  classical
  let derivation_height_bounds_2 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  have hH : ∀ v, 1 + (cs v).natAbs ≤ derivation_height_bounds_2 := by
    intro v
    have boolean_component_weight : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    simp only [derivation_height_bounds_2]
    omega
  have h_apply_3 : matrix_max_abs_entry symplectic_matrix_2x2_symplectic_adic_approximation ≤ derivation_height_bounds_2 := by
    unfold matrix_max_abs_entry
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases i <;> fin_cases l <;> simp [symplectic_matrix_2x2_symplectic_adic_approximation, derivation_height_bounds_2]
  let parameterized_level_map : Fin (m + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => !![1, -cs v; 0, 1]) symplectic_matrix_2x2_symplectic_adic_approximation
  refine ⟨matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.mk D parameterized_level_map ?_ ?_ hfin derivation_height_bounds_2 ?_, rfl, fun v => by simp [parameterized_level_map], by simp [parameterized_level_map], by simp [derivation_height_bounds_2], ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simp [parameterized_level_map, hgl, symplectic_matrix_is_infty]
    | cast v =>
      rw [hg v]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [parameterized_level_map, foldr_update, matrix_map_int_to_ring]
  · intro v
    induction v using Fin.lastCases with
    | last => simp [parameterized_level_map, symplectic_matrix_2x2_symplectic_adic_approximation, Matrix.det_fin_two]
    | cast v => simp [parameterized_level_map, Matrix.det_fin_two]
  · intro v
    induction v using Fin.lastCases with
    | last => simpa [parameterized_level_map] using h_apply_3
    | cast v =>
      unfold matrix_max_abs_entry
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, l⟩ := q
      have := hH v
      fin_cases i <;> fin_cases l <;> simp [parameterized_level_map] <;> omega
  show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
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

private theorem diagram_avoids_rational_point {A : matroid_structure_entropy_decomposition_determinant_3} {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = foldr_update (cs v)) (hgl : D.g (Fin.last m) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty)
    (s : ℤ) (hs : ∀ v, s ≠ cs v) : D.twisted_all_steps_in_complement ((s : ℚ), 1) := by
  refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
  induction v using Fin.lastCases with
  | last =>
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, hgl, matrix_step_filtration_foundations.matrix_from_fin3]
  | cast v =>
    have h : (s : ℚ) - cs v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs v)
    intro h'
    apply h
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, hg v, foldr_update] at h'
    simp at h'
    linear_combination h'

open Classical in
theorem dist_bound_via_injective_embedding (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = foldr_update (cs v)) (hgl : D.g (Fin.last m) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty)
    (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.weight_exception_sum_bound (energy_bound_upper w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_embedding P cs v) = w.A.field_map P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.field_map P (D.z (Fin.last m)) →
        dist (w.A.field_map P (D.mk_step_function_data.support_pair ((s : ℚ), 1)))
          (limit_of_frobenius_twists (P : ℕ) (insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P cs))) z
            ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ^ 2 ≤ 4 * D.total_rank_sum * K := by
  classical
  obtain ⟨E, hE, h_cond, matrix_extension, one_le_h, h_log_h_le_t_sq⟩ := exists_matrix_extension_with_log_bound w D cs hg hgl hfin nonvanishing_log_representation
  subst hE
  obtain ⟨energy_minus_max_def, h_approx_sieve, hsum, h_main_bound_3⟩ := w.f_prime_additive.goodReduction E
  have hbound : ∑ P ∈ ω.S, energy_minus_max_def P * Real.log P ≤ energy_bound_upper w E.tomatrix_step_function_data_structure T := by
    refine (hsum ω.S).trans ?_
    unfold energy_bound_upper
    have h2 := scaled_log_bound_2HR (R := E.total_rank_sum) one_le_h h_log_h_le_t_sq
    have h3 : 0 ≤ 2 * (E.total_rank_sum : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := prime_weight_structure.from_weighted_log_bound ω energy_minus_max_def h_approx_sieve hK hbound
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz hzi
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := snoc_infinity_injective P hinj
  have height_bound_bilinear : ∀ v, matrix_linear_form_apply (E.parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (int_to_onepoint_extend P cs v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [matrix_linear_form_apply, matrix_extension, symplectic_matrix_2x2_symplectic_adic_approximation, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, int_to_onepoint_extend]
    | cast v => simp [matrix_linear_form_apply, h_cond v, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, int_to_onepoint_extend, int_to_onepoint_embedding]
  obtain ⟨E', h_k_exists_2⟩ := E.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 P (pairwise_coprime_mod_p E P (int_to_onepoint_extend P cs) hnd height_bound_bilinear)
  have h1 : limit_of_frobenius_twists (P : ℕ) (insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P cs))) z
      ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = E'.mk_step_function_data.support_pair (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) := by
    refine zeta_equals_divisor_eval_general (P : ℕ) (insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P cs))) z _ E' (int_to_onepoint_extend P cs)
      (range_snoc_infinity_eq_insert_infty P cs) ?_ ?_
    · intro v
      have := height_bound_bilinear v
      simp only [matrix_linear_form_apply] at this
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_k_exists_2.1 v, matrix_map_int_to_ring, Matrix.map_apply]
      exact this
    · intro v
      induction v using Fin.lastCases with
      | last => rw [h_k_exists_2.2.1 (Fin.last m)]; simpa [int_to_onepoint_extend] using hzi.symm
      | cast v => rw [h_k_exists_2.2.1 v.castSucc]; simpa [int_to_onepoint_extend] using (hz v).symm
  have h_s_q_le_eta : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  have h_y_bound_2 : E'.twisted_all_steps_in_complement (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    induction v using Fin.lastCases with
    | last =>
      simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_k_exists_2.1, matrix_map_int_to_ring, Matrix.map_apply, matrix_extension, symplectic_matrix_2x2_symplectic_adic_approximation]
    | cast v =>
      intro h'
      apply distinct_mod_prime_implies_distinct_in_adic_closure P (fun h => hsne v h.symm)
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_k_exists_2.1 v.castSucc, matrix_map_int_to_ring, Matrix.map_apply, h_cond v] at h'
      simp at h'
      linear_combination h'
  have hd := (h_main_bound_3 P E' h_k_exists_2).2 (s, 1) h_y_bound_2
  have hq : int_pair_to_rat_pair (s, 1) = ((s : ℚ), 1) := by simp [int_pair_to_rat_pair]
  rw [hq, ← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure (diagram_avoids_rational_point E.tomatrix_step_function_data_structure cs hg hgl s h_s_q_le_eta)] at hd
  have existence_special_eigenvector : matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = ((s : algebraic_closure_zmod P), 1) := by simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
  have twisted_in_complement : E'.twisted_all_steps_in_complement ((s : algebraic_closure_zmod P), 1) := by simpa using h_y_bound_2
  rw [h1, existence_special_eigenvector, matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E' twisted_in_complement]
  have hd' : dist (w.A.field_map P (E.tomatrix_step_function_data_structure.mk_step_function_data.support_pair ((s : ℚ), 1))) (E'.support_pair ((s : algebraic_closure_zmod P), 1)) ^ 2 ≤
      4 * E.total_rank_sum * energy_minus_max_def P := by simpa using hd
  refine hd'.trans ?_
  have := h_approx_sieve P
  have h_matrix_eq : (0 : ℝ) ≤ 4 * E.total_rank_sum := by positivity
  nlinarith [hPK.le]

theorem is_rat_approximation_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = foldr_update (cs v)) (hgl : D.g (Fin.last m) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty)
    (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_log_card_bound_5 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) :
    IsRat w.d ((D.mk_step_function_data.support_pair ((s : ℚ), 1)).translate_step (-∑ v, (D.z v).step_mean)) (2 * (D.total_rank_sum : ℝ)) (energy_bound_lower w D T) := by
  obtain ⟨E, hE, -, -, one_le_h, h_log_h_le_t_sq⟩ := exists_matrix_extension_with_log_bound w D cs hg hgl hfin nonvanishing_log_representation
  subst hE
  have hoff := diagram_avoids_rational_point E.tomatrix_step_function_data_structure cs hg hgl s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  have hm : (E.tomatrix_step_function_data_structure.mk_step_function_data.support_pair ((s : ℚ), 1)).step_mean = ∑ v, (E.tomatrix_step_function_data_structure.z v).step_mean := matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum E.tomatrix_step_function_data_structure hp0
  have almost_every := matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity E.tomatrix_step_function_data_structure hp0
  have top_val_eq : entropy_decomposition_determinant.top_val (w.A.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact w.A.mass
  refine ⟨(matroid_structure_entropy_decomposition_determinant_3.mass_evaluation_preserves_property E.tomatrix_step_function_data_structure E.fin hp0).translate_step _, ?_, ?_, ?_⟩
  · rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, top_val_eq, hm]; ring
  · have hr := (entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step.integrality_transfer almost_every).translate_step (-∑ v, (E.tomatrix_step_function_data_structure.z v).step_mean)
    have hab : |-∑ v, (E.tomatrix_step_function_data_structure.z v).step_mean| ≤ (E.tomatrix_step_function_data_structure.total_rank_sum : ℝ) := by
      rw [abs_neg, ← hm]; exact ((entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step.integrality_transfer almost_every).ball_bounds top_val_eq).2
    exact hr.mono (by linarith)
  · have hD1 := w.d.degree_smul_scaling_height_and_prime_bounds_3 1 (-∑ v, (E.tomatrix_step_function_data_structure.z v).step_mean) (E.tomatrix_step_function_data_structure.mk_step_function_data.support_pair ((s : ℚ), 1))
    rw [one_smul, NNReal.coe_one, one_mul] at hD1
    rw [hD1]
    have hfh := w.f_prime_additive.elliptic_height E (s, 1) isCoprime_one_right (by simpa [int_pair_to_rat_pair] using hoff)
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
    have h2 := scaled_log_bound_2HR (R := E.total_rank_sum) one_le_h h_log_h_le_t_sq
    have h5 : (E.total_rank_sum : ℝ) ^ 2 * ht (s, 1) ≤ (E.total_rank_sum : ℝ) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_left h_approx_bound_24 (by positivity)
    unfold energy_bound_lower
    nlinarith [h2, h5]


open Classical in
theorem main_inequality_approximation (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (m + 1)) (cs : Fin m → ℤ)
    (hg : ∀ v : Fin m, D.g v.castSucc = foldr_update (cs v)) (hgl : D.g (Fin.last m) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty)
    (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ} (hT : 1 ≤ T)
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_log_card_bound_5 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.approximation_sequence y R B e) (hy0 : y.step_mean = 0) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : 2 * (D.total_rank_sum : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.weight_exception_sum_bound ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_embedding P cs v) = w.A.field_map P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.field_map P (D.z (Fin.last m)) →
        b ≤ inner_product_form (limit_of_frobenius_twists (P : ℕ) (insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P cs))) z
          ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) (w.A.field_map P y))
    (hε : ε + energy_bound_upper w D T / (K * ω.Λ) + (energy_bound_lower w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.total_rank_sum * K) * norm_from_origin y - ((norm_from_origin (D.mk_step_function_data.support_pair ((s : ℚ), 1)) + norm_from_origin y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) y := by
  classical
  set c : ℝ := -∑ v, (D.z v).step_mean with hc
  have rat_diagram_bound := is_rat_approximation_bound w D cs hg hgl hfin hT nonvanishing_log_representation s hs h_log_card_bound_5
  have hx : w.approximation_sequence ((D.mk_step_function_data.support_pair ((s : ℚ), 1)).translate_step c) (2 * (D.total_rank_sum : ℝ)) (energy_bound_lower w D T) 0 :=
    ⟨_, rat_diagram_bound, (dist_self _).le⟩
  have box_extension_bound := dist_bound_via_injective_embedding w ω D cs hg hgl hfin hT nonvanishing_log_representation s hK
  have hM := prime_weight_structure.weight_exception_sum_bound.and_complexity ω h box_extension_bound
  have hb : ω.weight_exception_sum_bound (ε + energy_bound_upper w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.total_rank_sum * K) * norm_from_origin y ≤ inner_product_form (w.A.field_map P ((D.mk_step_function_data.support_pair ((s : ℚ), 1)).translate_step c)) (w.A.field_map P y) := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, ideal_restriction_norm_bound⟩, hnr⟩
    have h_main_bound_3 : w.A.field_map P ((D.mk_step_function_data.support_pair ((s : ℚ), 1)).translate_step c) =
        (w.A.field_map P (D.mk_step_function_data.support_pair ((s : ℚ), 1))).translate_step c :=
      step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp [matroid_structure_entropy_decomposition_determinant_3.field_map])
    rw [h_main_bound_3, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, (restriction_preserves_invariants P y).1, hy0, mul_zero, add_zero]
    have hnd := snoc_infinity_injective P hinj
    let z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F :=
      Function.extend (int_to_onepoint_extend P cs) (fun v => w.A.field_map P (D.z v)) 0
    have hzI : ∀ v, z (int_to_onepoint_extend P cs v) = w.A.field_map P (D.z v) := fun v => hnd.extend_apply _ _ v
    have hz : ∀ v, z (int_to_onepoint_embedding P cs v) = w.A.field_map P (D.z v.castSucc) := by
      intro v; simpa [int_to_onepoint_extend] using hzI v.castSucc
    have hzi : z OnePoint.infty = w.A.field_map P (D.z (Fin.last m)) := by
      simpa [int_to_onepoint_extend] using hzI (Fin.last m)
    have h1 := ideal_restriction_norm_bound z hz hzi
    have h2 := hnr hinj hsne z hz hzi
    have hdist := Real.abs_le_sqrt h2
    rw [abs_of_nonneg dist_nonneg] at hdist
    have h3 := cross_inner_product_approx (w.A.field_map P y) (w.A.field_map P (D.mk_step_function_data.support_pair ((s : ℚ), 1)))
      (limit_of_frobenius_twists (P : ℕ) (insert OnePoint.infty (Finset.univ.image (int_to_onepoint_embedding P cs))) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, inner_symm_normed_cone_structure (w.A.field_map P y), inner_symm_normed_cone_structure (w.A.field_map P y)] at h3
    have h4 := mul_le_mul_of_nonneg_left hdist (norm_nonneg_normed_cone_structure_3 y)
    have h5 := (abs_le.mp h3).1
    nlinarith [h1, h4, h5]
  have hB0 : 0 ≤ B := by
    obtain ⟨y₀, hy₀, -⟩ := hy
    exact (entropy_structure.nonneg_D_when_N_zero w.d hy₀.fin).trans hy₀.ht
  have hF0 : 0 ≤ energy_bound_lower w D T := (entropy_structure.nonneg_D_when_N_zero w.d rat_diagram_bound.fin).trans rat_diagram_bound.ht
  have hS0 : 0 ≤ S := by have := Nat.cast_nonneg (α := ℝ) D.total_rank_sum; linarith
  have h_compact : 0 < K * ω.Λ := mul_pos hK ω.h_lambda_positive
  have log_height_bound : 0 ≤ (energy_bound_lower w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) := by
    apply div_nonneg _ h_compact.le
    have : 0 ≤ 2000 * S * (2 * S / δ) := by positivity
    linarith
  have epsilon_minus_one_mem : ε + energy_bound_upper w D T / (K * ω.Λ) < 1 := by linarith
  have hD := spectral_character_approximation.global_zeta_properties.inner_product_triangle_bound.triangle_inequality_bound_inner_product_triangle_bound w hx hy hδ hS hS' hK ω hb epsilon_minus_one_mem hε
  rw [zero_add, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, hy0, mul_zero, add_zero] at hD
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have hsq : norm_from_origin ((D.mk_step_function_data.support_pair ((s : ℚ), 1)).translate_step c) ^ 2 ≤ norm_from_origin (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ^ 2 := by
    rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, rat_diagram_bound.mean, mul_zero, add_zero,
      entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum D hp0]
    nlinarith [sq_nonneg c]
  have hnx : norm_from_origin ((D.mk_step_function_data.support_pair ((s : ℚ), 1)).translate_step c) ≤ norm_from_origin (D.mk_step_function_data.support_pair ((s : ℚ), 1)) := by
    nlinarith [norm_nonneg_normed_cone_structure_3 ((D.mk_step_function_data.support_pair ((s : ℚ), 1)).translate_step c), norm_nonneg_normed_cone_structure_3 (D.mk_step_function_data.support_pair ((s : ℚ), 1))]
  have he0 : 0 ≤ e := by obtain ⟨y₀, -, hy₀⟩ := hy; exact dist_nonneg.trans hy₀
  have h_e_eq_zero : 0 ≤ 2 * (e + 4 * δ) + √(8 * S * K) := by have := Real.sqrt_nonneg (8 * S * K); nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hnx h_e_eq_zero]

end spectral_character_approximation.global_zeta_properties.symplectic_adic_approximation
