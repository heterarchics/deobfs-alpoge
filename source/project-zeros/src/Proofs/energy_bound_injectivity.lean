module

public import Proofs.large_sieve_inequality
public import Proofs.norm_transfer_embedding
public import Proofs.inner_product_triangle_bound
public import Proofs.equidistribution_approximation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.scalar_map_padic_val_property

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding

def energy_bound_upper (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (T : ℝ) : ℝ :=
  2 * D.total_rank_sum * (∑ v, w.d.D (D.z v) + 2000 * (D.total_rank_sum : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.total_rank_sum)))

def energy_bound_lower (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (T : ℝ) : ℝ :=
  ∑ v, w.d.D (D.z v) + (D.total_rank_sum : ℝ) ^ 2 * T ^ 2 + 2000 * (D.total_rank_sum : ℝ) ^ 2 * (T ^ 2 + Real.log (2 * D.total_rank_sum))

private theorem zmod_injective_lift_to_algebraic_closure (P : Nat.Primes) {a b : ℤ} (h : (a : ZMod P) ≠ (b : ZMod P)) :
    (a : algebraic_closure_zmod P) ≠ (b : algebraic_closure_zmod P) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  intro hab
  apply h
  apply (algebraMap (ZMod P) (algebraic_closure_zmod P)).injective
  simpa [map_intCast] using hab

private theorem injective_family_mod_p (P : Nat.Primes) {m : ℕ} {cs : Fin m → ℤ}
    (hinj : Function.Injective (fun v => (cs v : ZMod P))) : Function.Injective (int_to_onepoint_embedding P cs) := by
  intro a b hab
  by_contra kernel_nonzero_2
  exact zmod_injective_lift_to_algebraic_closure P (fun h => kernel_nonzero_2 (hinj h)) (OnePoint.coe_injective hab)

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

open Classical in
theorem distance_bound_mod_p (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = foldr_update (cs v)) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ}
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) {K : ℝ} (hK : 0 < K) :
    ω.weight_exception_sum_bound (energy_bound_upper w D T / (K * ω.Λ)) fun P =>
      Function.Injective (fun v => (cs v : ZMod P)) → (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) →
      ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_embedding P cs v) = w.A.field_map P (D.z v)) →
        dist (w.A.field_map P (D.mk_step_function_data.support_pair ((s : ℚ), 1)))
          (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P cs)) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ^ 2 ≤
            4 * D.total_rank_sum * K := by
  classical
  obtain ⟨E, hE, h_cond, one_le_h, h_log_h_le_t_sq⟩ := exists_matrix_with_log_bound w D cs hg hfin nonvanishing_log_representation
  subst hE
  obtain ⟨energy_minus_max_def, h_approx_sieve, hsum, h_main_bound_3⟩ := w.f_prime_additive.goodReduction E
  have hbound : ∑ P ∈ ω.S, energy_minus_max_def P * Real.log P ≤ energy_bound_upper w E.tomatrix_step_function_data_structure T := by
    refine (hsum ω.S).trans ?_
    unfold energy_bound_upper
    have h2 := scaled_log_bound_energy_bounds_and_injectivity (R := E.total_rank_sum) one_le_h h_log_h_le_t_sq
    have h3 : 0 ≤ 2 * (E.total_rank_sum : ℝ) * 2000 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    nlinarith [h4]
  have hM := prime_weight_structure.from_weighted_log_bound ω energy_minus_max_def h_approx_sieve hK hbound
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hM le_rfl ?_
  intro P _ hPK hinj hsne z hz
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hnd := injective_family_mod_p P hinj
  have height_bound_bilinear : ∀ v, matrix_linear_form_apply (E.parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (int_to_onepoint_embedding P cs v)) = 0 := by
    intro v
    simp [matrix_linear_form_apply, h_cond v, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, int_to_onepoint_embedding]
  have h_s_q_le_eta : ∀ v, s ≠ cs v := fun v h => hsne v (by rw [h])
  obtain ⟨E', h_k_exists_2⟩ := E.exists_reduction_mod_prime_submodule_elimination_and_entropy_3 P (pairwise_coprime_mod_p E P (int_to_onepoint_embedding P cs) hnd height_bound_bilinear)
  have h1 : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P cs)) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
      E'.mk_step_function_data.support_pair (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) := by
    refine zeta_equals_divisor_eval_general (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P cs)) z _ E' (int_to_onepoint_embedding P cs) ?_ ?_ ?_
    · intro v; simp
    · intro v
      have := height_bound_bilinear v
      simp only [matrix_linear_form_apply] at this
      simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_k_exists_2.1 v, matrix_map_int_to_ring, Matrix.map_apply]
      exact this
    · intro v; rw [h_k_exists_2.2.1 v, hz v]
  have h_y_bound_2 : E'.twisted_all_steps_in_complement (((s, (1 : ℤ)) : ℤ × ℤ).1, ((s, (1 : ℤ)) : ℤ × ℤ).2) := by
    refine ⟨by simp [Prod.ext_iff], fun v => ?_⟩
    intro h'
    apply zmod_injective_lift_to_algebraic_closure P (fun h => hsne v h.symm)
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_k_exists_2.1 v, matrix_map_int_to_ring, Matrix.map_apply, h_cond v] at h'
    simp at h'
    linear_combination h'
  have hd := (h_main_bound_3 P E' h_k_exists_2).2 (s, 1) h_y_bound_2
  have hq : int_pair_to_rat_pair (s, 1) = ((s : ℚ), 1) := by simp [int_pair_to_rat_pair]
  rw [hq, ← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E.tomatrix_step_function_data_structure (diagram_rational_point_property E.tomatrix_step_function_data_structure cs hg s h_s_q_le_eta)] at hd
  have existence_special_eigenvector : matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) = ((s : algebraic_closure_zmod P), 1) := by simp [matrix_step_filtration_foundations.def_height_bounds_and_constructions_3]
  have twisted_in_complement : E'.twisted_all_steps_in_complement ((s : algebraic_closure_zmod P), 1) := by simpa using h_y_bound_2
  rw [h1, existence_special_eigenvector, matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid E' twisted_in_complement]
  have hd' : dist (w.A.field_map P (E.tomatrix_step_function_data_structure.mk_step_function_data.support_pair ((s : ℚ), 1))) (E'.support_pair ((s : algebraic_closure_zmod P), 1)) ^ 2 ≤
      4 * E.total_rank_sum * energy_minus_max_def P := by simpa using hd
  refine hd'.trans ?_
  have := h_approx_sieve P
  have h_matrix_eq : (0 : ℝ) ≤ 4 * E.total_rank_sum := by positivity
  nlinarith [hPK.le]

theorem is_rat_diagram_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = foldr_update (cs v)) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ}
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_log_card_bound_5 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (h_sieve_weight_2 : ∑ v, (D.z v).step_mean = 0) :
    IsRat w.d (D.mk_step_function_data.support_pair ((s : ℚ), 1)) D.total_rank_sum (energy_bound_lower w D T) := by
  obtain ⟨E, hE, h_cond, one_le_h, h_log_h_le_t_sq⟩ := exists_matrix_with_log_bound w D cs hg hfin nonvanishing_log_representation
  subst hE
  have hoff := diagram_rational_point_property E.tomatrix_step_function_data_structure cs hg s hs
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := hoff.1
  refine ⟨matroid_structure_entropy_decomposition_determinant_3.mass_evaluation_preserves_property E.tomatrix_step_function_data_structure E.fin hp0, ?_, ?_, ?_⟩
  · rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum E.tomatrix_step_function_data_structure hp0]; exact h_sieve_weight_2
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

theorem evaluation_form_invariant_under_reindexing (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) (Y : (w.core P).W'.M.F) :
    inner_product_form (fibonacci_map_zmod_p (P : ℕ) C Z r) Y = inner_product_form (limit_of_frobenius_twists (P : ℕ) (C.map (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)))
      (fun t => (w.core P).core_morphism_map (Z (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)) t)))
        (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) r)) ((w.core P).core_morphism_map Y) := by
  rw [← ((w.core P).embedding_preserves_gram_and_norm (fibonacci_map_zmod_p (P : ℕ) C Z r) Y).1]
  unfold fibonacci_map_zmod_p Core.core_morphism_map
  rw [commorphism_preserves_weighted_sum]

open Classical in
theorem main_inequality_bound_energy_bounds_and_injectivity (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {m : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M m) (cs : Fin m → ℤ)
    (hg : ∀ v, D.g v = foldr_update (cs v)) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T : ℝ}
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) (s : ℤ) (hs : ∀ v, s ≠ cs v)
    (h_log_card_bound_5 : Real.log (1 + |(s : ℝ)|) ≤ T ^ 2) (h_sieve_weight_2 : ∑ v, (D.z v).step_mean = 0)
    {y : w.A.M.F} {R B e : ℝ} (hy : w.approximation_sequence y R B e) {δ S K ε b : ℝ} (hδ : 0 < δ)
    (hS : (D.total_rank_sum : ℝ) + 2 * δ ≤ S) (hS' : R + 2 * δ ≤ S) (hK : 0 < K)
    (h : ω.weight_exception_sum_bound ε fun P => Function.Injective (fun v => (cs v : ZMod P)) ∧ (∀ v, (cs v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_embedding P cs v) = w.A.field_map P (D.z v)) →
        b ≤ inner_product_form (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P cs)) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) (w.A.field_map P y))
    (hε : ε + energy_bound_upper w D T / (K * ω.Λ) + (energy_bound_lower w D T + B + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - √(4 * D.total_rank_sum * K) * norm_from_origin y - ((norm_from_origin (D.mk_step_function_data.support_pair ((s : ℚ), 1)) + norm_from_origin y) * (2 * (e + 4 * δ) + √(8 * S * K)) +
      (2 * (e + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) y := by
  classical
  have rat_diagram_bound := is_rat_diagram_bound w D cs hg hfin nonvanishing_log_representation s hs h_log_card_bound_5 h_sieve_weight_2
  have hx : w.approximation_sequence (D.mk_step_function_data.support_pair ((s : ℚ), 1)) D.total_rank_sum (energy_bound_lower w D T) 0 := ⟨_, rat_diagram_bound, by simp⟩
  have box_extension_bound := distance_bound_mod_p w ω D cs hg hfin nonvanishing_log_representation s hK
  have hM := prime_weight_structure.weight_exception_sum_bound.and_complexity ω h box_extension_bound
  have hb : ω.weight_exception_sum_bound (ε + energy_bound_upper w D T / (K * ω.Λ)) fun P =>
      b - √(4 * D.total_rank_sum * K) * norm_from_origin y ≤ inner_product_form (w.A.field_map P (D.mk_step_function_data.support_pair ((s : ℚ), 1))) (w.A.field_map P y) := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω hM le_rfl ?_
    rintro P - ⟨⟨hinj, hsne, ideal_restriction_norm_bound⟩, hnr⟩
    have hnd := injective_family_mod_p P hinj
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
  rw [zero_add] at hD
  linarith [hD]

end spectral_character_approximation.global_zeta_properties.scalar_map_padic_val_property
