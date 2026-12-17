module

public import Proofs.node_poly_submodule_lift
public import Proofs.shear_matrix_node_polynomials
public import Proofs.entropy_distance_bounds_4
public import Proofs.step_projection_volume
public import Proofs.step_function_transforms

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

def one_point_to_symmetric_matrix (x : OnePoint ℤ) : Matrix (Fin 2) (Fin 2) ℤ := x.elim !![0, 1; -1, 0] foldr_update

private def bool_case_object (s : ℤ) (x : OnePoint ℤ) : ℤ := x.elim 1 (fun c => c - s)

private def product_shifted_values {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) : ℤ := ∏ v, bool_case_object s (node v)

private def quotient_shifted_product {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) : ℤ :=
  (node v).elim 0 (fun c => product_shifted_values node s / (c - s))

private def combined_subspace (s M : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![(s : ℚ), (M : ℚ); 1, 0]

private lemma first_row_dot_product_identity (x : OnePoint ℤ) (s : ℤ) :
    (matrix_map_int_to_ring ℚ (one_point_to_symmetric_matrix x)) 0 0 * (s : ℚ) + (matrix_map_int_to_ring ℚ (one_point_to_symmetric_matrix x)) 0 1 * 1 = x.elim 1 (fun c => ((s - c : ℤ) : ℚ)) := by
  induction x using OnePoint.rec with
  | infty => simp [one_point_to_symmetric_matrix, matrix_map_int_to_ring]
  | coe c => simp [one_point_to_symmetric_matrix, matrix_map_int_to_ring, foldr_update]; ring

private lemma component_T_nonzero {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : matroid_structure_entropy_decomposition_determinant_3} (E : bounded_matrix_family A k)
    (h_cond : ∀ v, E.parameterized_level_map v = one_point_to_symmetric_matrix (node v)) (hoff : E.twisted_all_steps_in_complement ((s : ℚ), 1)) (v : Fin k) : bool_case_object s (node v) ≠ 0 := by
  have h := hoff.2 v
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, E.cast v, h_cond v] at h
  simp only at h
  rw [first_row_dot_product_identity] at h
  induction hx : node v using OnePoint.rec with
  | infty => simp [bool_case_object]
  | coe c =>
    rw [hx] at h
    simp only [bool_case_object, OnePoint.elim_some] at h ⊢
    intro h0
    apply h
    have : s - c = 0 := by omega
    simp [this]

private lemma product_nonzero_pullback_submodule_and_distance_bounds {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) {A : matroid_structure_entropy_decomposition_determinant_3} (E : bounded_matrix_family A k)
    (h_cond : ∀ v, E.parameterized_level_map v = one_point_to_symmetric_matrix (node v)) (hoff : E.twisted_all_steps_in_complement ((s : ℚ), 1)) : product_shifted_values node s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => component_T_nonzero node s E h_cond hoff v

private lemma factor_divides_product {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (v : Fin k) (c : ℤ) (hc : node v = c) :
    c - s ∣ product_shifted_values node s := by
  have : bool_case_object s (node v) = c - s := by rw [hc]; rfl
  rw [← this]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ v)


private lemma quotient_map_injective_pullback_submodule_and_distance_bounds {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : product_shifted_values node s ≠ 0)
    (hinj : Function.Injective node) : Function.Injective (quotient_shifted_product node s) := by
  intro v w h
  apply hinj
  unfold quotient_shifted_product at h
  induction boolean_component_weight : node v using OnePoint.rec with
  | infty =>
    induction hw : node w using OnePoint.rec with
    | infty => rfl
    | coe c =>
      rw [boolean_component_weight, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := factor_divides_product node s w c hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [← h, mul_zero] at hq; exact absurd hq hM
  | coe c =>
    induction hw : node w using OnePoint.rec with
    | infty =>
      rw [boolean_component_weight, hw] at h
      simp only [OnePoint.elim_infty, OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := factor_divides_product node s v c boolean_component_weight
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      rw [hq, Int.mul_ediv_cancel_left _ hc] at h
      rw [h, mul_zero] at hq; exact absurd hq hM
    | coe c' =>
      rw [boolean_component_weight, hw] at h
      simp only [OnePoint.elim_some] at h
      obtain ⟨q, hq⟩ := factor_divides_product node s v c boolean_component_weight
      obtain ⟨q', hq'⟩ := factor_divides_product node s w c' hw
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have hc' : c' - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq'; exact hM hq'
      have e1 : product_shifted_values node s / (c - s) = q := by rw [hq, Int.mul_ediv_cancel_left _ hc]
      have e2 : product_shifted_values node s / (c' - s) = q' := by rw [hq', Int.mul_ediv_cancel_left _ hc']
      rw [e1, e2] at h
      subst h
      have zero_character_bounded_denominator : q ≠ 0 := by rintro h0; rw [h0, mul_zero] at hq; exact hM hq
      have : (c - s) * q = (c' - s) * q := by rw [← hq, ← hq']
      have := mul_right_cancel₀ zero_character_bounded_denominator this
      have : c = c' := by omega
      rw [this]

private lemma quotient_bounded_by_product_abs {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (hM : product_shifted_values node s ≠ 0) (v : Fin k) :
    |quotient_shifted_product node s v| ≤ ((product_shifted_values node s).natAbs : ℤ) := by
  unfold quotient_shifted_product
  induction boolean_component_weight : node v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some]
    obtain ⟨q, hq⟩ := factor_divides_product node s v c boolean_component_weight
    have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
    rw [hq, Int.mul_ediv_cancel_left _ hc, Int.natCast_natAbs, abs_mul]
    have : 1 ≤ |c - s| := Int.one_le_abs hc
    nlinarith [abs_nonneg q]

private lemma product_growth_bound_pullback_submodule_and_distance_bounds {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) : (((product_shifted_values node s).natAbs : ℤ) : ℝ) ≤ ((H : ℝ) + |(s : ℝ)|) ^ k := by
  have hz : ((product_shifted_values node s).natAbs : ℤ) ≤ ((H : ℤ) + |s|) ^ k := by
    rw [Int.natCast_natAbs, product_shifted_values, Finset.abs_prod]
    calc ∏ v, |bool_case_object s (node v)| ≤ ∏ _v : Fin k, ((H : ℤ) + |s|) := by
          gcongr with v _
          induction boolean_component_weight : node v using OnePoint.rec with
          | infty => simp [bool_case_object]; have : (1 : ℤ) ≤ H := by exact_mod_cast hH
                     linarith [abs_nonneg s]
          | coe c =>
            simp only [bool_case_object, OnePoint.elim_some]
            have := hn v c boolean_component_weight
            calc |c - s| ≤ |c| + |s| := abs_sub _ _
              _ ≤ _ := by linarith
      _ = _ := by simp
  have := (Int.cast_le (R := ℝ)).mpr hz
  simpa using this

private def extend_lattice_with_companion {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : bounded_matrix_family A k) (s M : ℤ) (hM : M ≠ 0) : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k where
  g v := E.g v * combined_subspace s M
  det v := by
    rw [Matrix.det_mul]
    refine mul_ne_zero (E.det v) ?_
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [combined_subspace, Matrix.det_fin_two_of] using hM'
  reduced_matrix_construction := by
    intro v w hvw h
    apply E.reduced_matrix_construction hvw
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    simp only [Matrix.mul_apply, Fin.sum_univ_two, combined_subspace, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val'] at h
    apply mul_left_cancel₀ hM'
    linear_combination -h
  z := E.z
  R := E.R
  int := E.int

private def lattice_from_injective_integer_map {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : bounded_matrix_family A k) (n : Fin k → ℤ) (hn : Function.Injective n) :
    bounded_matrix_family A k where
  g v := matrix_map_int_to_ring ℚ (foldr_update (n v))
  det v := by simp [matrix_map_int_to_ring, foldr_update, Matrix.det_fin_two]
  reduced_matrix_construction := by
    intro v w hvw h
    apply hn.ne hvw
    simp [matrix_map_int_to_ring, foldr_update] at h
    exact_mod_cast h.symm
  z := E.z
  R := E.R
  int := E.int
  parameterized_level_map v := foldr_update (n v)
  cast _ := rfl
  one v := by simp [foldr_update, Matrix.det_fin_two]
  fin := E.fin
  H := ∑ v, matrix_max_abs_entry (foldr_update (n v))
  bound v := Finset.single_le_sum (f := fun v => matrix_max_abs_entry (foldr_update (n v))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

private lemma evaluation_reduction_via_node {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : bounded_matrix_family A k) (node : Fin k → OnePoint ℤ) (s : ℤ)
    (hinj : Function.Injective node) (h_cond : ∀ v, E.parameterized_level_map v = one_point_to_symmetric_matrix (node v)) (hoff : E.twisted_all_steps_in_complement ((s : ℚ), 1)) :
    E.support_pair ((s : ℚ), 1) = (lattice_from_injective_integer_map E (quotient_shifted_product node s)
      (quotient_map_injective_pullback_submodule_and_distance_bounds node s (product_nonzero_pullback_submodule_and_distance_bounds node s E h_cond hoff) hinj)).support_pair (1, 0) := by
  have hM := product_nonzero_pullback_submodule_and_distance_bounds node s E h_cond hoff
  set E2 := lattice_from_injective_integer_map E (quotient_shifted_product node s) (quotient_map_injective_pullback_submodule_and_distance_bounds node s hM hinj) with implies_euclidean_plane
  have h_ker_bound_2 : E2.twisted_all_steps_in_complement ((1 : ℚ), 0) := ⟨by simp, fun v => by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, E2, lattice_from_injective_integer_map, matrix_map_int_to_ring, foldr_update]⟩
  rw [← E.tomatrix_step_function_data_structure.step_id_on_valid hoff, ← E2.tomatrix_step_function_data_structure.step_id_on_valid h_ker_bound_2]
  have det_bound_divisibility : (combined_subspace s (product_shifted_values node s)).det ≠ 0 := by
    have hM' : (product_shifted_values node s : ℚ) ≠ 0 := by exact_mod_cast hM
    simpa [combined_subspace, Matrix.det_fin_two_of] using hM'
  have h2 := matrix_step_filtration_foundations.transforms_under_matrix E.tomatrix_step_function_data_structure (extend_lattice_with_companion E s (product_shifted_values node s) hM) (combined_subspace s (product_shifted_values node s)) det_bound_divisibility
    (fun v => rfl) rfl ((1 : ℚ), 0)
  have hg : ∀ v, ∃ c : ℚ, E2.g ((Function.Embedding.refl (Fin k)) v) 0 =
      c • (extend_lattice_with_companion E s (product_shifted_values node s) hM).g v 0 := by
    intro v
    simp only [Function.Embedding.refl_apply]
    induction boolean_component_weight : node v using OnePoint.rec with
    | infty =>
      refine ⟨1, ?_⟩
      ext j
      fin_cases j <;> simp [E2, lattice_from_injective_integer_map, extend_lattice_with_companion, E.cast v, h_cond v, boolean_component_weight, one_point_to_symmetric_matrix, quotient_shifted_product, combined_subspace, matrix_map_int_to_ring, foldr_update,
        Matrix.mul_apply, Fin.sum_univ_two]
    | coe c =>
      obtain ⟨q, hq⟩ := factor_divides_product node s v c boolean_component_weight
      have hc : c - s ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hM hq
      have alg_hom_result : quotient_shifted_product node s v = q := by simp [quotient_shifted_product, boolean_component_weight, hq, Int.mul_ediv_cancel_left _ hc]
      have eval2_homogeneous_scaling_compatible_embedding_lifting : ((s : ℚ) - c) ≠ 0 := by
        intro h0; apply hc; have : (c : ℚ) - s = 0 := by linarith
        exact_mod_cast this
      refine ⟨1 / ((s : ℚ) - c), ?_⟩
      ext j
      fin_cases j
      · simp [E2, lattice_from_injective_integer_map, extend_lattice_with_companion, E.cast v, h_cond v, boolean_component_weight, one_point_to_symmetric_matrix, combined_subspace, matrix_map_int_to_ring, foldr_update,
          Matrix.mul_apply, Fin.sum_univ_two]
        field_simp
        ring
      · simp [E2, lattice_from_injective_integer_map, extend_lattice_with_companion, E.cast v, h_cond v, boolean_component_weight, one_point_to_symmetric_matrix, combined_subspace, matrix_map_int_to_ring, foldr_update,
          Matrix.mul_apply, Fin.sum_univ_two, alg_hom_result, hq]
        field_simp
        ring
  have h3 := matrix_step_filtration_foundations.shift_under_embedding (extend_lattice_with_companion E s (product_shifted_values node s) hM) E2.tomatrix_step_function_data_structure (Function.Embedding.refl _)
    (fun _ => 0) hg (fun v => by simp [E2, lattice_from_injective_integer_map, extend_lattice_with_companion]) (fun w hw => absurd ⟨w, rfl⟩ hw)
    ((1 : ℚ), 0) 1 one_ne_zero
  simp only [one_smul, Finset.sum_const_zero, Int.cast_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h3
  rw [h3, h2]
  simp [combined_subspace]

private lemma log_numerator_bound_pullback_submodule_and_distance_bounds {k : ℕ} (node : Fin k → OnePoint ℤ) (s : ℤ) (H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H)
    (hn : ∀ v (c : ℤ), node v = c → |c| ≤ H) (hM : product_shifted_values node s ≠ 0) :
    Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) ≤ 2 * k * Real.log (2 * H + |(s : ℝ)|) := by
  have hb := product_growth_bound_pullback_submodule_and_distance_bounds node s H hH hn
  push_cast at hb
  have h_apply_3 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set X : ℝ := 2 * H + |(s : ℝ)| with hX
  have hX2 : 2 ≤ X := by have := abs_nonneg (s : ℝ); linarith
  have hpos : (0 : ℝ) < 2 * ((product_shifted_values node s).natAbs : ℝ) := by
    have : (0 : ℝ) < ((product_shifted_values node s).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hM
    linarith
  have h1 : ((product_shifted_values node s).natAbs : ℝ) ≤ X ^ k := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (show (H : ℝ) + |(s : ℝ)| ≤ X by linarith) k)
    simpa using hb
  have h2 : 2 * ((product_shifted_values node s).natAbs : ℝ) ≤ X ^ (2 * k) := by
    calc 2 * ((product_shifted_values node s).natAbs : ℝ) ≤ X * X ^ k := by nlinarith [pow_pos (by linarith : (0 : ℝ) < X) k]
      _ = X ^ (k + 1) := by ring
      _ ≤ X ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by  omega)
  calc Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) ≤ Real.log (X ^ (2 * k)) := Real.log_le_log hpos h2
    _ = 2 * k * Real.log X := by rw [Real.log_pow]; push_cast; ring

theorem main_height_inequality_pullback_submodule_and_distance_bounds : ∃ C : ℝ, ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (E : bounded_matrix_family A k) (node : Fin k → OnePoint ℤ)
    (H R : ℕ) (s : ℤ), 1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v (c : ℤ), node v = c → |c| ≤ H) →
    (∀ v, E.parameterized_level_map v = one_point_to_symmetric_matrix (node v)) → (∀ v, E.R v = R) → 1 ≤ R → E.twisted_all_steps_in_complement ((s : ℚ), 1) →
      d.D (E.support_pair ((s : ℚ), 1)) ≤ ∑ v, d.D (E.z v) +
        C * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, norm_from_origin (E.z v) ^ 2 + C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C0, valuation_compat_3⟩ := distance_bound_general_radius
  refine ⟨2 * |C0|, ?_⟩
  intro A d k E node H R s hk hinj hH hn h_cond hR hR1 hoff
  have hM := product_nonzero_pullback_submodule_and_distance_bounds node s E h_cond hoff
  have coeff_zero_injective := quotient_map_injective_pullback_submodule_and_distance_bounds node s hM hinj
  have hM1 : 1 ≤ (product_shifted_values node s).natAbs := Int.natAbs_pos.mpr hM
  have hb := valuation_compat_3 A d k (lattice_from_injective_integer_map E (quotient_shifted_product node s) coeff_zero_injective) (quotient_shifted_product node s) (product_shifted_values node s).natAbs R hk coeff_zero_injective hM1
    (fun v => quotient_bounded_by_product_abs node s hM v) (fun _ => rfl) hR hR1
  rw [evaluation_reduction_via_node E node s hinj h_cond hoff]
  have hL := log_numerator_bound_pullback_submodule_and_distance_bounds node s H hk hH hn hM
  have hN : 0 ≤ ∑ v, norm_from_origin (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have l_pos : 0 ≤ Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((product_shifted_values node s).natAbs : ℝ) := by exact_mod_cast hM1
    linarith
  have transition_matrix_existence : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have r_nonneg : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hLr : 0 ≤ Real.log (2 * k * R) := by
    apply Real.log_nonneg
    nlinarith
  have t1 : C0 * k * Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2 ≤
      2 * |C0| * k ^ 2 * Real.log (2 * H + |(s : ℝ)|) * ∑ v, norm_from_origin (E.z v) ^ 2 := by
    have a1 : C0 * k * Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2 ≤
        |C0| * (k * Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2) := by
      have hp : 0 ≤ (k : ℝ) * Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2 := by
        positivity
      calc _ = C0 * ((k : ℝ) * Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C0) hp
    have a2 : (k : ℝ) * Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2 ≤
        k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, norm_from_origin (E.z v) ^ 2 := by gcongr
    calc _ ≤ |C0| * (k * Real.log (2 * ((product_shifted_values node s).natAbs : ℝ)) * ∑ v, norm_from_origin (E.z v) ^ 2) := a1
      _ ≤ |C0| * (k * (2 * k * Real.log (2 * H + |(s : ℝ)|)) * ∑ v, norm_from_origin (E.z v) ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : C0 * k * R * Real.log (2 * k * R) ≤ 2 * |C0| * k * R * Real.log (2 * k * R) := by
    have : C0 ≤ 2 * |C0| := by linarith [le_abs_self C0, abs_nonneg C0]
    have hp : 0 ≤ (k : ℝ) * R * Real.log (2 * k * R) := by positivity
    nlinarith
  have e1 : ∑ v, d.D ((lattice_from_injective_integer_map E (quotient_shifted_product node s) coeff_zero_injective).z v) = ∑ v, d.D (E.z v) := rfl
  have e2 : ∑ v, norm_from_origin ((lattice_from_injective_integer_map E (quotient_shifted_product node s) coeff_zero_injective).z v) ^ 2 = ∑ v, norm_from_origin (E.z v) ^ 2 := rfl
  rw [e1, e2] at hb
  linarith

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights
