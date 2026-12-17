module
public import Proofs.energy_function_decay
public import Proofs.house_bound_determinant
public import Proofs.matrix_entropy_bounds
public import Proofs.log_scaled_upper_bounds
public import Proofs.matrix_map_height
public import Proofs.submodule_rank_invariance
public import Proofs.trace_house_bound
public import Proofs.step_infimum_distance_metric
public import Proofs.matrix_vector_submodule_actions
public import Proofs.subadditive_boundedness
public import Proofs.matrix_map_submodule_elimination

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

namespace local_height_difference_bounds

theorem map_commutes_with_ring_hom_reduction_valuation_and_height_bounds {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (matrix_step_filtration_foundations.row_vector_from_pair x e).map φ = matrix_step_filtration_foundations.row_vector_from_pair (φ x.1, φ x.2) e := by
  ext i j
  simp [matrix_step_filtration_foundations.row_vector_from_pair, map_mul, map_pow]

theorem local_height_difference_bound (q : place_type_measure_minkowski_constructions L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.sub_module_closure_inductive X)
    (t : Matrix κ' κ (𝓞 L)) :
    finite_strict_complete_distance.is_pow_of_succ (X.map (toF t)) - finite_strict_complete_distance.is_pow_of_succ (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) ≤
      ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t X).toReal := by
  have hle := (h.res q).image_map_matrix_compatibility t X
  have hc := (h.res q).matrix_sub_property_2 t X
  have hE : h.A.total_log_prime_weighted_measure (basis_matrix_lift h.ω t) (h.e κ X) ≠ ∞ := matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 _ (h.e_of_wide_module_is_full _ hX)
  have kernel_nonzero_2 : (h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t X ≠ ∞ := by
    have h1 := h.quadratic_form_expansion_commutator_idempotent_and_matrix_bounds q.1.P {q} (by simp) t X
    rw [Finset.sum_singleton] at h1
    exact ne_top_of_le_ne_top (matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite (ℓ := q.1.P) hE) h1
  rw [← (h.res q).preserves_lattice_configuration_box_element (X.map (toF t))]
  have heq : finite_strict_complete_distance.is_pow_of_succ (M := (h.A.res q.1.P).M) ((h.res q).red (X.map (toF t))) -
      finite_strict_complete_distance.is_pow_of_succ (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) =
      ((h.A.res q.1.P).M.rel ((h.res q).red (X.map (toF t))) (((h.res q).red X).map (t.map q.1.ι))).toReal := by
    rw [finite_strict_complete_distance.rel_toReal_eq_rel, valued_lattice.rel, inf_eq_right.2 hle, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
  rw [heq]
  exact ENNReal.toReal_mono kernel_nonzero_2 hc

theorem summed_local_height_bound {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.sub_module_closure_inductive X)
    (t : Matrix κ' κ (𝓞 L)) (s : Finset (place_type_measure_minkowski_constructions L)) :
    ∑ q ∈ s, ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t X).toReal * h.normalized_log_norm_field_ext_galois_submodule q ≤
      h.A.delta_i (basis_matrix_lift h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE : h.A.total_log_prime_weighted_measure (basis_matrix_lift h.ω t) (h.e κ X) ≠ ∞ := matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 _ (h.e_of_wide_module_is_full _ hX)
  have last_component_7 : ∀ P : Nat.Primes, ∑ q ∈ s.filter (fun q => q.1.P = P), ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t X).toReal ≤
      h.A.local_relative_measure P (basis_matrix_lift h.ω t) (h.e κ X) := by
    intro P
    have h1 := h.quadratic_form_expansion_commutator_idempotent_and_matrix_bounds P (s.filter (fun q => q.1.P = P)) (fun q hq => (Finset.mem_filter.1 hq).2) t X
    have kernel_nonzero_2 : h.A.prime_local_relation_measure P (basis_matrix_lift h.ω t) (h.e κ X) ≠ ∞ := matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite (ℓ := P) hE
    have hfin : ∀ q ∈ s.filter (fun q => q.1.P = P), (h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t X ≠ ∞ := fun q hq =>
      ne_top_of_le_ne_top kernel_nonzero_2 (le_trans (Finset.single_le_sum (f := fun q => (h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t X)
        (fun _ _ => bot_le) hq) h1)
    rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono kernel_nonzero_2 h1
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have log_height_bound : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.local_relative_measure ℓ (basis_matrix_lift h.ω t) (h.e κ X) := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) (by rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]; exact ENNReal.toReal_nonneg)
  calc ∑ q ∈ s, ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t X).toReal * h.normalized_log_norm_field_ext_galois_submodule q
      = ∑ P ∈ s.image (fun q => q.1.P), ∑ q ∈ s.filter (fun q => q.1.P = P),
          ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t X).toReal * h.normalized_log_norm_field_ext_galois_submodule q :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) _).symm
    _ = ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) *
          (∑ q ∈ s.filter (fun q => q.1.P = P), ((h.block_diagonal_matrix_house_bound_infrastructure q).delta_i t X).toReal) / Fintype.card h.D := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hP := (Finset.mem_filter.1 hq).2
        simp only [Ext.normalized_log_norm_field_ext_galois_submodule, hP]
        ring
    _ ≤ ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.local_relative_measure P (basis_matrix_lift h.ω t) (h.e κ X) /
          Fintype.card h.D := by
        refine Finset.sum_le_sum fun P _ => ?_
        gcongr
        exact last_component_7 P
    _ = (∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.local_relative_measure P (basis_matrix_lift h.ω t) (h.e κ X)) /
          Fintype.card h.D := (Finset.sum_div _ _ _).symm
    _ ≤ h.A.delta_i (basis_matrix_lift h.ω t) (h.e κ X) / Fintype.card h.D := by
        gcongr
        exact (matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times hE).sum_le_tsum _ (fun ℓ _ => log_height_bound ℓ)

theorem log_inequality_bound_log_real_inequality_bounds {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have height_bound_10 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have h_norm_sq_bound_9 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have nonvanishing_log_representation : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [h_norm_sq_bound_9]; exact Real.log_le_log (by positivity) hsq
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) nonvanishing_log_representation h_log_nonneg_59 (by positivity)

theorem real_inequality_bound_log_real_inequality_bounds {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have h_last_bound_3 : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have derivation_valuation_transfer_from_hypotheses : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg derivation_valuation_transfer_from_hypotheses hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h_last_bound_3 hn2) derivation_valuation_transfer_from_hypotheses
  have h_lower_bound_9 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right h_lower_bound_9 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have choice_2_aI1_n1_le_k0_2T : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have choice_a_n1_bound : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have h_triple_2 : 0 ≤ n * l := mul_nonneg (by linarith) h_last_bound_3
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end local_height_difference_bounds

namespace local_height_difference_bounds

theorem exists_height_constant : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (Hp : ℕ), 1 ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.total_rank_sum → -h.normalized_degree (E.full_convolution_bound e e) ≤ scaled_energy_function h c E Hp := by
  obtain ⟨c1, hc1, directed_by_r⟩ := energy_decrease_bound h
  obtain ⟨c2, norm_inv_two_complex_le_one, h_deformation⟩ := volume_decay_bound h
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hc3, h_length_bound⟩ := exists_nonneg_bound_for_energy h
  refine ⟨c1 + c2 + 2 * max 1 matrix_divisibility_implies_subspace_preservation, by linarith [le_max_left (1 : ℝ) matrix_divisibility_implies_subspace_preservation],
    fun {k} E Hp hHp e he1 e2_intertwining => ?_⟩
  have a1 := directed_by_r E e he1 e2_intertwining
  have a2 := h_deformation E e he1 e2_intertwining
  have a3 := h_length_bound E e he1 e2_intertwining
  have hR : (0 : ℝ) ≤ 2 * (E.total_rank_sum : ℝ) + 1 := by positivity
  have a_le_t_minus_invR_times_J_with_Q : (2 * (E.total_rank_sum : ℝ) + 1) * -h.normalized_degree (E.step_infimum_submodule e) ≤ (2 * (E.total_rank_sum : ℝ) + 1) * energy_plus_log_correction h matrix_divisibility_implies_subspace_preservation E :=
    mul_le_mul_of_nonneg_left a3 hR
  have ackermann_bound_by_A := energy_upper_bound_energy_function_bounds_and_decay h (c := matrix_divisibility_implies_subspace_preservation) E hHp
  have choice_2_aI1_n1_le_k0_2T := monotone_in_Hp h hc1 E hHp
  have choice_a_n1_bound := monotone_in_Hp h norm_inv_two_complex_le_one E hHp
  rw [← additive_in_c, ← additive_in_c]
  linarith

end local_height_difference_bounds

theorem exists_height_constant_pair : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.total_rank_sum → ∀ s : Finset (place_type_measure_minkowski_constructions L),
      ∑ q ∈ s, (finite_strict_complete_distance.is_pow_of_succ ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) -
        finite_strict_complete_distance.is_pow_of_succ (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.full_convolution_bound e e)).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e))) * h.normalized_log_norm_field_ext_galois_submodule q ≤
        scaled_energy_function h c E Hp := by
  obtain ⟨supported_by_K_only, supported_by_k_3, hreg⟩ := trace_house_bound.matrix_to_vector_house_bound h
  obtain ⟨four_element_fin_vector, h_c_sq_bound, hneg⟩ := local_height_difference_bounds.exists_height_constant h
  have moller_character_formula : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have spec_map_comp_eq : 0 ≤ Real.log supported_by_K_only := Real.log_nonneg supported_by_k_3
  refine ⟨2 * Real.log supported_by_K_only + 8 * Real.log (Fintype.card h.D) + 10 + four_element_fin_vector, by linarith,
    fun {k} E p Hp _ hHp h1 h2 e he1 e2_intertwining s => ?_⟩
  have hw : h.W.sub_module_closure_inductive (E.full_convolution_bound e e) := (E.tomatrix_step_function_data_structure.unit_step_membership (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := matrix_step_filtration_foundations.row_vector_from_pair p e
  have htF : (toF t : Matrix Unit (Fin e) L) = matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, matrix_step_filtration_foundations.row_vector_from_pair]
  have hcol : ∑ q ∈ s, (finite_strict_complete_distance.is_pow_of_succ ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) -
        finite_strict_complete_distance.is_pow_of_succ (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.full_convolution_bound e e)).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e))) * h.normalized_log_norm_field_ext_galois_submodule q ≤
      h.A.delta_i (basis_matrix_lift h.ω t) (h.e (Fin e) (E.full_convolution_bound e e)) / Fintype.card h.D := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (local_height_difference_bounds.summed_local_height_bound h (E.full_convolution_bound e e) hw t s)
    have hwt : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule q := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have card_le_t : t.map q.1.ι = matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e := local_height_difference_bounds.map_commutes_with_ring_hom_reduction_valuation_and_height_bounds _ p e
    have hq := local_height_difference_bounds.local_height_difference_bound h q (E.full_convolution_bound e e) hw t
    rw [htF, card_le_t] at hq
    exact mul_le_mul_of_nonneg_right hq hwt
  have h_one_le_hp : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have h_coeff_bound_2 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, matrix_step_filtration_foundations.row_vector_from_pair]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have h_valuation_norm := hreg t _ h_coeff_bound_2
  have h_pos_n : 0 < supported_by_K_only * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have boolean_component_weight := h.toExt.height_intersection_inequality (E.full_convolution_bound e e) hw t h_pos_n h_valuation_norm
  rw [htF] at boolean_component_weight
  have hk : h.W.sub_module_closure_inductive (E.full_convolution_bound e e ⊓ (⊥ : h.W.M.Sub Unit).preimage_2 (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) :=
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf hw (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _))
  have hK := h.toExt.nonpositive_under_condition _ hk
  have hI := h.toExt.nonpositive_under_condition _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e) hw)
  have hlg : finite_strict_complete_distance.is_pow_of_succ ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ finite_strict_complete_distance.is_pow_of_succ (⊤ : h.W.M.Sub Unit) := finite_strict_complete_distance.val_strictMono_x.monotone le_top
      _ = 1 := by rw [finite_strict_complete_distance.rank_top_formula, h.W.mass]; simp
  have log_bound_26 : Real.log (supported_by_K_only * (Hp : ℝ) ^ (e - 1)) = Real.log supported_by_K_only + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have log_nonneg_9 : 0 ≤ Real.log (supported_by_K_only * (Hp : ℝ) ^ (e - 1)) := by
    rw [log_bound_26]; have := Real.log_nonneg h_one_le_hp; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at boolean_component_weight
  push_cast at boolean_component_weight
  have r_nonneg : (0 : ℝ) ≤ E.total_rank_sum := Nat.cast_nonneg _
  have one_le_h : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have positive_definite_lattice_reduction_holds : (e : ℝ) ≤ 2 * E.total_rank_sum := by exact_mod_cast e2_intertwining
  have h_e_ge_one : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, h_entropy_nonneg⟩ := local_height_difference_bounds.log_inequality_bound_log_real_inequality_bounds positive_definite_lattice_reduction_holds h_e_ge_one r_nonneg one_le_h
  have filter_eval_clear_denominator : entropy_bound_m (e + 1) ≤ 2 * ((E.total_rank_sum : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.total_rank_sum : ℝ) + 1))) := by
    unfold entropy_bound_m; push_cast; exact h_entropy_nonneg
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.total_rank_sum : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have h_log_nonneg_19 : 0 ≤ Real.log Hp := Real.log_nonneg h_one_le_hp
  have h_norm_bound_58 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.total_rank_sum : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem h_log_nonneg_19
  have log_cubed_eq : finite_strict_complete_distance.is_pow_of_succ ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) *
      Real.log (supported_by_K_only * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (supported_by_K_only * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg log_nonneg_9
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.total_rank_sum : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) moller_character_formula
  have h_mul_le_mul_17 : Real.log supported_by_K_only + 2 * ((E.total_rank_sum : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.total_rank_sum : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.total_rank_sum : ℝ) + 1)))) +
      4 * ((E.total_rank_sum : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      scaled_energy_function h (2 * Real.log supported_by_K_only + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [factorization_energy_function_bounds_and_decay]
    unfold asymptotic_sqrt_log_bound
    exact local_height_difference_bounds.real_inequality_bound_log_real_inequality_bounds (by linarith) hℓ (vertex_sum_nonneg h E) spec_map_comp_eq moller_character_formula h_log_nonneg_19
  have hX := hneg E Hp hHp e he1 e2_intertwining
  rw [← additive_in_c]
  linarith [log_bound_26]

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds
