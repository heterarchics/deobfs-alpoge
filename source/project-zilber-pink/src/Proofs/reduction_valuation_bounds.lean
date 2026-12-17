module
public import Proofs.energy_function_bounds
public import Proofs.local_height_bounds
public import Proofs.discriminant_product_coefficients
public import Proofs.reduction_step_commute
public import Proofs.partition_sum_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

namespace reduction_valuation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem map_commutes_with_ring_hom_reduction_valuation_and_height_bounds {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (matrix_step_filtration_foundations.row_vector_from_pair x e).map φ = matrix_step_filtration_foundations.row_vector_from_pair (φ x.1, φ x.2) e := by
  ext i j
  simp [matrix_step_filtration_foundations.row_vector_from_pair, map_mul, map_pow]

theorem rel_decreases_under_matrix_map {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A B : M.Sub ι) : valued_lattice.rel (A.map t) (B.map t) ≤ valued_lattice.rel A B := by
  rw [← finite_strict_complete_distance.rel_toReal_eq_rel, ← finite_strict_complete_distance.rel_toReal_eq_rel]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite _ _) (distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ t A B)

theorem extension_uniqueness_matrix_submodule_construction {k : ℕ} (E : h.matrix_family_structure k) (p : transcendental_witness L) {E₁ E₂ : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res p.1.P).M k}
    (h₁ : E.matrix_family_local_compat p E₁) (h₂ : E.matrix_family_local_compat p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', x_calc_value, ap', z', R', it'⟩
  obtain ⟨hg1, coordinate_satisfies_H, hR1⟩ := h₁
  obtain ⟨hg2, hz2, valuation_compat⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (coordinate_satisfies_H v).trans (hz2 v).symm
  have g_inverse_lipschitz : R = R' := hR1.trans valuation_compat.symm
  subst e1 e2 g_inverse_lipschitz
  rfl

theorem valuation_nondecreasing_under_reduction {k : ℕ} (E : h.matrix_family_structure k) (q : transcendental_witness L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k) (hE : E.matrix_family_local_compat q E')
    (e : ℕ) : 0 ≤ finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e) := by
  have h1 := finite_strict_complete_distance.val_strictMono_x.monotone (h.reduction_degree_bound E q E' hE e)
  rw [(h.res q).preserves_lattice_configuration_box_element] at h1
  linarith

theorem red_map_inequality {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (q : transcendental_witness L) (e : ℕ) :
    ((h.res q).red (E.full_convolution_bound e e)).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e) ≤
      (h.res q).red ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : toF (matrix_step_filtration_foundations.row_vector_from_pair p e) = matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e := map_commutes_with_ring_hom_reduction_valuation_and_height_bounds _ p e
  have eval_diophantine_fn : (matrix_step_filtration_foundations.row_vector_from_pair p e).map q.1.ι = matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e := map_commutes_with_ring_hom_reduction_valuation_and_height_bounds _ p e
  rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← eval_diophantine_fn]
  exact (h.res q).image_map_matrix_compatibility _ _

theorem valuation_difference_nonneg_reduction_valuation_and_height_bounds {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (q : transcendental_witness L) (e : ℕ) :
    0 ≤ finite_strict_complete_distance.theta_log_map ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) -
      finite_strict_complete_distance.theta_log_map (M := (h.A.res q.1.P).M) (((h.res q).red (E.full_convolution_bound e e)).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e)) := by
  have h1 := finite_strict_complete_distance.val_strictMono_x.monotone (red_map_inequality h E p q e)
  rw [(h.res q).preserves_lattice_configuration_box_element] at h1
  linarith

theorem map_contracting {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) (q : transcendental_witness L)
    (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k) (hE : E.matrix_family_local_compat q E') (hq : (q.1.ι p.1, q.1.ι p.2) ≠ 0) (e : ℕ) :
    valued_lattice.D1_lt_d ((h.res q).red ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)))
        ((E'.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e)) ≤
      2 * ((finite_strict_complete_distance.theta_log_map ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) -
        finite_strict_complete_distance.theta_log_map (M := (h.A.res q.1.P).M) (((h.res q).red (E.full_convolution_bound e e)).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e))) +
        valued_lattice.rel ((h.res q).red (E.full_convolution_bound e e)) (E'.full_convolution_bound e e)) +
      (finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)) := by
  have hxa := red_map_inequality h E p q e
  set a := (h.res q).red ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) with ha
  set b := (E'.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e) with hb
  set x := ((h.res q).red (E.full_convolution_bound e e)).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e) with hx
  have hla : finite_strict_complete_distance.theta_log_map (M := (h.A.res q.1.P).M) a =
      finite_strict_complete_distance.theta_log_map ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) := (h.res q).preserves_lattice_configuration_box_element _
  have hp' : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    have h_coeff_eq_15 : p.1 = 0 := by exact_mod_cast h1
    have h2' : p.2 = 0 := by exact_mod_cast h2
    exact Prod.ext h_coeff_eq_15 h2'
  have h_reversed_linear_poly : finite_strict_complete_distance.theta_log_map ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) = E.t_pow_r_eq e := by
    rw [← E.div_pow_map_eq_map e hp', matrix_step_filtration_foundations.integral_element_structure.norm_of_eq_step_size _ hp', E.eq_step_submodule_rank_defects]
  have h_log_cubed_bound : finite_strict_complete_distance.theta_log_map b = E'.t_pow_r_eq e := by
    rw [hb, ← E'.div_pow_map_eq_map e hq, matrix_step_filtration_foundations.integral_element_structure.norm_of_eq_step_size _ hq, E'.eq_step_submodule_rank_defects]
  have homogeneous_eval : valued_lattice.rel a b ≤ valued_lattice.rel a x + valued_lattice.rel x b := valued_lattice.rel_triangle_ineq _ _ _
  have hax : valued_lattice.rel a x = finite_strict_complete_distance.theta_log_map a - finite_strict_complete_distance.theta_log_map x := by
    rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, sup_eq_left.2 hxa, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
  have hxb : valued_lattice.rel x b ≤ valued_lattice.rel ((h.res q).red (E.full_convolution_bound e e)) (E'.full_convolution_bound e e) :=
    rel_decreases_under_matrix_map _ _ _
  have hd : valued_lattice.D1_lt_d a b = 2 * valued_lattice.rel a b + (finite_strict_complete_distance.theta_log_map b - finite_strict_complete_distance.theta_log_map a) := by
    have boolean_component_weight := valued_lattice.val_diff_eq_rel_sub a b
    rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold] at boolean_component_weight
    rw [valued_lattice.dist_eq_rel_add]
    linarith
  have hg1 := valuation_nondecreasing_under_reduction h E q E' hE (e - 1)
  have h_preservation : E'.t_pow_r_eq e - E.t_pow_r_eq e ≤ finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e) := by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.t_pow_r_eq
    linarith
  rw [hd]
  linarith

end reduction_valuation_and_height_bounds

namespace reduction_valuation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem sum_log_bound_reduction_valuation_and_height_bounds {k : ℕ} (E : h.matrix_family_structure k) (c : ℝ) :
    2 * (E.is_real_vector : ℝ) * (∑ v, h.conductor_sum (E.z v) + c * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector)) ≤
      scaled_energy_function h (2 + 2 * max c 0) E 1 := by
  have hS := vertex_sum_nonneg h E
  have hΛ := log_term_nonneg h E
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have preservation : c ≤ max c 0 := le_max_left _ _
  have hr : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  rw [factorization_energy_function_bounds_and_decay]
  unfold commutator_preserves_commuting
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  set S := ∑ v, h.conductor_sum (E.z v)
  set r : ℝ := (E.is_real_vector : ℝ)
  set Λ := Real.log (2 * E.H * (r + 1))
  rcases eq_or_lt_of_le hr with h0 | hpos
  · have hR : 0 ≤ (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    have hL : 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r)) = 0 := by rw [← h0]; ring
    rw [hL]
    exact hR
  · have h1 : (1 : ℝ) ≤ r := by
      have h3 : (1 : ℕ) ≤ E.is_real_vector := by
        rcases Nat.eq_zero_or_pos E.is_real_vector with h' | h'
        · exfalso
          have h4 : r = 0 := by simp only [r, h', Nat.cast_zero]
          linarith
        · exact h'
      have h2 : ((1 : ℕ) : ℝ) ≤ (E.is_real_vector : ℝ) := Nat.cast_le.2 h3
      simpa [r] using h2
    have h_last_bound_4 : 0 ≤ Real.log (2 * E.H * r) := Real.log_nonneg (by nlinarith)
    have hl : Real.log (2 * E.H * r) ≤ Λ := Real.log_le_log (by positivity) (by nlinarith)
    have hA : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
      have e1 : c * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * r ^ 2 * Real.log (2 * E.H * r) := by
        have : 0 ≤ r ^ 2 * Real.log (2 * E.H * r) := mul_nonneg (sq_nonneg _) h_last_bound_4
        nlinarith
      have e2 : r ^ 2 * Real.log (2 * E.H * r) ≤ (r + 1) ^ 2 * Λ := by
        have : r ^ 2 ≤ (r + 1) ^ 2 := by nlinarith
        exact mul_le_mul this hl h_last_bound_4 (by positivity)
      have g_inverse_lipschitz : max c 0 * r ^ 2 * Real.log (2 * E.H * r) ≤ max c 0 * ((r + 1) ^ 2 * Λ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e2 hm
      linarith
    have hB : S + c * r ^ 2 * Real.log (2 * E.H * r) ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) := by
      have : 0 ≤ (r + 1) ^ 2 * Λ := mul_nonneg (sq_nonneg _) hΛ
      nlinarith
    have hB0 : 0 ≤ (1 + max c 0) * (S + (r + 1) ^ 2 * Λ) :=
      mul_nonneg (by linarith) (add_nonneg hS (mul_nonneg (sq_nonneg _) hΛ))
    calc 2 * r * (S + c * r ^ 2 * Real.log (2 * E.H * r))
        ≤ 2 * r * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by
          apply mul_le_mul_of_nonneg_left hB; positivity
      _ ≤ 2 * (r + 1) * ((1 + max c 0) * (S + (r + 1) ^ 2 * Λ)) := by nlinarith
      _ = (2 + 2 * max c 0) * (r + 1) * (S + (r + 1) ^ 2 * Λ) := by ring

end reduction_valuation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

open reduction_valuation_and_height_bounds in
theorem bound_N_times_T_inv : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → transcendental_witness L → ℝ, ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.is_real_vector → (∀ q, 0 ≤ ε e q) ∧
      (∀ s : Finset (transcendental_witness L), ∑ q ∈ s, ε e q * h.normalized_log_norm_field_ext_galois_submodule q ≤ scaled_energy_function h c E Hp) ∧
      ∀ (q : transcendental_witness L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k), E.matrix_family_local_compat q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        valued_lattice.D1_lt_d ((h.res q).red ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)))
          ((E'.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e)) ≤ ε e q := by
  classical
  obtain ⟨c1, hc1, H1⟩ := exists_height_constant_pair h
  obtain ⟨c2, norm_inv_two_complex_le_one, H2⟩ := exists_uniform_bound_function h
  obtain ⟨abs_le_one_cases, ideal_generation_bounds⟩ := cardinality_log_sum_bounds.weighted_sum_energy_bound h
  have hc3 : 0 ≤ 2 + 2 * max abs_le_one_cases 0 := by have := le_max_right abs_le_one_cases 0; linarith
  refine ⟨2 * c1 + 2 * c2 + (2 + 2 * max abs_le_one_cases 0), by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  let ev : ℕ → transcendental_witness L → ℝ := fun e q =>
    finite_strict_complete_distance.theta_log_map ((E.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((p.1 : L), (p.2 : L)) e)) -
      finite_strict_complete_distance.theta_log_map (M := (h.A.res q.1.P).M) (((h.res q).red (E.full_convolution_bound e e)).map (matrix_step_filtration_foundations.row_vector_from_pair (q.1.ι p.1, q.1.ι p.2) e))
  let G : ℕ → transcendental_witness L → ℝ := fun e =>
    if he : 1 ≤ e ∧ e ≤ 2 * E.is_real_vector then Classical.choose (H2 E e he.1 he.2) else fun _ => 0
  let X : transcendental_witness L → ℝ := fun q =>
    if hx : ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k, E.matrix_family_local_compat q E' then
      ∑ e ∈ Finset.Icc 1 (2 * E.is_real_vector), (finite_strict_complete_distance.theta_log_map (hx.choose.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e)) else 0
  have h_log_height_nonneg_3 : ∀ q, 0 ≤ X q := fun q => by
    simp only [X]
    split_ifs with hx
    · exact Finset.sum_nonneg fun e _ => valuation_nondecreasing_under_reduction h E q _ hx.choose_spec e
    · exact le_rfl
  have h_energy_bound_3 : ∀ s : Finset (transcendental_witness L), ∑ q ∈ s, X q * h.normalized_log_norm_field_ext_galois_submodule q ≤ scaled_energy_function h (2 + 2 * max abs_le_one_cases 0) E 1 := fun s => by
    have hs : ∑ q ∈ s, X q * h.normalized_log_norm_field_ext_galois_submodule q =
        ∑ q ∈ s.filter (fun q => ∃ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k, E.matrix_family_local_compat q E'), X q * h.normalized_log_norm_field_ext_galois_submodule q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with hx
      · rfl
      · simp [X, hx]
    rw [hs]
    refine (ideal_generation_bounds E _ X fun q hq => ?_).trans (sum_log_bound_reduction_valuation_and_height_bounds h E abs_le_one_cases)
    have hx := (Finset.mem_filter.1 hq).2
    exact ⟨hx.choose, hx.choose_spec, by simp only [X, dif_pos hx]⟩
  refine ⟨fun e q => 2 * (ev e q + G e q) + X q, ?_⟩
  intro e he1 e2_intertwining
  have hG : G e = Classical.choose (H2 E e he1 e2_intertwining) := by simp only [G, dif_pos (And.intro he1 e2_intertwining)]
  have h_q_2 := Classical.choose_spec (H2 E e he1 e2_intertwining)
  rw [← hG] at h_q_2
  obtain ⟨h_min_spec, h_step_witness, h_dim_bound_6⟩ := h_q_2
  refine ⟨fun q => ?_, fun s => ?_, fun q E' hE hq => ?_⟩
  · have := valuation_difference_nonneg_reduction_valuation_and_height_bounds h E p q e
    have := h_min_spec q
    have := h_log_height_nonneg_3 q
    simp only [ev] at *
    linarith
  · have h1 := H1 E p Hp hp hHp hp1 hp2 e he1 e2_intertwining s
    have h2 := h_step_witness s
    have h3 := h_energy_bound_3 s
    have hb1 := monotone_in_Hp h norm_inv_two_complex_le_one E hHp
    have h_growth_bound_12 := monotone_in_Hp h hc3 E hHp
    have hsplit : ∑ q ∈ s, (2 * (ev e q + G e q) + X q) * h.normalized_log_norm_field_ext_galois_submodule q =
        2 * ∑ q ∈ s, ev e q * h.normalized_log_norm_field_ext_galois_submodule q + 2 * ∑ q ∈ s, G e q * h.normalized_log_norm_field_ext_galois_submodule q + ∑ q ∈ s, X q * h.normalized_log_norm_field_ext_galois_submodule q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]
    have h_sum_log_bound : scaled_energy_function h (2 * c1 + 2 * c2 + (2 + 2 * max abs_le_one_cases 0)) E Hp =
        2 * scaled_energy_function h c1 E Hp + 2 * scaled_energy_function h c2 E Hp + scaled_energy_function h (2 + 2 * max abs_le_one_cases 0) E Hp := by
      simp only [factorization_energy_function_bounds_and_decay]; ring
    rw [h_sum_log_bound]
    simp only [ev] at h1 ⊢
    linarith
  · have hd := map_contracting h E p hp q E' hE hq e
    have hrel := h_dim_bound_6 q E' hE
    have bounded_height_bound : finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e) ≤ X q := by
      have hx : ∃ E'' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k, E.matrix_family_local_compat q E'' := ⟨E', hE⟩
      have hu : hx.choose = E' := extension_uniqueness_matrix_submodule_construction h E q hx.choose_spec hE
      simp only [X, dif_pos hx, hu]
      exact Finset.single_le_sum (f := fun e => finite_strict_complete_distance.theta_log_map (E'.atom_collection e) - finite_strict_complete_distance.theta_log_map (E.atom_collection e))
        (fun e _ => valuation_nondecreasing_under_reduction h E q E' hE e) (Finset.mem_Icc.2 ⟨he1, e2_intertwining⟩)
    simp only [ev]
    linarith

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
