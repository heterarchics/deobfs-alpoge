module

public import Proofs.weighted_sum_construction_2
public import Proofs.energy_residual_bounds
public import Proofs.filtration_error_terms
public import Proofs.normed_cone_structure
public import Proofs.independent_family_props
public import Proofs.convex_sum_pairing_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.uniform_polynomial_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace norm_subadditivity_and_map_bounds

variable {E : main_structure_spectral_character_approximation L}

theorem norm_subadditive_norm_group_action_properties (x y : E.w.W.M.F) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h := op_lipschitz x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem foldr_norm_bound (M : ℝ) : ∀ l : List E.w.W.M.F, (∀ x ∈ l, norm_from_origin x ≤ M) →
    norm_from_origin (l.foldr (· ⊞₂ ·) 0) ≤ l.length * M
  | [], _ => by
    show dist (0 : E.w.W.M.F) 0 ≤ ((0 : ℕ) : ℝ) * M
    simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := foldr_norm_bound M l (fun y hy => h y (by simp [hy]))
    have h3 := norm_subadditive_norm_group_action_properties (E := E) x (l.foldr (· ⊞₂ ·) 0)
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem subadditivity_of_weight {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) (M : ℝ) (h : ∀ i ∈ s, norm_from_origin (u i) ≤ M) :
    norm_from_origin (span_of_finset_pairwise s u) ≤ s.card * M := by
  have h1 := foldr_norm_bound (E := E) M (s.toList.map u) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (Finset.mem_toList.1 hi))
  rw [List.length_map, Finset.length_toList] at h1
  exact h1

theorem base_point_satisfies_property (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable (F.X.X 0) := by
  have h := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
  have h1 := uniform_random_variable.fst_2 (uniform_random_variable.snd h)
  exact (indep_pi_iff.1 h1).1 ⟨0, by omega⟩

theorem pair_map_satisfies_property (F : E.filtration_data_diophantine_approximation_main_10) : uniform_random_variable fun ω (j : Fin F.S.r) => (corrected_difference_map F j ω, F.X.U ω j) := by
  have h := F.X.measurable_split_coordinates F.S.r le_rfl
  let e : ((i : Fin F.S.r) → vec_mod_q E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → vec_mod_q E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) ≃
      ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N j) × vec_mod_q E.w.D F.S.frame_determinant_bounded) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → vec_mod_q E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : uniform_random_variable (shifted_pair (fun ω (j : Fin F.S.r) => (corrected_difference_map F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    independent_family_measure.indep_equiv_map h e
  exact uniform_random_variable.fst_2 h2

theorem log_cardinality_of_selected_set_bounded_by_D_z (E : main_structure_spectral_character_approximation L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) :
    Real.log (Fintype.card (vec_mod_q E.w.D q)) ≤ E.Z ^ 8 := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (vec_mod_q E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [vec_mod_q, Fintype.card_pi, ZMod.card]
  have lam_pow_bound : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have log_witness_bound : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have card_log_bound_6 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ jac_det_field
    linarith
  have center_top_2 : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [main_structure_spectral_character_approximation.top]
  have hqt : (q : ℝ) ≤ ((E.top : ℕ) : ℝ) := by exact_mod_cast hq
  have hlq : Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := by
    rw [← Real.log_pow, ← center_top_2]; exact Real.log_le_log zero_character_bounded_denominator hqt
  rw [hcard, Real.log_pow]
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlq moller_character_formula
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) := by ring
    _ ≤ 2 * E.Z ^ 5 * E.Z :=
        mul_le_mul hceil (card_log_bound_6.trans h_log_bound_166) (mul_nonneg moller_character_formula log_witness_bound) (by positivity)
    _ ≤ E.Z ^ 2 * E.Z ^ 5 * E.Z := by gcongr
    _ = E.Z ^ 8 := by ring

theorem single_map_norm_bound (E : main_structure_spectral_character_approximation L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) (V : product_finite_type → vec_mod_q E.w.D q)
    (hV : uniform_random_variable V) : norm_from_origin (kernel_quotient_path_construction E.w.W V) ≤ E.Z ^ 4 := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h := main_structure_spectral_character_approximation.residual_squared_equals_log_card E V hV
  have h2 : norm_from_origin (kernel_quotient_path_construction E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
    rw [h, ← pow_mul]; exact log_cardinality_of_selected_set_bounded_by_D_z E q hq
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2

theorem multi_map_scaled_norm_bound (E : main_structure_spectral_character_approximation L) (F : E.filtration_data_diophantine_approximation_main_10) (q : Fin F.S.r → ℕ) [∀ j, NeZero (q j)]
    (hq : ∀ j, q j ≤ E.top) (V : ∀ j, product_finite_type → vec_mod_q E.w.D (q j)) (hV : ∀ j, uniform_random_variable (V j)) :
    norm_from_origin (E.A⁻¹ • span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (V j)) ≤ E.Z ^ 5 := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have h_poly_coeff_nonneg : E.A ≠ 0 := by
    unfold main_structure_spectral_character_approximation.A; exact (Real.toNNReal_pos.2 (mul_pos beta_ne_zero h_z_nonneg)).ne'
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.m_le_z_2
  rw [additive_combinatorics_sieve.scalar_mul_sum_commutes]
  have log_height_bound : ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      norm_from_origin (E.A⁻¹ • ((F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (V j))) ≤ E.Z ^ 4 := by
    intro j _
    have hle : (F.σ j).toNNReal ≤ E.A := by
      unfold main_structure_spectral_character_approximation.A; exact Real.toNNReal_le_toNNReal (F.filtration_bound j)
    have h1 : E.A⁻¹ * (F.σ j).toNNReal ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans (inv_mul_cancel₀ h_poly_coeff_nonneg).le
    have h_coeff_eq_5 : ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [smul_smul, normed_smul_metric_space.norm_smul_nnreal]
    have hF := single_map_norm_bound E (q j) (hq j) (V j) (hV j)
    calc ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) * norm_from_origin (kernel_quotient_path_construction E.w.W (V j)) ≤ 1 * E.Z ^ 4 :=
          mul_le_mul h_coeff_eq_5 hF dist_nonneg zero_le_one
      _ = E.Z ^ 4 := one_mul _
  have h := subadditivity_of_weight Finset.univ _ (E.Z ^ 4) log_height_bound
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc _ ≤ (F.S.r : ℝ) * E.Z ^ 4 := h
    _ ≤ E.Z * E.Z ^ 4 := by gcongr
    _ = E.Z ^ 5 := by ring

end norm_subadditivity_and_map_bounds

open norm_subadditivity_and_map_bounds in
theorem ball_bounds : ∃ κ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    norm_from_origin F.B ≤ E.Z ^ κ ∧
      norm_from_origin (E.product_construction_diophantine_approximation_main_10 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.frame_determinant_bounded) (fun j ω => F.X.U ω j) ⊞₂
        E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F) ≤ E.Z ^ κ ∧
      norm_from_origin (E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_U_maps F) ≤ E.Z ^ κ := by
  obtain ⟨c₂, h₂⟩ := main_structure_spectral_character_approximation.exists_uniform_residual_bound (L := L)
  obtain ⟨c₃, h₃⟩ := main_structure_spectral_character_approximation.exists_multi_dimensional_residual_bound (L := L) 1
  refine ⟨10, c₂ + c₃, ?_⟩
  intro E hE F
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.m_le_z_2
  have u_maximal := pair_map_satisfies_property F
  have h_indep_subset : ∀ i : Fin F.S.r, uniform_random_variable fun ω => (corrected_difference_map F i ω, F.X.U ω i) := fun i => (indep_pi_iff.1 u_maximal).1 i
  have one_le_upsilon_2 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have norm_tendsto_at_top : ∀ j, j ≤ F.r → F.S.N j ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · exact (Nat.le_mul_of_pos_right _ one_le_upsilon_2).trans h
    · exact h.le
  have h_frame_det_le_top : F.S.frame_determinant_bounded ≤ E.top :=
    ((Nat.le_mul_of_pos_left _ one_le_upsilon_2).trans F.upper_monotone_in_level).trans (norm_tendsto_at_top F.r le_rfl)
  have z_lower_bound : E.Z ≤ E.Z ^ 10 := le_self_pow₀ jac_det_field (by norm_num)
  have h_inj_2 : E.Z ^ 5 ≤ E.Z ^ 10 := pow_le_pow_right₀ jac_det_field (by norm_num)
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.weighted_step_function F.v) (F.X.X 0) F.existence_of_threshold_c_top (base_point_satisfies_property F)
  have hnB : norm_from_origin F.B ≤ E.Z := (pow_le_pow_iff_left₀ dist_nonneg h_z_nonneg.le two_ne_zero).1 hB
  have hS := h₃ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun _ => F.S.frame_determinant_bounded)
    (fun j ω => F.X.U ω j) (by rw [Fintype.card_fin, pow_one]; exact h_lin_indep_3)
    (fun j => ⟨F.m_ge_one.trans F.m_leq_D_n, F.m_le_sc_n, F.m_le_z_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j, F.good_sequence_properties⟩)
    (fun j => uniform_random_variable.snd (h_indep_subset j))
  have obtained_fourth : norm_from_origin (E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F) ≤ E.Z ^ 5 :=
    multi_map_scaled_norm_bound E F (fun j => F.S.N j)
      (fun j => norm_tendsto_at_top j (by have := j.isLt; have := F.r_eq; omega)) (corrected_difference_map F) (fun j => uniform_random_variable.fst_2 (h_indep_subset j))
  have h_first_3 : norm_from_origin (E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_U_maps F) ≤ E.Z ^ 5 :=
    multi_map_scaled_norm_bound E F (fun _ => F.S.frame_determinant_bounded) (fun _ => h_frame_det_le_top) (fun j ω => F.X.U ω j)
      (fun j => uniform_random_variable.snd (h_indep_subset j))
  refine ⟨hnB.trans z_lower_bound, ?_, h_first_3.trans h_inj_2⟩
  have h := norm_subadditive_norm_group_action_properties (E := E) (E.product_construction_diophantine_approximation_main_10 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.frame_determinant_bounded) (fun j ω => F.X.U ω j))
    (E.A⁻¹ • corrected_maps_and_height_bounds.weighted_sum_of_corrected_maps F)
  have linear_bound_sq : E.Z ^ (1 + 1) ≤ E.Z ^ 5 := pow_le_pow_right₀ jac_det_field (by norm_num)
  have h2 : (2 : ℝ) ≤ E.Z ^ 5 := by linarith [le_self_pow₀ jac_det_field (by norm_num : (5 : ℕ) ≠ 0)]
  have reduction_coordinate_height_dichotomy : 2 * E.Z ^ 5 ≤ E.Z ^ 10 := by
    calc 2 * E.Z ^ 5 ≤ E.Z ^ 5 * E.Z ^ 5 := by gcongr
      _ = E.Z ^ 10 := by ring
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.uniform_polynomial_bound

end
