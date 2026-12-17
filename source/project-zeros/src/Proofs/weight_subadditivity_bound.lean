module

public import Proofs.field_element_sum_identity
public import Proofs.concentration_bounds
public import Proofs.energy_residual_bounds
public import Proofs.frame_coefficient_transfer
public import Proofs.field_independence_counting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities.uniform_exponent_and_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace weight_and_cardinality_bounds

theorem subadditivity_of_weight (E : main_structure_spectral_character_approximation L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  have height_product_bound_height_invariance_and_dependence : ∀ x y : E.w.W.M.F, norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
    intro x y
    have h := norm_sq_expansion x y
    have hi := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 x y)).2
    nlinarith [norm_nonneg_normed_cone_structure_3 (x ⊞₂ y), norm_nonneg_normed_cone_structure_3 x, norm_nonneg_normed_cone_structure_3 y]
  have key : ∀ l : List E.w.W.M.F, norm_from_origin (l.foldr (· ⊞₂ ·) 0) ≤ (l.map norm_from_origin).sum := by
    intro l
    induction l with
    | nil => simp [norm_zero_normed_cone_structure_3]
    | cons x l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (height_product_bound_height_invariance_and_dependence _ _).trans (by linarith)
  unfold span_of_finset_pairwise
  refine (key _).trans (le_of_eq ?_)
  rw [List.map_map]
  exact Finset.sum_map_toList s _

theorem bound_d_log_sd_le_T_cubed (E : main_structure_spectral_character_approximation L) {m r q : ℕ} (h : E.good_norm_condition m r q) (hq : 1 ≤ q) :
    Real.log q ≤ (E.Z ^ 5 + 1) * E.Z := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have lam_pow_bound : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have h_q_le_top : q ≤ E.top := by
    rcases h.2.2 with h' | h'
    · have h_upsilon_ge_one : 1 ≤ E.Υ := Nat.one_le_pow _ _ (by have := E.lower_bound_on_M; show 0 < (E.p.1.P : ℕ); omega)
      calc q = q * 1 := (mul_one _).symm
        _ ≤ q * E.Υ := Nat.mul_le_mul_left _ h_upsilon_ge_one
        _ ≤ E.top := h'
    · exact h'.le
  have q_ne_zero_4 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have h0 : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast h_q_le_top
    simpa [main_structure_spectral_character_approximation.top, main_structure_spectral_character_approximation.P] using h0
  have h2 := Real.log_le_log q_ne_zero_4 h1
  rw [Real.log_pow] at h2
  have h3 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_root_in_subfield : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have h_poly_cond : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast E.m1_le_closure
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.eta_decay_rate, E.frame_K_transformation]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.h_eta_pos_4.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.exp_neg_keta_le_three_pow
  have h_root_subfield : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.Z :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := h2
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h3 h_root_subfield h_root_in_subfield (by positivity)

theorem card_le_Z (E : main_structure_spectral_character_approximation L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.lower_bound_on_M
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

end weight_and_cardinality_bounds

theorem existence_of_uniform_exponent_bound : ∃ κ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    E.stewart_theorem_identity (def_field_element_decay_and_sum_identities F) ∧ norm_from_origin (def_field_element_decay_and_sum_identities F) ≤ E.Z ^ κ ∧ stabilizer_of_coloring (fun ω (j : Fin F.S.r) => corrected_difference_map F j ω) (def_field_element_decay_and_sum_identities F) := by
  obtain ⟨c, hc⟩ := spectral_character_approximation.equidistribution_approximation_bounds.convex_combination_bound_diophantine_approximation_main_10 (L := L) 8
  refine ⟨8, c, fun E hE F => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.m_le_z_2
  have hfr : uniform_random_variable (shifted_pair (fun ω (i : Fin F.S.r) => F.X.X' i ω)
      (fun ω => ((fun i : Fin (F.S.r + 1 - F.S.r) => F.X.X (F.S.r + i) ω), F.X.U ω))) :=
    modular_action_structure.modular_frame_parameters.Frame.measurable_split_coordinates F.X F.S.r le_rfl
  obtain ⟨hXs, -, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hfr
  have hX' : ∀ j : Fin F.S.r, uniform_random_variable (F.X.X' j) := fun j => (indep_pi_iff.1 hXs).1 j
  have h_diff_on_ball : ∀ j : Fin F.S.r, uniform_random_variable (corrected_difference_map F j) := by
    intro j
    have hij : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (F.X.X' j) (fun ω => F.X.U ω) :=
      hi.mono (fun x y h => congrFun h j) (fun x y h => congrArg Prod.snd h)
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.Indep.rel_update (hX' j) hij
      fun u => Equiv.subRight (modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (u j))).1
  have h_kg_tau_le_beta : 0 < E.g.β * E.Z := mul_pos E.g.beta_pos_x (by linarith)
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ h_kg_tau_le_beta.le
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := fun j => by
    rw [Real.coe_toNNReal']; exact max_le (F.filtration_bound j) h_kg_tau_le_beta.le
  have height_eq_one_when_in_ring : ∀ j : Fin F.S.r, (E.A)⁻¹ * (F.σ j).toNNReal ≤ 1 := by
    intro j
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_inv, hA, NNReal.coe_one,
      inv_mul_le_iff₀ h_kg_tau_le_beta, mul_one]
    exact hσ j
  have hw : def_field_element_decay_and_sum_identities F = span_of_finset_pairwise Finset.univ fun j : Fin F.S.r =>
      ((E.A)⁻¹ * (F.σ j).toNNReal) • kernel_quotient_path_construction E.w.W (corrected_difference_map F j) := by
    show (E.A)⁻¹ • weighted_sum_of_corrected_maps F = _
    unfold weighted_sum_of_corrected_maps
    rw [probabilistic_independence_bounds.scalar_mul_sum_commutes]
    congr 1
    funext j
    rw [smul_smul]
  have nonvanishing_log_representation : ∀ j : Fin F.S.r, Real.log (Fintype.card (vec_mod_q E.w.D (F.S.N j))) ≤ E.Z ^ 8 := by
    intro j
    have hN1 : 1 ≤ F.S.N j := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have hj : (j : ℕ) ≤ F.r := by have h1 : (j : ℕ) < F.S.r := j.2; have h2 := F.r_eq; omega
    have hl := weight_and_cardinality_bounds.bound_d_log_sd_le_T_cubed E (F.side j hj) hN1
    have hcd : (Fintype.card (vec_mod_q E.w.D (F.S.N j)) : ℝ) = (F.S.N j : ℝ) ^ Fintype.card E.w.D := by
      simp [vec_mod_q, Fintype.card_pi, ZMod.card]
    have h_last_bound_3 : 0 ≤ Real.log (F.S.N j : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have h_pow_le_pow : E.Z ^ 5 + 1 ≤ E.Z ^ 6 := by
      have h5 : 1 ≤ E.Z ^ 5 := one_le_pow₀ jac_det_field
      have h7 : 100 * E.Z ^ 5 ≤ E.Z * E.Z ^ 5 := mul_le_mul_of_nonneg_right one_point_weighted_sum_probabilistic_independence_bounds (by positivity)
      have e : E.Z ^ 6 = E.Z * E.Z ^ 5 := by ring
      rw [e]; linarith
    rw [hcd, Real.log_pow]
    calc ((Fintype.card E.w.D : ℕ) : ℝ) * Real.log (F.S.N j) ≤ E.Z * ((E.Z ^ 5 + 1) * E.Z) :=
          mul_le_mul (weight_and_cardinality_bounds.card_le_Z E) hl h_last_bound_3 (by linarith)
      _ ≤ E.Z * (E.Z ^ 6 * E.Z) := by gcongr
      _ = E.Z ^ 8 := by ring
  have hF : ∀ j : Fin F.S.r, norm_from_origin (kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) ≤ E.Z ^ 4 := by
    intro j
    have h2 : norm_from_origin (kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [residual_squared_equals_log_card E _ (h_diff_on_ball j), show (E.Z ^ 4) ^ 2 = E.Z ^ 8 by ring]
      exact nonvanishing_log_representation j
    exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) (by norm_num)).1 h2
  refine ⟨?_, ?_, ?_⟩
  · have hT := hc E hE (ν := Empty) (μ := Fin F.S.r) 0 (fun i => i.elim) (fun _ => 1)
      (fun i => i.elim) (fun j => vec_mod_q E.w.D (F.S.N j)) (fun j => corrected_difference_map F j) (fun _ => 0)
      (fun j => (E.A)⁻¹ * (F.σ j).toNNReal)
      (by rw [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by rw [Fintype.card_fin]; exact h_lin_indep_3.trans (le_self_pow₀ jac_det_field (by norm_num)))
      (fun i => i.elim) (fun i => i.elim) h_diff_on_ball nonvanishing_log_representation (fun i => i.elim) height_eq_one_when_in_ring
    rw [hw]
    simpa only [Finset.univ_eq_empty, finsum_empty_is_zero, midpoint_zero_left] using hT
  · rw [hw]
    refine (weight_and_cardinality_bounds.subadditivity_of_weight E _ _).trans ?_
    calc ∑ j : Fin F.S.r, norm_from_origin (((E.A)⁻¹ * (F.σ j).toNNReal) • kernel_quotient_path_construction E.w.W (corrected_difference_map F j))
          ≤ ∑ _j : Fin F.S.r, E.Z ^ 4 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul_nnreal]
          calc _ ≤ 1 * E.Z ^ 4 :=
                mul_le_mul (by exact_mod_cast height_eq_one_when_in_ring j) (hF j) (norm_nonneg_normed_cone_structure_3 _) zero_le_one
            _ = E.Z ^ 4 := one_mul _
      _ = F.S.r * E.Z ^ 4 := by simp
      _ ≤ E.Z * E.Z ^ 4 := mul_le_mul_of_nonneg_right h_lin_indep_3 (by positivity)
      _ = E.Z ^ 5 := by ring
      _ ≤ E.Z ^ 8 := pow_le_pow_right₀ jac_det_field (by norm_num)
  · rw [hw]
    refine additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.measurable_product_map E.w Finset.univ fun j _ => ?_
    have h0 : stabilizer_of_coloring (fun ω (i : Fin F.S.r) => corrected_difference_map F i ω) (kernel_quotient_path_construction E.w.W (corrected_difference_map F j)) :=
      (W_Z_satisfies_predicate (h_diff_on_ball j).1).mono fun ω ω' h => congrFun h j
    intro g hg
    rw [smul_comm, h0 g hg]

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities.uniform_exponent_and_approximation_bounds

end
