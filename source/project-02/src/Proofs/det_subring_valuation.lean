import Proofs.schmidt_frame_properties
import Proofs.good_element_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val NumberField
open scoped Classical NNReal

theorem det_of_entrywise_in_subring {E : Type} [Field E] [Algebra E dual_algebraic_closure_Q] {r : ℕ} (A : Matrix (Fin r) (Fin r) dual_algebraic_closure_Q)
    (h : ∀ i j, is_rational_over E (A i j)) : is_rational_over E A.det := by
  choose c hc using h
  refine ⟨(Matrix.of c).det, ?_⟩
  have hA : A = (algebraMap E dual_algebraic_closure_Q).mapMatrix (Matrix.of c) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (hc i j).symm
  rw [hA, ← RingHom.map_det]

theorem nonarch_factorial_value_one {v : AbsoluteValue dual_algebraic_closure_Q ℝ} (frame_derivative_formula : IsNonarchimedean v) {L N : ℕ} (h_shift_integrality : L ≤ N)
    (h : v (N.factorial : dual_algebraic_closure_Q) = 1) : v (L.factorial : dual_algebraic_closure_Q) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h_shift_integrality
  have h0 : v 0 ≤ v 1 := by simp
  have h1 : v (L.factorial : dual_algebraic_closure_Q) ≤ 1 := frame_derivative_formula.apply_natCast_le_one h0 (map_one v)
  have h2 : v (c : dual_algebraic_closure_Q) ≤ 1 := frame_derivative_formula.apply_natCast_le_one h0 (map_one v)
  have h3 : v (N.factorial : dual_algebraic_closure_Q) = v (L.factorial : dual_algebraic_closure_Q) * v (c : dual_algebraic_closure_Q) := by
    rw [hc, Nat.cast_mul, map_mul]
  have h4 : 0 ≤ v (L.factorial : dual_algebraic_closure_Q) := v.nonneg _
  nlinarith

theorem frame_determinant_log_bound : prop_chain_to_height_implication_chain := by
  intro h_extra_33 h_intro_33 h_ws_obtained h_delta_bound_9 global_height h_eval_identity E _ _ _ T S K _ _ _ D N f f₁ Z V y l hD h_shift_integrality hf hV morphism_evaluation_at_points hfE h_bound_84 hP hFs
  obtain ⟨hna, bound_add_diophantine_approximation_bounds_7, eval2_homogeneous_scaling_compatible_embedding_lifting, -, nonvanishing_log_representation⟩ := global_height E T
  have hm : 2 ≤ S.m := hD.low.2.2.2
  have hmem : ∀ i, f i ∈ D.X.R S.m 0 := fun i => hf.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have tau_maps_into_o : ∀ i, D.f i ∈ D.X.R S.m 0 := fun i => hD.basis.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_witness_2 : ∀ i, f₁ i ∈ D.X.R 1 0 := fun i => hV.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_f1_in_span : ∀ i, D.f₁ i ∈ D.X.R 1 0 := fun i => hD.basis.2.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hw : 0 < S.m := by omega
  have nf_exists := (h_ws_obtained dual_algebraic_closure_Q K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.submodule_family_from_aux.2.1 hD.clamped_quantized_step.2.1 hmem hf).2
    S.σ' D.f hD.basis.1 hD.unit.1
  have hN₁ := (h_ws_obtained dual_algebraic_closure_Q K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.submodule_family_from_aux.2.2 hD.clamped_quantized_step.2.2 h_mem_witness_2
    hV.1).2 S.σ₁ D.f₁ hD.basis.2 hD.unit.2
  have hPf := h_intro_33 dual_algebraic_closure_Q K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ D.f hw hD.submodule_family_from_aux.2.1 hD.clamped_quantized_step.2.1 tau_maps_into_o
  have clamped_step_result := h_intro_33 dual_algebraic_closure_Q K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ D.f₁ one_pos hD.submodule_family_from_aux.2.2 hD.clamped_quantized_step.2.2 h_f1_in_span
  have hGf := h_eval_identity dual_algebraic_closure_Q K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.submodule_family_from_aux.2.1 hD.clamped_quantized_step.2.1 hmem
  have h_dual_alg_closure := h_eval_identity dual_algebraic_closure_Q K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.submodule_family_from_aux.2.2 hD.clamped_quantized_step.2.2 h_mem_witness_2
  have hvol : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin,
      D.color_count.atom_2 v + l v ≤ -Real.log (v ((exponential_weight_set D.Q' f).submatrix id S.σ').det) := by
    intro v frame_derivative_formula
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q' j).val D.X.x) S.m j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (hPf.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (h_extra_33 dual_algebraic_closure_Q (Fin S.M') _ (exponential_weight_set D.Q' D.f)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < top_determinant_sup v (exponential_weight_set D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      hR.2.2.2.2 (hPf.1 hD.basis.1.1) hwt
    have det_bound_divisibility : 0 < v ((exponential_weight_set D.Q' f).submatrix id S.σ').det := v.pos nf_exists.1
    have e : top_determinant_sup v (exponential_weight_set D.Q' f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) =
        top_determinant_sup v ((exponential_weight_set D.Q' f).submatrix id S.σ' * exponential_weight_set D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      congrArg (fun A => top_determinant_sup v A (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) nf_exists.2.1
    have hg : sup_weighted_function_def v D.X D.b S.L' S.m f ≤ Real.exp (-l v) := by
      unfold sup_weighted_function_def
      refine Real.iSup_le (fun Q => ?_) (Real.exp_pos _).le
      have h1 := hP.atom_2 v frame_derivative_formula Q.1 (fun j => (Q.2 j).1)
      calc local_weight_scheme_height_bounds v D.X D.b S.m f Q.1 = Real.exp (-l v) * (Real.exp (l v) * local_weight_scheme_height_bounds v D.X D.b S.m f Q.1) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-l v) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-l v) := mul_one _
    have hM : v ((exponential_weight_set D.Q' f).submatrix id S.σ').det *
        top_determinant_sup v (exponential_weight_set D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) ≤ Real.exp (-l v) := by
      rw [← hR.1, ← e, ← hGf v]; exact hg
    have hl := Real.log_le_log (mul_pos det_bound_divisibility hpos) hM
    rw [Real.log_mul det_bound_divisibility.ne' hpos.ne', Real.log_exp] at hl
    have ev : D.color_count.atom_2 v = Real.log (top_determinant_sup v (exponential_weight_set D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) := rfl
    linarith
  have log_sup_weighted : ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, Real.log (sup_weighted_function_def v D.X D.b S.L₁ 1 f₁) =
      Real.log (v ((exponential_weight_set D.Q₁ f₁).submatrix id S.σ₁).det) + D.color_count.log_matrix_V1_height v := by
    intro v
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1 j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (clamped_step_result.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (h_extra_33 dual_algebraic_closure_Q (Fin S.M₁) _ (exponential_weight_set D.Q₁ D.f₁)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < top_determinant_sup v (exponential_weight_set D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      hR.2.2.2.2 (clamped_step_result.1 hD.basis.2.1) hwt
    have det_bound_divisibility : 0 < v ((exponential_weight_set D.Q₁ f₁).submatrix id S.σ₁).det := v.pos hN₁.1
    have e : top_determinant_sup v (exponential_weight_set D.Q₁ f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) =
        top_determinant_sup v ((exponential_weight_set D.Q₁ f₁).submatrix id S.σ₁ * exponential_weight_set D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      congrArg (fun A => top_determinant_sup v A (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) hN₁.2.1
    have ev : D.color_count.log_matrix_V1_height v = Real.log (top_determinant_sup v (exponential_weight_set D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) := rfl
    rw [h_dual_alg_closure v, e, hR.1, Real.log_mul det_bound_divisibility.ne' hpos.ne', ev]
  have hg2 : (0 : ℝ) ≤ 2 * S.g - 2 := by
    have h := hD.low.1
    have : (2 : ℝ) ≤ S.g := by exact_mod_cast h
    linarith
  have height_bound_3 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.color_count.threshold_power v ≤ y v := by
    rintro v (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact (min_le_left _ _).trans (hP.inf w)
    · rcases hP.fin w with h | ⟨hN!, ν, θ, hθ, hc, hy⟩
      · exact (min_le_left _ _).trans h
      · have hL := nonarch_factorial_value_one (hna w) h_shift_integrality hN!
        obtain ⟨-, -, -, h4⟩ := h_delta_bound_9 S dual_algebraic_closure_Q K D hD (T.fin w) (hna w) hL ν
        obtain ⟨hδ, h_theta_2⟩ := h4 θ hθ hc
        have e1 : (D.color_count.c ν).delta (T.fin w) (wt (T.fin w) D.b D.color_count.ξ) = 0 := hδ
        have e2 : (D.color_count.c ν).root_element (T.fin w) ν ≤ θ := h_theta_2
        refine (min_le_right _ _).trans ((ciInf_le (Finite.bddBelow_range _) ν).trans ?_)
        calc D.color_count.pair_index_to_nat (T.fin w) ν = (2 * S.g - 2) * ((D.color_count.c ν).root_element (T.fin w) ν +
              sup_det_log_bound (T.fin w) D.b D.u S.r - sup_det_log_bound (T.fin w) D.b D.u 1) + 3 * ν * power_ring_hom (T.fin w) (D.q ν) +
              S.A * (D.color_count.c ν).delta (T.fin w) (wt (T.fin w) D.b D.color_count.ξ) := rfl
          _ ≤ y (T.fin w) := by
            rw [e1]
            nlinarith [mul_le_mul_of_nonneg_left e2 hg2]
  have number_field_height_bound_main : (0 : ℝ) ≤ S.m * (S.m - 1) / 2 := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ S.m * (S.m - 1) := by nlinarith
    linarith
  have level_dvd_m : is_rational_over E ((exponential_weight_set D.Q' f).submatrix id S.σ').det := det_of_entrywise_in_subring _ fun i j => hfE i (S.σ' j)
  have hd₁ : is_rational_over E ((exponential_weight_set D.Q₁ f₁).submatrix id S.σ₁).det := det_of_entrywise_in_subring _ fun i j => h_bound_84 i (S.σ₁ j)
  have w_bound := nonvanishing_log_representation _ level_dvd_m
  have hl₁ := nonvanishing_log_representation _ hd₁
  have h_norm_bound_13 := hV.2 E T morphism_evaluation_at_points
  have hA1 : finite_support_adelic_weight T (fun v => -1 * Real.log (v ((exponential_weight_set D.Q' f).submatrix id S.σ').det)) ∧
      T.sum_phi (fun v => -1 * Real.log (v ((exponential_weight_set D.Q' f).submatrix id S.σ').det)) =
        -1 * T.sum_phi (fun v => Real.log (v ((exponential_weight_set D.Q' f).submatrix id S.σ').det)) := eval2_homogeneous_scaling_compatible_embedding_lifting _ (-1) w_bound.1
  have valuation_compat := bound_add_diophantine_approximation_bounds_7 (fun v => Real.log (v ((exponential_weight_set D.Q₁ f₁).submatrix id S.σ₁).det))
    (fun v => -1 * Real.log (v ((exponential_weight_set D.Q' f).submatrix id S.σ').det)) hl₁.1 hA1.1
  have valuation_compat_expansion := bound_add_diophantine_approximation_bounds_7 (fun v => -Real.log (sup_weighted_function_def v D.X D.b S.L₁ 1 f₁))
    (fun v => Real.log (v ((exponential_weight_set D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((exponential_weight_set D.Q' f).submatrix id S.σ').det)) h_norm_bound_13.1 valuation_compat.1
  have hY : finite_support_adelic_weight T (fun v => S.m * (S.m - 1) / 2 * y v) ∧
      T.sum_phi (fun v => S.m * (S.m - 1) / 2 * y v) = S.m * (S.m - 1) / 2 * T.sum_phi y := eval2_homogeneous_scaling_compatible_embedding_lifting y _ hP.fs.1
  have h_matrix_eq := bound_add_diophantine_approximation_bounds_7 (fun v => S.m * (S.m - 1) / 2 * y v)
    (fun v => -Real.log (sup_weighted_function_def v D.X D.b S.L₁ 1 f₁) + (Real.log (v ((exponential_weight_set D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((exponential_weight_set D.Q' f).submatrix id S.σ').det))) hY.1 valuation_compat_expansion.1
  have hG := bound_add_diophantine_approximation_bounds_7 (fun v => D.color_count.modified_energy_functional v) l hFs hP.fs.2
  have existence_special_eigenvector : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.color_count.modified_energy_functional v + l v ≤
      S.m * (S.m - 1) / 2 * y v + (-Real.log (sup_weighted_function_def v D.X D.b S.L₁ 1 f₁) +
        (Real.log (v ((exponential_weight_set D.Q₁ f₁).submatrix id S.σ₁).det) +
          -1 * Real.log (v ((exponential_weight_set D.Q' f).submatrix id S.σ').det))) := by
    intro v frame_derivative_formula
    have eg : D.color_count.modified_energy_functional v = S.m * (S.m - 1) / 2 * D.color_count.threshold_power v + D.color_count.atom_2 v - D.color_count.log_matrix_V1_height v := rfl
    have h1 := hvol v frame_derivative_formula
    have h2 := log_sup_weighted v
    have h3 := mul_le_mul_of_nonneg_left (height_bound_3 v frame_derivative_formula) number_field_height_bound_main
    linarith
  have hcmp := (bound_add_diophantine_approximation_bounds_7 _ _ hG.1 h_matrix_eq.1).2.2 0 (fun v => by rw [add_zero]; exact existence_special_eigenvector _ (.inl ⟨v, rfl⟩))
    (fun v => existence_special_eigenvector _ (.inr ⟨v, rfl⟩))
  linarith [hG.2.1, h_matrix_eq.2.1, valuation_compat_expansion.2.1, valuation_compat.2.1, hY.2, hA1.2, w_bound.2, hl₁.2, h_norm_bound_13.2]

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
