import Proofs.ideal_sheaf_implication_chain

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation

namespace algebraic_evaluation_inductive_step

theorem eval_map_eq_aeval_algebraic_evaluation_inductive_step {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : complex_vector_main_multivariable_approximation N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

theorem field_k_char_zero (k : Type) [Field k] [Algebra k ℂ] : CharZero k :=
  (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance

theorem main_inductive_step_algebraic_evaluation_inductive_step (h_intro_g : nonempty_kahler_differential_scheme_theory_2) (h_tau_7 : smooth_model_structure)
    (h_regularization : cone_existence_for_smooth_main_multivariable_approximation_3) (h_hahn_valuation : equigeneric_ideals) (h_aeval_nonvanish : cone_aeval_nonvanishing_implication)
    (k : Type) [Field k] [Algebra k ℂ] (V : projective_scheme_data k) (n g : ℕ)
    (G : MvPolynomial (Fin (V.M + 1)) k) (hn : 0 < n) (pred_trace : has_transcendence_basis k V.function_field_adjoin n)
    (hG : G.IsHomogeneous g) (g_not_in_ideal : G ∉ V.ideal)
    (h_integrality_bounds : ∀ (Y : cone_data_transcendence_cone_existence k V.function_field_adjoin) (C : Cone (Y.M + 1) n) (e e' : ℕ)
      (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      star_closed_conic_set_def {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y} → 0 < e →
      (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
      (∀ y ∈ C.matrix_factorization_consequence, (fun i => aeval y (a i)) ∈ insert 0 {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l) →
      ∀ y ∈ C.matrix_factorization_consequence, aeval y h ≠ 0 → aeval (fun i => aeval y (a i)) G ≠ 0 →
        ∃ D, ∀ᶠ x in nhds y, C.derivative_bound x D) :
    property_v_valuation_subring_cover k V.function_field_adjoin n := by
  have := field_k_char_zero k
  obtain ⟨Y₀⟩ := h_intro_g k V
  obtain ⟨Y, hY⟩ := h_tau_7 k V.function_field_adjoin ⟨Y₀⟩
  obtain ⟨C, hC⟩ := h_regularization k V.function_field_adjoin n Y pred_trace hY
  obtain ⟨hclosed, e, e', a, b, h, he, hb, ha, kernel_nonzero, h_cone_admissibility⟩ := h_hahn_valuation k V Y C.matrix_factorization_consequence G g hC hG g_not_in_ideal
  refine h_aeval_nonvanish k V.function_field_adjoin n Y C (h * aeval a G) hn pred_trace hC kernel_nonzero ?_
  intro y hy hy0
  rw [map_mul] at hy0
  have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
  have h_g_exists_2 : aeval (fun i => aeval y (a i)) G ≠ 0 := by
    have := right_ne_zero_of_mul hy0
    rwa [aeval_eq_bind₁, aeval_bind₁] at this
  exact h_integrality_bounds Y C e e' a b h hclosed he hb ha h_cone_admissibility y hy hh h_g_exists_2

end algebraic_evaluation_inductive_step

open algebraic_evaluation_inductive_step in
theorem prop_implication_chain_c_main_multivariable_approximation_3 : main_implication_chain_c_main_multivariable_approximation := by
  intro h_intro_g h_tau_7 h_regularization h_hahn_valuation h_integrality_bounds h_aeval_nonvanish k _ _ V n hn pred_trace is_open_n
  refine main_inductive_step_algebraic_evaluation_inductive_step h_intro_g h_tau_7 h_regularization h_hahn_valuation h_aeval_nonvanish k V n 0 1 hn pred_trace
    (isHomogeneous_one _ _) (Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_iff_one _).mpr) ?_
  intro Y C e _ a b h hclosed he hb _ h_cone_admissibility y hy hh _
  refine h_integrality_bounds (Y.M + 1) n (V.M + 1) e C {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y}
    (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed is_open_n he (fun i => (hb i).map _) ?_ y hy ?_
  · intro z hz
    simp only [eval_map_eq_aeval_algebraic_evaluation_inductive_step]
    exact h_cone_admissibility z hz
  · rwa [eval_map_eq_aeval_algebraic_evaluation_inductive_step]

open algebraic_evaluation_inductive_step in
theorem prop_def_i : five_hypothesis_ideal_implication_prop := by
  intro h_intro_g h_tau_7 h_regularization h_hahn_valuation h_integrality_bounds h_aeval_nonvanish k _ _ V n e G hn pred_trace hG g_not_in_ideal hMod
  refine main_inductive_step_algebraic_evaluation_inductive_step h_intro_g h_tau_7 h_regularization h_hahn_valuation h_aeval_nonvanish k V n e G hn pred_trace hG g_not_in_ideal ?_
  intro Y C e₁ e₂ a b h hclosed he hb ha h_cone_admissibility y hy hh h_g_exists_2
  refine h_integrality_bounds (Y.M + 1) n (V.M + 1) e₁ e₂ C {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.frame_structure_ideal_saturation_main_theorems y}
    {z | aeval z G = 0} (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed hMod he (fun i => (hb i).map _) (fun i => (ha i).map _) ?_ y hy
    ?_ ?_
  · intro z hz
    simp only [eval_map_eq_aeval_algebraic_evaluation_inductive_step]
    exact h_cone_admissibility z hz
  · rwa [eval_map_eq_aeval_algebraic_evaluation_inductive_step]
  · simpa only [eval_map_eq_aeval_algebraic_evaluation_inductive_step, Set.mem_ofPred_eq] using h_g_exists_2

end bounded_height_framework_2.main_multivariable_approximation
