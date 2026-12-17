import Proofs.schmidt_frame_properties
import Proofs.good_element_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

structure step_function_structure_matrix_step_filtration_foundations (g n : ℕ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : NumberField F]
  [i₃ : Algebra F dual_algebraic_closure_Q]
  [i₄ : Field K]
  [i₅ : Algebra dual_algebraic_closure_Q K]
  [i₆ : alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
  C : integral_data F K n
  genus_2 : genus_2 dual_algebraic_closure_Q K = g

attribute [instance] step_function_structure_matrix_step_filtration_foundations.i₁ step_function_structure_matrix_step_filtration_foundations.i₂ step_function_structure_matrix_step_filtration_foundations.i₃ step_function_structure_matrix_step_filtration_foundations.i₄ step_function_structure_matrix_step_filtration_foundations.i₅ step_function_structure_matrix_step_filtration_foundations.i₆

theorem nonarchimedean_factorial_value {v : AbsoluteValue dual_algebraic_closure_Q ℝ} (frame_derivative_formula : IsNonarchimedean v) {L N : ℕ} (h : L ≤ N)
    (h1 : v (N.factorial : dual_algebraic_closure_Q) = 1) : v (L.factorial : dual_algebraic_closure_Q) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have le (n : ℕ) : v (n : dual_algebraic_closure_Q) ≤ 1 := frame_derivative_formula.apply_natCast_le_one_of_isNonarchimedean (by simp) (by simp)
  rw [hc, Nat.cast_mul, map_mul] at h1
  nlinarith [le L.factorial, le c, v.nonneg (L.factorial : dual_algebraic_closure_Q), v.nonneg (c : dual_algebraic_closure_Q)]

theorem opaque_prop_chain_h : prop_chain_to_lattice_reduction_valuation_main_results_3 := by
  intro hp drop_prefix_x sp proper_subgroup_existence eval_composed_with_w_nonzero valuation_subalgebra_aeval cl g n n₀ n₁ hg h₀ h₁
  suffices h : ∃ N : ℕ, ∀ c : step_function_structure_matrix_step_filtration_foundations g n, ∃ (L : ℕ) (X : Frame dual_algebraic_closure_Q c.K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q)
      (e : ∀ w, Fin (dim g w) → c.K), frame_branch_basis_condition g n₀ n₁ N L c.C.z X b e ∧ MainHypothesis c.C g n₀ n₁ N X b e N by
    obtain ⟨N, h⟩ := h
    exact ⟨N, N, N.cast_nonneg, fun F K _ _ _ _ _ _ C hC => h ⟨F, K, C, hC⟩⟩
  by_contra hc
  rw [not_exists] at hc
  choose c hc using fun N => not_forall.mp (hc N)
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, hz₀, hz, halg⟩ := sp.sieve_bilinear_field ℕ (hyperfilter ℕ) dual_algebraic_closure_Q (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (Fin (n + 1) × Fin (n + 1)) (fun t i => (c i).C.G.coeff (box t))
    (fun i => (c i).C.half_module) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := box_surjective μ h0 h1
      exact ⟨t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := alg_closed_char_zero_with_transcendental_ext.h_alg_closed F₀
  obtain ⟨σ, hσ⟩ := sp.nonempty_extension_existence_valuation_ideal_multiplicative_properties ℕ _ k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl
  obtain ⟨N, L, X₀, s, b, e, hex, hf⟩ := proper_subgroup_existence k₀ F₀ z₀ g n₀ n₁ hz₀ (fun X₀ => by
    obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl X₀
    obtain ⟨i, hi⟩ := (sp.canon ℕ _ k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl X₀ X σ hX hσ).2.2.exists
    exact hi.symm.trans (c i).genus_2) hg h₀ h₁
  obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl X₀
  obtain ⟨C₁, hC₁⟩ := cl ℕ _ k₀ φ _ a₀ hl.const halg _ F₀ _ Φ X₀ X g n₀ n₁ N L z₀ s b e rfl hl hX hf
  obtain ⟨C₂, hC₂⟩ := drop_prefix_x.algebraic_height_simple ℕ _ k₀ φ _ a₀ hl.const halg _ b
  obtain ⟨i, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := (hz.and <| hC₁.and <| hC₂.and <|
    (eval_composed_with_w_nonzero ℕ _ k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z₀ s b e hf).and <|
    ((sp.conn_near_roots ℕ _ k₀ F₀ dual_algebraic_closure_Q _ φ Φ hl X₀ X σ hX hσ s b).2 hex).and <|
    (hyperfilter_nat_eventually_ge C₁).and <| (hyperfilter_nat_eventually_ge C₂).and (hyperfilter_nat_eventually_ge N)).exists
  rw [funext h1.1] at h4
  rw [funext h1.2] at h2 h3
  have hN : N ≤ i := by exact_mod_cast z_sub_x_ne_zero
  have h_a4_ne_zero := h4.mono hN
  obtain ⟨r1, r2⟩ := valuation_subalgebra_aeval n _ _ (c i).C g n₀ n₁ N L _ s _ _ h4 h5
  obtain ⟨t1, t2⟩ := height_coefficient_bound_main_conjecture_and_valuation_frame hp (c i).C (box (n := n))
  have le (C : ℝ) (hC : C ≤ i) : C * (ht (fun t => (c i).C.G.coeff (box (n := n) t)) + 1) ≤ i * ((c i).C.H + 1) :=
    mul_le_mul hC (by linarith) (by linarith) (by positivity)
  obtain ⟨M, m1, double_poly_map, implication_chain_7⟩ := h2 (c i).F fun t => (h1.2 t).symm ▸ (c i).C.rat _
  exact hc i ⟨L, _, s, _, _, h_a4_ne_zero, h4.branch, h_a4_ne_zero.card, h4.ne, r1, r2, h3.trans (le _ h7), M, m1,
    double_poly_map.trans (mul_le_mul_of_nonneg_left (le _ reduction_coordinate_height_dichotomy) (by positivity)),
    fun v frame_derivative_formula h => implication_chain_7 v frame_derivative_formula (nonarchimedean_factorial_value frame_derivative_formula h_a4_ne_zero.submodule_family_from_aux.2 h)⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
