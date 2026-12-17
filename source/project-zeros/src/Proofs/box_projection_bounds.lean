module

public import Proofs.zeta_approximation_sieve
public import Proofs.tower_transform_y_functional
public import Proofs.digit_exponentiation_modulus
public import Proofs.energy_decomposition_bound_2

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.box_projection_counting

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {σ Pl h_pl_type : Type}

theorem box_pair_injective (e : root_continuity_and_factorization Pl h_pl_type σ) {q' : σ → ℕ} :
    Function.Injective fun B : Box q' => (e.zero_at_special_indices B, e.lower_bound_function B) := by
  intro B B' h
  funext α
  have h1 := congrFun (congrArg Prod.fst h) α
  have h2 := congrFun (congrArg Prod.snd h) α
  simp only [root_continuity_and_factorization.zero_at_special_indices, root_continuity_and_factorization.lower_bound_function] at h1 h2
  by_cases hα : e.is_lo α
  · simpa [hα] using h2
  · simpa [hα] using h1

theorem independent_box_components [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ) {q' : σ → ℕ}
    [∀ α, NeZero (q' α)]
    (X : product_finite_type → Box q') (hX : uniform_random_variable X) :
    Indep (fun o => e.zero_at_special_indices (X o)) (fun o => e.lower_bound_function (X o)) := by
  classical
  let f := Equiv.piEquivPiSubtypeProd (fun α => ¬ e.is_lo α) (fun α => ZMod (q' α))
  have hU : uniform_random_variable fun o => f (X o) := independent_family_measure.indep_equiv_map hX f
  have hI : Indep (fun o => (f (X o)).1) (fun o => (f (X o)).2) := (indep_pair_iff_probabilistic_independence_bounds_3.mp hU).2.2
  refine hI.mono ?_ ?_
  · intro o o' h
    funext α
    simp only [root_continuity_and_factorization.zero_at_special_indices]
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, hα⟩
  · intro o o' h
    funext α
    simp only [root_continuity_and_factorization.lower_bound_function]
    split_ifs with hα
    · exact congrFun h ⟨α, not_not.mpr hα⟩
    · rfl



theorem box_counting_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : root_continuity_and_factorization Pl h_pl_type σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) {wi : ℤ} {Hn J ϖ : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (one_le_h : 1 ≤ Hn) (left_kernel_of_one_minus_eps : 4 ≤ J) (sieve_nonzero_cond : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π))
    (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (h_varpi_ne_zero : 0 ≤ ϖ) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (t : ℝ≥0) (R : ℕ) (y : approximation_data_field_sieve_construction w (Box q)) (X : product_finite_type → Box (e.rescale_modulus a q)) (hX : uniform_random_variable X) :
    norm_from_origin ((e.box_shift_injective_family hν wi t R ha y).Y X) ≤
      norm_from_origin ((to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.x_implies_M (ν v) y).Y fun o => e.ex a wi (X o)) +
        Real.sqrt (2 * Fintype.card Pl) * ϖ := by
  have h1 := transform_Y_norm_bound (w := w) 1 e.zero_at_special_indices e.lower_bound_function (box_pair_injective e)
    (perturbed_element_construction 1 (e.inverse_sign_indicator a wi) (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi)
      (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.x_implies_M (ν v) y))) X hX
    (independent_box_components e X hX)
  have hF : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.inverse_sign_indicator a wi (X o)) ≤
      Real.sqrt (2 * Fintype.card Pl) * ϖ := by
    have hL : Loc (fun o => e.inverse_sign_indicator a wi (X o)) := hX.1.comp (e.inverse_sign_indicator a wi)
    have hsq := norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hL
    have hH := e.entropy_bound_box_lifting_fundamentals_3 ha main_implication_one_holds_number_theoretic_transfer hw hwH one_le_h left_kernel_of_one_minus_eps X hX sieve_nonzero_cond
    rw [← hϖ] at hH
    have h0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.inverse_sign_indicator a wi (X o)) := norm_nonneg_normed_cone_structure_3 _
    have hP : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq h_varpi_ne_zero, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ϖ]
  refine h1.trans ?_
  change norm_from_origin ((to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.x_implies_M (ν v) y).Y
      (fun o => e.ex a wi (X o)) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.inverse_sign_indicator a wi (X o)) ≤ _
  refine (iterated_step.norm_subadditive_norm_group_action_properties _ _).trans ?_
  rw [norm_smul_nnreal]
  simp only [NNReal.coe_one, one_mul]
  linarith

end spectral_character_approximation.canonical_submodule_pair.box_projection_counting
