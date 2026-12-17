import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function good_polynomial_condition_approximation_framework)

private theorem unit_scaling_preserves_matrix_property {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (witt_vector_over_Zp p)) (c : σ → witt_vector_over_Zp p) (hc : ∀ α, IsUnit (c α)) :
    matrix_factorization_of_submodule (Matrix.of fun α l => c α * w α l) ↔ matrix_factorization_of_submodule w := by
  let v : σ → (probabilistic_independence_bounds.positive_valuation_set p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold matrix_factorization_of_submodule
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold matrix_factorization_of_submodule
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.e7_structure) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem unit_scaling_preserves (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (u : σ → A.main_hypotheses_bundle_automorphic_transfer_framework_2)
    (hu : ∀ α, IsUnit (P.2 (u α))) : cone_relation P (scaled_weight_main_estimates_and_descent u w) ↔ cone_relation P w := by
  have h := unit_scaling_preserves_matrix_property (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [cone_relation, scaled_weight_main_estimates_and_descent, map_mul] using h

omit [DecidableEq σ] in
private theorem unit_scaling_preserves_S_property (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (u : σ → A.main_hypotheses_bundle_automorphic_transfer_framework_2)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.ratfunc_eval_and_deriv_pair P Z (scaled_weight_main_estimates_and_descent u w) a y e p ↔ S.ratfunc_eval_and_deriv_pair P Z w a y e p := by
  have existence_special_eigenvector : cone_relation P w → ∀ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p →
      S.scaled_y0 (scaled_weight_main_estimates_and_descent u w) a P E = S.scaled_y0 w a P E := by
    intro hw E hE
    have h := (S.cont P hP).derivation_orbit_set.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [algebraic_cocycle_data.scaled_y0, scaled_weight_main_estimates_and_descent, map_mul] using h
  rw [algebraic_cocycle_data.ratfunc_eval_and_deriv_pair, algebraic_cocycle_data.ratfunc_eval_and_deriv_pair, unit_scaling_preserves P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← existence_special_eigenvector hw E hE]
    exact h E hE
  · rw [existence_special_eigenvector hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem coeff_zero_of_modified_weight (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (α γ β : σ) (l : 𝒜) :
    (P.2 (modified_weights (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [modified_weights, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem constant_frame_preservation [Finite σ] (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) {α γ : σ} (hαγ : α ≠ γ)
    (hw : cone_relation P w) : cone_relation P (modified_weights (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [cone_relation, matrix_factorization_of_submodule, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, coeff_zero_of_modified_weight,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem swap_invariance_of_relation (hPK : embedding_exists) (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.ratfunc_eval_and_deriv_pair P Z w a y e p) :
    S.ratfunc_eval_and_deriv_pair P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem monotone_weight_modification_preserves_relation (hPK : embedding_exists) (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) {α γ : σ} (hαγ : α ≠ γ)
    (h_pos_zero_two : ∀ l, tag_of (fun j => a (α, j)) l ≤ tag_of (fun j => a (γ, j)) l)
    (h : S.ratfunc_eval_and_deriv_pair P Z w a y e p) :
    S.ratfunc_eval_and_deriv_pair P Z (modified_weights (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨constant_frame_preservation P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).apply_equiv_x _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr h_pos_zero_two]
  exact h E hE

theorem main_result_hypothesis_triple_one : hypothesis_triple_1 := by
  intro hPK term_othkrs A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => unit_scaling_preserves_S_property S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ h_intro_93 hM h_mul_vec_zero h
  have norm_times_unit : IsUnit ((N : witt_vector_over_Zp P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact h_mul_vec_zero
  have hN : IsUnit (P.2 (-(N : A.main_hypotheses_bundle_automorphic_transfer_framework_2))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left norm_times_unit).neg
  have boolean_component_weight : IsUnit (P.2 (v : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right norm_times_unit
  have h_pos_zero_two : ∀ l, tag_of (fun j => index_indicator (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      tag_of (fun j => index_indicator (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (term_othkrs S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 h_intro_93) h2
    · exact zero_le
    · exact le_rfl
  have h2 := swap_invariance_of_relation S P hPK hP Z _ _ y e p α γ h
  have h3 := (unit_scaling_preserves_S_property S P hP Z _ (Function.update 1 α (-(N : A.main_hypotheses_bundle_automorphic_transfer_framework_2)))
    (index_indicator (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := monotone_weight_modification_preserves_relation S P hPK hP Z _ _ y e p 1 hαγ h_pos_zero_two h3
  have h5 := (unit_scaling_preserves_S_property S P hP Z _ (Function.update 1 γ (v : A.main_hypotheses_bundle_automorphic_transfer_framework_2))
    (index_indicator (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using boolean_component_weight
      · simp [hβ]).2 h4
  convert h5 using 2
  have h_main_eq : ((M : ℤ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [modified_weights, scaled_weight_main_estimates_and_descent, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases h_beta_eq_gamma : β = γ
    · subst h_beta_eq_gamma
      simp [hαγ, hβα, Equiv.swap_apply_right, h_main_eq]
      ring
    · simp [hβα, h_beta_eq_gamma, Ne.symm hβα, Ne.symm h_beta_eq_gamma, Equiv.swap_apply_of_ne_of_ne hβα h_beta_eq_gamma]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
