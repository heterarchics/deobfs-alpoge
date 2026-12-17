module
public import Proofs.graded_ideal_eval_shift
import Proofs.bivariate_polynomial_involution
import Proofs.witt_vector_ghost_components_2

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (K) in
def linear_combination_of_evaluations (v : Fin 3) : MvPolynomial (Fin 2) K := ![X 0, X 1, X 0 + X 1] v

private theorem linear_form_is_homogeneous_graded_ideal_witt_constructions (v : Fin 3) : (linear_combination_of_evaluations K v).IsHomogeneous 1 := by
  fin_cases v
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)

private theorem product_linear_forms_homogeneous (G' : ℕ) : ((linear_combination_of_evaluations K 1 * linear_combination_of_evaluations K 2) ^ G').IsHomogeneous (2 * G') := by
  have h := ((linear_form_is_homogeneous_graded_ideal_witt_constructions (K := K) 1).mul (linear_form_is_homogeneous_graded_ideal_witt_constructions 2)).pow G'
  rwa [one_add_one_eq_two] at h

theorem eval_family_on_support {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) {v : Fin 3}
    (boolean_component_weight : v ≠ 0) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (linear_combination_of_evaluations K 1 * linear_combination_of_evaluations K 2) ^ G' = h * q₁ + linear_combination_of_evaluations K v ^ G * q₂ := by
  fin_cases v
  · exact absurd rfl boolean_component_weight
  · exact weight_submodule_polynomial_decomposition.x1_x0_plus_x1_power_decomposition h0 hh h1 h2
  · exact weight_submodule_polynomial_decomposition.x0_plus_x1_power_decomposition h0 hh h1 h2

variable (p K m) in
def combined_map_def (G' : ℕ) : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1)) := pair_shift p K m (conjugate_tau p _ K ((linear_combination_of_evaluations K 1 * linear_combination_of_evaluations K 2) ^ G'))

theorem auxiliary_poly_valuation_bound (G' : ℕ) {ω : Fin 7 → ℝ} {τ : ℝ} (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) :
    combined_map_def p K m G' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (τ * (2 * G')) := by
  have h := weight_submodule_polynomial_decomposition.homogeneous_frobenius_valuation_bound (p := p) (m := m) (product_linear_forms_homogeneous (K := K) G') h0 h1
  rwa [show ((2 * G' : ℕ) : ℝ) = 2 * G' by push_cast; ring] at h

theorem auxiliary_poly_nonvanishing [CharP K p] (G' : ℕ) {z : Fin 7 → ℤ} (h1 : ¬ (p : ℤ) ∣ z 1) (h2 : ¬ (p : ℤ) ∣ z 0 + z 1) :
    ev K _ (int_to_witt_vector p K z) (combined_map_def p K m G') ≠ 0 := by
  have pm_intertwining : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have key : (ev K _ (0 : triplet_structure p (Fin 7) K)).comp ((transpose_2 _ K (int_to_witt_vector p K z)).comp ((pair_shift p K m).comp (conjugate_tau p _ K))) =
      aeval fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, weight_submodule_polynomial_decomposition.frobenius_image_of_variable_weight_submodule_polynomial_decomposition,
      weight_submodule_polynomial_decomposition.evaluation_additive_on_variable_power, cong_app_zero, map_add, map_pow, constantCoeff_X, aeval_X, map_intCast,
      zero_pow pm_intertwining, add_zero]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev K _ (int_to_witt_vector p K z) (combined_map_def p K m G') =
      aeval (fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K)) ((linear_combination_of_evaluations K 1 * linear_combination_of_evaluations K 2) ^ G') := by
    rw [← key, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, artin_hasse_schubert_evaluation, triplet_structure.map_teichmuller_2, add_zero]
    rfl
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  have coordinate_satisfies_H : ((z 1 : ℤ) : K) ≠ 0 := fun h => h1 ((CharP.intCast_eq_zero_iff K p _).1 h)
  have hz2 : ((z 0 : ℤ) : K) + ((z 1 : ℤ) : K) ≠ 0 := fun h =>
    h2 ((CharP.intCast_eq_zero_iff K p _).1 (by push_cast; exact h))
  change aeval _ ((X 1 * (X 0 + X 1)) ^ G') ≠ 0
  simp only [map_pow, map_mul, map_add, aeval_X]
  exact pow_ne_zero _ (mul_ne_zero coordinate_satisfies_H hz2)

theorem auxiliary_main_theorem [CharP K p] {v : Fin 3} (boolean_component_weight : v ≠ 0) {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0)
    (hh : h.IsHomogeneous δ) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') {𝒬 : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1)))}
    {μ θ g N : ℝ} (hθ : 0 ≤ θ) (hμ0 : 0 ≤ μ) (hμ : 𝒬 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 μ)
    (hc : conjugate_tau p _ K h ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (δ : ℝ), x = P * A})
    {𝒦 : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1)))}
    (hK : ∀ P ∈ 𝒬, ∀ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (2 * G' + θ) → R ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {4, 5, 6}) θ →
      R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (coefficients_small_mod_p {0, 1}) (4 * θ) → pair_shift p K m P * R ∈ 𝒦)
    (hg : g + 3 * θ < G) (hN : μ + 2 * G' + θ ≤ N) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (special_index_seq (m + 1))} (hQ : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p _ K 1 θ) :
    combined_map_def p K m G' * Q ∈ 𝒦 ⊔ (submodule_inf_two_index p K m v (3 * θ) ⊓ forall_D_t_T_o_m_x_R p _ K N) ⊔ (weight_gt_submodule p _ K (coefficients_small_mod_p {6}) g ⊓ forall_D_t_T_o_m_x_R p _ K N) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hf⟩ := eval_family_on_support h0 hh boolean_component_weight h1 h2
  have hsplit : combined_map_def p K m G' * Q =
      pair_shift p K m (conjugate_tau p _ K h * conjugate_tau p _ K q₁) * Q + pair_shift p K m (conjugate_tau p _ K (linear_combination_of_evaluations K v)) ^ G * (pair_shift p K m (conjugate_tau p _ K q₂) * Q) := by
    rw [combined_map_def, hf, map_add, map_mul, map_mul, map_pow, map_add, map_mul, map_mul, map_pow]
    ring
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  ·
    have h_in_submodule : conjugate_tau p _ K q₁ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun 2 (m + 1)) K 1 ((2 * G' - δ : ℕ) : ℝ) := by
      intro a ha
      exact le_of_eq (frobenius_preserves_homogeneity (fun _ => Nat.succ_pos m) hq₁ ha)
    have hcast : (δ : ℝ) + ((2 * G' - δ : ℕ) : ℝ) = 2 * G' := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hgen : ∀ x ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (δ : ℝ), x = P * A},
        pair_shift p K m (x * conjugate_tau p _ K q₁) * Q ∈ 𝒦 ⊔ (submodule_inf_two_index p K m v (3 * θ) ⊓ forall_D_t_T_o_m_x_R p _ K N) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, hP, A, hA, rfl⟩ := hx
        have hA' : A * conjugate_tau p _ K q₁ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_fin_fun 2 (m + 1)) K 1 (2 * G' : ℝ) := hcast ▸ mem_set_mul_add_grade hA h_in_submodule
        rw [mul_assoc]
        exact weight_submodule_polynomial_decomposition.product_in_submodule_bound v (hμ hP) hA' (fun R hR₁ hR₂ h_remaining_23 => hK P hP R hR₁ hR₂ h_remaining_23) hN hQ
      | zero => simp
      | add x y _ _ hx hy =>
        rw [add_mul, map_add, add_mul]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [smul_mul_assoc, map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ c hx
    exact Submodule.mem_sup_left (hgen _ hc)
  ·
    have h_shift_in_submodule : pair_shift p K m (conjugate_tau p _ K q₂) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((1 : ℝ) * ((2 * G' - G : ℕ) : ℝ)) :=
      weight_submodule_polynomial_decomposition.homogeneous_frobenius_valuation_bound hq₂ le_rfl le_rfl
    have hW := mem_set2_mul_add_grade h_shift_in_submodule hQ
    have g_le_n : (G : ℝ) + (1 * ((2 * G' - G : ℕ) : ℝ) + θ) ≤ N := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have h3 := weight_submodule_polynomial_decomposition.product_decomposition_bound_weight_submodule_polynomial_decomposition (m := m) v hg g_le_n hW
    exact SetLike.le_def.1 (sup_le_sup_right le_sup_right _) h3

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
