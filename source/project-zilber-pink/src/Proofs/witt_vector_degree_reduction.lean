import Proofs.probabilistic_sum_witt_bound
import Proofs.computable_power_bounds

noncomputable section
namespace bounded_height_framework.E.witt_approximation_core.polynomial_function_family
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.E.witt_approximation_core

section nsmul_2
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem algebra_map_on_variables (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    conjugate_tau p dep K (X l) = X (weighted_degree_support.bot_2 h0 l) ^ p ^ (dep l - 1) := by
  rw [conjugate_tau, aeval_X, ← weighted_degree_support.witt_vector_X_coeff (p := p) (weighted_degree_support.bot_2 h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem homogeneous_decomposition_unit_degree (h1 : ∀ l, dep l = 1) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ conjugate_tau p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := weighted_degree_support.up_preimage_exists (algebra_map_on_variables (p := p) h0) (R := Q) fun b _ =>
    weighted_degree_support.up_surjective_x (fun l l' hl => congrArg (fun w : tree_node_tree_pullback_submodule dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have kernel_nonzero : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have total_coeff_degree : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← weighted_degree_support.up_weight_identity (p := p) h0]
    exact mem_gr_bner_basis_criterion.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 kernel_nonzero
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, kernel_nonzero, fun b hb => ?_, total_coeff_degree a ha, hh⟩
  exact_mod_cast (total_coeff_degree b (mem_support_iff.2 hb)).trans (total_coeff_degree a ha).symm

private theorem step_option_elim_commutes [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : main_hypotheses_bundle_automorphic_transfer_framework_2 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weight_eq_submodule p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ alg_hom_eval_shifted p dep _ K Q' ∈ ideal_from_bounded_degree_elements p 2 Q := by
  let y : tree_node_tree_pullback_submodule dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_symplectic_5, hle₁, obtain_extra_2, hs₁⟩ := existence_of_bounded_degree_nonzero_element hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := degree_reduction_step_graded_ideal_witt_constructions_3 hy hy0 hQ₁ h_symplectic_5 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := weighted_degree_support.weight_bound_nonneg_weighted_homogeneous_derivative_embedding hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact weighted_degree_triangle_inequality obtain_extra_2 hD'

end nsmul_2

theorem alg_closed_implies_el_main : alg_closed_implies_el_weighted_degree_support := by
  unfold alg_closed_implies_el_weighted_degree_support
  intro S
  induction S with
  | zero =>
    intro N₁
    show hilbert_property_bound 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := homogeneous_decomposition_unit_degree h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_delta_le_gamma.trans_le hN), weighted_degree_support.mem_ball_self_2 (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [recursive_eq]
    have hκ := ih (mem_pow_mul_E N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := homogeneous_decomposition_unit_degree h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (h_delta_le_gamma.trans_le hN)), weighted_degree_support.mem_ball_self_2 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have linear_le_tower : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := step_option_elim_commutes linear_le_tower hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, k_nonneg, hS'⟩ := weighted_degree_support.update_dep_bound h0 linear_le_tower hS
    obtain ⟨h, δ, hh, hδ, height_discriminant, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' k_nonneg hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right height_discriminant, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← frobenius_commutes_with_map_graded_ideal_witt_constructions hle k_nonneg h, h2]
    exact weighted_degree_triangle_inequality hD (frobenius_preserves_weighted_degree_graded_ideal_witt_constructions hle hb)

theorem local_factorization_implies_instruction_term_witt_vector_polynomial_bounds_3 : local_prop := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := nonzero_element_has_homogeneous_component hP hP0
  have h_log_deriv_mem : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_closed_sublevel_iff.1 (weighted_poly_set_bound_by_height h1) a ha
    rw [mem_gr_bner_basis_criterion.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (const_fin_fun 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_log_deriv_mem
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (weighted_degree_span_characterization hγ (frobenius_preserves_homogeneity (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := derivative_in_weighted_poly_set h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end bounded_height_framework.E.witt_approximation_core.polynomial_function_family
