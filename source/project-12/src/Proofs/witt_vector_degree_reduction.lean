import Proofs.probabilistic_sum_witt_bound
import Proofs.computable_power_bounds

noncomputable section
namespace bounded_height_framework.E.witt_approximation_core.approximation_transfer_3
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.E.witt_approximation_core

section power_two_le_n
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem algebra_map_on_variables (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    map_stab p dep K (X l) = X (weighted_degree_support.app_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [map_stab, aeval_X, ← weighted_degree_support.coeff_variable_eq_X (p := p) (weighted_degree_support.app_bot h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem base_case_degree_one_graded_ideal_witt_constructions (h1 : ∀ l, dep l = 1) {Q : computable_with_exp_bound K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ map_stab p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := weighted_degree_support.preimage_under_monomial_hom (algebra_map_on_variables (p := p) h0) (R := Q) fun b _ =>
    weighted_degree_support.up_surjective_onto_divisible (fun l l' hl => congrArg (fun w : tree_node_tree_pullback_submodule dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have kernel_nonzero_3 : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have total_coeff_degree : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← weighted_degree_support.weight_of_unit_exponent_embedding_image (p := p) h0]
    exact mem_valuation_set_iff_val_eq.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 kernel_nonzero_3
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, kernel_nonzero_3, fun b hb => ?_, total_coeff_degree a ha, hh⟩
  exact_mod_cast (total_coeff_degree b (mem_support_iff.2 hb)).trans (total_coeff_degree a ha).symm

private theorem single_variable_degree_reduction [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : computable_with_exp_bound K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : computable_with_exp_bound K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weight_eq_submodule p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ alg_hom_eval_shifted p dep _ K Q' ∈ ideal_from_degree_bound p 2 Q := by
  let y : tree_node_tree_pullback_submodule dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_symplectic, hle₁, obtain_extra, hs₁⟩ := ideal_membership_reduction hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := degree_reduction_step_graded_ideal_witt_constructions_2 hy hy0 hQ₁ h_symplectic hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := weighted_degree_support.weighted_homogeneous_degree_nonneg hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact membership_level_subadditivity obtain_extra hD'

end power_two_le_n

theorem alg_closed_implies_el_witt_vector_polynomial_bounds_3 : algebraically_closed_implies_homogeneous_component := by
  unfold algebraically_closed_implies_homogeneous_component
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
    obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := base_case_degree_one_graded_ideal_witt_constructions h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_delta_le_gamma.trans_le hN), weighted_degree_support.mem_weighted_homogeneous_self (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [recursive_eq]
    have hκ := ih (next_n_formula N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := base_case_degree_one_graded_ideal_witt_constructions h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (h_delta_le_gamma.trans_le hN)), weighted_degree_support.mem_weighted_homogeneous_self (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have linear_le_tower : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := single_variable_degree_reduction linear_le_tower hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, k_nonneg, hS'⟩ := weighted_degree_support.decrease_exponent_preserves_bounds h0 linear_le_tower hS
    obtain ⟨h, δ, hh, hδ, height_discriminant, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' k_nonneg hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right height_discriminant, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← frobenius_lift_composes_with_algebra_map hle k_nonneg h, h2]
    exact membership_level_subadditivity hD (frobenius_lift_preserves_filtration hle hb)

theorem local_factorization_implies_instruction_term_witt_vector_polynomial_bounds_3 : local_prop := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_in_gamma_set hP hP0
  have h_log_deriv_mem : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_closed_sublevel_iff.1 (polynomial_degree_bound_graded_ideal_witt_constructions h1) a ha
    rw [mem_valuation_set_iff_val_eq.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (const_fin_fun 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_log_deriv_mem
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (filtration_membership_span_decomposition hγ (algebra_map_homogeneous_degree_bound (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := mem_derivative_graded_ideal_witt_constructions_3 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end bounded_height_framework.E.witt_approximation_core.approximation_transfer_3
