module
public import Proofs.bounded_degree_ideal
import Proofs.degree_shift_embedding
import Proofs.poly_support_derivations

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep h_dep : ι → ℕ} {K : Type}
  [Field K]

variable (p K dep h_dep) in
def alg_hom_eval_shifted : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K dep := ev K h_dep (triplet_structure.main_conclusion_under_induction (fun l => dep l - h_dep l) (teichm_ller_lift p dep K))

variable (p K dep) in
def conjugate_tau : MvPolynomial ι K →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K dep := aeval fun l => (teichm_ller_lift p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem derivative_preserves_weighted_degree {c : ℝ} {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (h : R ∈ ideal_from_bounded_degree_elements p c Q) (I : spanning_communicator_condition dep) :
    D p K I R ∈ ideal_from_bounded_degree_elements p (c + degree_2 p 1 I) Q :=
  weighted_degree_support.derivative_shifts_ball h I

theorem weighted_degree_triangle_inequality {c c' : ℝ} {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (h : R ∈ ideal_from_bounded_degree_elements p c Q) : ideal_from_bounded_degree_elements p c' R ≤ ideal_from_bounded_degree_elements p (c + c') Q :=
  Ideal.span_le.2 fun _ ⟨I, hI, hx⟩ => hx ▸ weighted_degree_support.norm_ball_monotone_weighted_homogeneous_derivative_embedding (by linarith) Q (derivative_preserves_weighted_degree h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem frobenius_power_computation [CharP K p] (h : ∀ l, h_dep l ≤ dep l) (v : tree_node_tree_pullback_submodule h_dep) :
    alg_hom_eval_shifted p dep h_dep K (X v) = X (weighted_degree_support.hom_to_matroid h v) ^ p ^ (dep v.1.1 - h_dep v.1.1) := by
  rw [alg_hom_eval_shifted, ev_coeff, triplet_structure.main_conclusion_under_induction, WittVector.iterate_frobenius_coeff]
  exact congrArg (· ^ _) (weighted_degree_support.witt_vector_X_coeff (p := p) (weighted_degree_support.hom_to_matroid h v))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem algebra_map_on_variables (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    conjugate_tau p dep K (X l) = X (weighted_degree_support.bot_2 h0 l) ^ p ^ (dep l - 1) := by
  rw [conjugate_tau, aeval_X]
  exact congrArg (· ^ _) (weighted_degree_support.witt_vector_X_coeff (p := p) (weighted_degree_support.bot_2 h0 l))

theorem frobenius_preserves_weighted_degree_graded_ideal_witt_constructions [CharP K p] (h : ∀ l, h_dep l ≤ dep l) {c : ℝ} {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep}
    (hR : R ∈ ideal_from_bounded_degree_elements p c Q) : alg_hom_eval_shifted p dep h_dep K R ∈ ideal_from_bounded_degree_elements p c (alg_hom_eval_shifted p dep h_dep K Q) :=
  weighted_degree_support.frobenius_preserves_newton_polygon (frobenius_power_computation h) hR

theorem frobenius_commutes_with_map_graded_ideal_witt_constructions [CharP K p] (h : ∀ l, h_dep l ≤ dep l) (h0 : ∀ l, 1 ≤ h_dep l)
    (f : MvPolynomial ι K) : alg_hom_eval_shifted p dep h_dep K (conjugate_tau p h_dep K f) = conjugate_tau p dep K f := by
  show ((alg_hom_eval_shifted p dep h_dep K).comp (conjugate_tau p h_dep K)) f = conjugate_tau p dep K f
  refine AlgHom.congr_fun (algHom_ext fun l => ?_) f
  rw [AlgHom.comp_apply, algebra_map_on_variables h0, map_pow, frobenius_power_computation h, algebra_map_on_variables fun l => (h0 l).trans (h l), ← pow_mul,
    ← pow_add]
  congr 2
  exact tsub_add_tsub_cancel (h l) (h0 l)

theorem frobenius_preserves_homogeneity (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    conjugate_tau p dep K f ∈ weight_eq_submodule p dep K 1 δ := by
  rw [mem_gr_bner_basis_criterion]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := weighted_degree_support.up_support_preimage (algebra_map_on_variables h0) hb
  rw [weighted_degree_support.up_weight_identity h0, hf (mem_support_iff.1 ha)]

theorem degree_reduction_step_graded_ideal_witt_constructions_3 [CharP K p] [Infinite K] {y : tree_node_tree_pullback_submodule dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ)
    (hs : Q ∈ supported K {u : tree_node_tree_pullback_submodule dep | u ≠ y}) :
    ∃ (Q' : main_hypotheses_bundle_automorphic_transfer_framework_2 K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weight_eq_submodule p _ K 1 γ' ∧
      γ' ≤ γ ∧ alg_hom_eval_shifted p dep _ K Q' ∈ ideal_from_bounded_degree_elements p 1 Q := by
  obtain ⟨R, γ', hR, h_derivative_bound, hγ', rational_submodule_ext, hRs, r_nonneg⟩ := weighted_degree_support.derivative_factorization_at_y hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    rw [Function.update_apply]; split_ifs with hl <;> (try subst hl) <;> omega
  have hwy : ∀ w : tree_node_tree_pullback_submodule dep, w.1.1 = y.1.1 → y.1.2 ≤ w.1.2 → w = y := fun w hl hj =>
    Subtype.ext (Prod.ext hl (by have hw := w.2; rw [hl] at hw; omega))
  obtain ⟨Q', hQ', hQR⟩ := weighted_degree_support.coeffs_in_range_implies_lift (frobenius_power_computation hle) h_derivative_bound
    (fun b hb w hw => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self] at hw
        rw [hwy w hl hw]
        exact weighted_degree_support.supported_iff_coefficient_vanishes.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        exact absurd w.2 (not_lt.2 hw))
    (fun b hb w => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact weighted_degree_support.pderiv_zero_implies_p_divides_exponent (r_nonneg w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  exact ⟨Q', γ', fun h0 => hR (hQR.symm.trans (h0 ▸ map_zero _)), hQ', hγ', hQR ▸ rational_submodule_ext⟩

omit [DecidableEq ι] in
private theorem homogeneous_decomposition_unit_degree (h1 : ∀ l, dep l = 1) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      conjugate_tau p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  have hbot : ∀ w : tree_node_tree_pullback_submodule dep, weighted_degree_support.bot_2 h0 w.1.1 = w := fun w => by
    have hw := w.2
    rw [h1] at hw
    exact Subtype.ext (Prod.ext rfl (show 0 = w.1.2 by omega))
  obtain ⟨h, hh, hs⟩ := weighted_degree_support.up_preimage_exists (algebra_map_on_variables (p := p) h0) (R := Q) fun b _ =>
    weighted_degree_support.up_surjective_x (fun l l' e => congrArg (fun w : tree_node_tree_pullback_submodule dep => w.1.1) e)
      (fun w hw => (hw ⟨w.1.1, hbot w⟩).elim) fun l => by simp [h1]
  have kernel_nonzero : h ≠ 0 := fun e => hQ (hh.symm.trans (e ▸ map_zero _))
  have total_coeff_degree : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha =>
    (weighted_degree_support.up_weight_identity (p := p) h0 a).symm.trans (mem_gr_bner_basis_criterion.1 hγ _ (hs a ha))
  obtain ⟨a, ha⟩ := support_nonempty.2 kernel_nonzero
  exact ⟨h, _, kernel_nonzero, fun b hb => Nat.cast_injective ((total_coeff_degree b (mem_support_iff.2 hb)).trans
    (total_coeff_degree a ha).symm), total_coeff_degree a ha, hh⟩

private theorem step_option_elim_commutes [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : main_hypotheses_bundle_automorphic_transfer_framework_2 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weight_eq_submodule p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ alg_hom_eval_shifted p dep _ K Q' ∈ ideal_from_bounded_degree_elements p 2 Q := by
  let y : tree_node_tree_pullback_submodule dep := ⟨(l, dep l - 1), by show dep l - 1 < dep l; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by show dep l - 1 + 1 = dep l; omega
  have hy0 : y.1.2 ≠ 0 := by show dep l - 1 ≠ 0; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_symplectic_5, hle₁, obtain_extra_2, hs₁⟩ :=
    existence_of_bounded_degree_nonzero_element hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := degree_reduction_step_graded_ideal_witt_constructions_3 hy hy0 hQ₁ h_symplectic_5 hs₁
  have hsq : (γ + 1) * γ ≤ ((N₁ : ℝ) + 1) * N₁ :=
    mul_le_mul (by linarith) hN (weighted_degree_support.weight_bound_nonneg_weighted_homogeneous_derivative_embedding hQ hγ) (by positivity)
  refine ⟨Q', γ', hQ', hγ', by push_cast; linarith, ?_⟩
  exact (by norm_num : (1 : ℝ) + 1 = 2) ▸ weighted_degree_triangle_inequality obtain_extra_2 hD'

theorem bounded_degree_frobenius_approximation (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ weight_eq_submodule p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        conjugate_tau p dep K h ∈ ideal_from_bounded_degree_elements p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hS) l (Finset.mem_univ l)
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := homogeneous_decomposition_unit_degree h1 hQ hγ
    exact ⟨h, δ, hh, hδ, by exact_mod_cast h_delta_le_gamma.trans_le hN, weighted_degree_support.mem_ball_self_2 (by norm_num) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := homogeneous_decomposition_unit_degree h1 hQ hγ
      refine ⟨h, δ, hh, hδ, le_max_of_le_left ?_, weighted_degree_support.mem_ball_self_2 (by positivity) _⟩
      exact_mod_cast h_delta_le_gamma.trans_le hN
    push_neg at h1
    obtain ⟨l, hl⟩ := h1
    have linear_le_tower : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      step_option_elim_commutes linear_le_tower hQ hγ hN (lt_of_le_of_lt (le_max_left _ _) hp)
    obtain ⟨hle, k_nonneg, hS'⟩ := weighted_degree_support.update_dep_bound h0 linear_le_tower hS
    obtain ⟨h, δ, hh, hδ, height_discriminant, hb⟩ :=
      hκ p (lt_of_le_of_lt (le_max_right _ _) hp) K ι _ Q' γ' k_nonneg hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, height_discriminant.trans (le_max_right _ _), ?_⟩
    have key := weighted_degree_triangle_inequality hD (frobenius_preserves_weighted_degree_graded_ideal_witt_constructions hle hb)
    rw [frobenius_commutes_with_map_graded_ideal_witt_constructions hle k_nonneg h] at key
    convert key using 2; push_cast; ring

theorem weighted_degree_span_characterization {c γ δ : ℝ} {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hQ : Q ∈ weight_eq_submodule p dep K 1 γ) (hR : R ∈ weight_eq_submodule p dep K 1 δ)
    (h : R ∈ ideal_from_bounded_degree_elements p c Q) :
    R ∈ Submodule.span K
      {x | ∃ I : spanning_communicator_condition dep, degree_2 p 1 I ≤ c ∧ ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 δ, x = D p K I Q * A} := by
  simpa only [mul_one, weighted_degree_support.comp_same_degree_id hR] using weighted_degree_support.comp_product_in_span (δ := δ) hQ h 1

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
