module
public import Proofs.degree_bound_ideal
import Proofs.degree_shift_injectivity
import Proofs.derivation_support_vanishing

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep h_dep : ι → ℕ} {K : Type} [Field K]

variable (p K dep h_dep) in
def alg_hom_eval_shifted : computable_with_exp_bound K h_dep →ₐ[K] computable_with_exp_bound K dep := ev K h_dep (valuation_ring_structure.iterated_frobenius (fun l => dep l - h_dep l) (teichm_ller_lift p dep K))

variable (p K dep) in
def map_stab : MvPolynomial ι K →ₐ[K] computable_with_exp_bound K dep := aeval fun l => (teichm_ller_lift p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem derivative_preserves_membership_bound {c : ℝ} {Q R : computable_with_exp_bound K dep} (h : R ∈ ideal_from_degree_bound p c Q) (I : grid_index_type dep) : D p K I R ∈ ideal_from_degree_bound p (c + max_fiber_cardinality p 1 I) Q :=
  weighted_degree_support.derivative_shifts_weighted_homogeneous h I

theorem membership_level_subadditivity {c c' : ℝ} {Q R : computable_with_exp_bound K dep} (h : R ∈ ideal_from_degree_bound p c Q) : ideal_from_degree_bound p c' R ≤ ideal_from_degree_bound p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact weighted_degree_support.monotone_in_c_weighted_homogeneous_derivative_embedding (by linarith) Q (derivative_preserves_membership_bound h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem frobenius_lift_on_variables [CharP K p] (h : ∀ l, h_dep l ≤ dep l) (v : tree_node_tree_pullback_submodule h_dep) :
    alg_hom_eval_shifted p dep h_dep K (X v) = X (weighted_degree_support.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h v) ^ p ^ (dep v.1.1 - h_dep v.1.1) := by
  rw [alg_hom_eval_shifted, ev_variable, valuation_ring_structure.iterated_frobenius, WittVector.iterate_frobenius_coeff, ← weighted_degree_support.coeff_variable_eq_X (p := p) (weighted_degree_support.subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h v)]
  rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem algebra_map_on_variables (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    map_stab p dep K (X l) = X (weighted_degree_support.app_bot h0 l) ^ p ^ (dep l - 1) := by
  rw [map_stab, aeval_X, ← weighted_degree_support.coeff_variable_eq_X (p := p) (weighted_degree_support.app_bot h0 l)]
  rfl

theorem frobenius_lift_preserves_filtration [CharP K p] (h : ∀ l, h_dep l ≤ dep l) {c : ℝ} {Q R : computable_with_exp_bound K h_dep} (hR : R ∈ ideal_from_degree_bound p c Q) :
    alg_hom_eval_shifted p dep h_dep K R ∈ ideal_from_degree_bound p c (alg_hom_eval_shifted p dep h_dep K Q) :=
  weighted_degree_support.phantom_ball_preserved_under_ring_hom (frobenius_lift_on_variables h) hR

theorem frobenius_lift_composes_with_algebra_map [CharP K p] (h : ∀ l, h_dep l ≤ dep l) (h0 : ∀ l, 1 ≤ h_dep l) (f : MvPolynomial ι K) :
    alg_hom_eval_shifted p dep h_dep K (map_stab p h_dep K f) = map_stab p dep K f := by
  have : (alg_hom_eval_shifted p dep h_dep K).comp (map_stab p h_dep K) = map_stab p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - h_dep l + (h_dep l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, algebra_map_on_variables h0, map_pow, frobenius_lift_on_variables h, algebra_map_on_variables fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f

theorem algebra_map_homogeneous_degree_bound (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    map_stab p dep K f ∈ weight_eq_submodule p dep K 1 δ := by
  refine mem_valuation_set_iff_val_eq.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := weighted_degree_support.support_of_image_bounded (algebra_map_on_variables h0) hb
  rw [weighted_degree_support.weight_of_unit_exponent_embedding_image h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

theorem degree_reduction_step_graded_ideal_witt_constructions_2 [CharP K p] [Infinite K] {y : tree_node_tree_pullback_submodule dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : computable_with_exp_bound K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) (hs : Q ∈ supported K {u : tree_node_tree_pullback_submodule dep | u ≠ y}) :
    ∃ (Q' : computable_with_exp_bound K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weight_eq_submodule p _ K 1 γ' ∧ γ' ≤ γ ∧
      alg_hom_eval_shifted p dep _ K Q' ∈ ideal_from_degree_bound p 1 Q := by
  obtain ⟨R, γ', hR, h_derivative_bound, hγ', rational_submodule_ext, hRs, r_nonneg⟩ := weighted_degree_support.exists_restricted_derivative_bound hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := weighted_degree_support.intermediate_field_surj_onto (frobenius_lift_on_variables hle) h_derivative_bound
    (fun b hb w hw => by
      have exists_lift_with_decomposition := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at exists_lift_with_decomposition
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact weighted_degree_support.supported_iff_vanishing_on_y.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact weighted_degree_support.pderiv_zero_implies_divisibility (r_nonneg w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ rational_submodule_ext⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])

omit [DecidableEq ι] in
private theorem base_case_degree_one_graded_ideal_witt_constructions (h1 : ∀ l, dep l = 1) {Q : computable_with_exp_bound K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ map_stab p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := weighted_degree_support.preimage_under_monomial_hom (algebra_map_on_variables (p := p) h0) (R := Q) fun b _ =>
    weighted_degree_support.up_surjective_onto_divisible (fun l l' hl => congrArg (fun w : tree_node_tree_pullback_submodule dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have kernel_nonzero : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have total_coeff_degree : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← weighted_degree_support.weight_of_unit_exponent_embedding_image (p := p) h0]
    exact mem_valuation_set_iff_val_eq.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 kernel_nonzero
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, kernel_nonzero, fun b hb => ?_, total_coeff_degree a ha, hh⟩
  exact_mod_cast (total_coeff_degree b (mem_support_iff.2 hb)).trans (total_coeff_degree a ha).symm

private theorem single_variable_degree_reduction [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : computable_with_exp_bound K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : computable_with_exp_bound K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ weight_eq_submodule p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ alg_hom_eval_shifted p dep _ K Q' ∈ ideal_from_degree_bound p 2 Q := by
  let y : tree_node_tree_pullback_submodule dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_symplectic_2, hle₁, obtain_extra, hs₁⟩ := ideal_membership_reduction hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := degree_reduction_step_graded_ideal_witt_constructions_2 hy hy0 hQ₁ h_symplectic_2 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := weighted_degree_support.weighted_homogeneous_degree_nonneg hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact membership_level_subadditivity obtain_extra hD'

theorem main_degree_bound_existence_graded_ideal_witt_constructions (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : computable_with_exp_bound K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weight_eq_submodule p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ map_stab p dep K h ∈ ideal_from_degree_bound p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_delta_le_gamma, rfl⟩ := base_case_degree_one_graded_ideal_witt_constructions h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_delta_le_gamma.trans_le hN), weighted_degree_support.mem_weighted_homogeneous_self (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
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

theorem filtration_membership_span_decomposition {c γ δ : ℝ} {Q R : computable_with_exp_bound K dep} (hQ : Q ∈ weight_eq_submodule p dep K 1 γ) (hR : R ∈ weight_eq_submodule p dep K 1 δ)
    (h : R ∈ ideal_from_degree_bound p c Q) :
    R ∈ Submodule.span K {x | ∃ I : grid_index_type dep, max_fiber_cardinality p 1 I ≤ c ∧ ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 δ, x = D p K I Q * A} := by
  have hc := weighted_degree_support.comp_mul_decomposition (δ := δ) hQ h 1
  rwa [mul_one, weighted_degree_support.comp_same_degree_id hR] at hc

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
