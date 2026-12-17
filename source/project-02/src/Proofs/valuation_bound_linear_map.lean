import Proofs.partial_fraction_poles

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.partial_fraction_valuation

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {S : galois_frame_structure L}
  (X : Frame Ω F) (M : reduction_problem_data Ω F S)

def linear_map_mul_eval (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) (g : F) : F →ₗ[Ω] Ω where
  toFun q := X.residue_map_abbrev y (g * q)
  map_add' q q' := by
    rw [mul_add]
    exact (hC.h_frame_map_linearity Ω F X y _ _ 0).1
  map_smul' c q := by
    rw [Algebra.smul_def, mul_left_comm, (hC.h_frame_map_linearity Ω F X y _ 0 c).2]
    rfl

theorem linear_map_mul_eval_apply (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) (g q : F) : linear_map_mul_eval X hC y g q = X.residue_map_abbrev y (g * q) := rfl

omit [Algebra L Ω] [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem valuation_bound_on_span_partial_fraction_valuation {ρ : ℕ} (b : Valuation Ω ℝ≥0) (ν : F → ℝ≥0) {η : Fin ρ → F} {w : Fin ρ → Ω}
    (hon : orthogonal_basis b ν fun j => (w j)⁻¹ • η j) (φ : F →ₗ[Ω] Ω) (hφ : ∀ k, b (φ (η k)) ≤ b (w k)) {q : F}
    (hq : q ∈ Submodule.span Ω (Set.range η)) : b (φ q) ≤ ν q := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hq
  have hw : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hon.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hon.witt_map_zero] at h1
    exact zero_ne_one h1
  have e : ∑ k, a k • η k = ∑ k, (a k * w k) • (w k)⁻¹ • η k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hw k), mul_one]
  have h := hon fun k => a k * w k
  simp only at h
  rw [e, h, ← e, map_sum]
  refine b.map_sum_le fun k _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  calc b (a k) * b (φ (η k)) ≤ b (a k) * b (w k) := mul_le_mul_of_nonneg_left (hφ k) zero_le
    _ = b (a k * w k) := (map_mul _ _ _).symm
    _ ≤ _ := Finset.le_sup (f := fun i => b (a i * w i)) (Finset.mem_univ k)

theorem length_bound_via_parameters (hC : conjecture_bundle_reduced_basis_valuation) {b : Valuation Ω ℝ≥0} (hF : correlation_vanishing_condition X b M) (hb2 : b 2 = 1) {β : S.dependent_pair_type}
    (hβ : β ∈ S.count_in_N) {c : Ω} (hc : c ≠ 0) {y y' : valuation_subring_data_reduced_basis_valuation Ω F} (hy : M.Over y β) (hy' : M.Over y' β)
    (hres : ∀ y'' ∈ ({y, y'} : Set (valuation_subring_data_reduced_basis_valuation Ω F)), ∀ a, y''.upper_tail_sup 0 a →
      2 * c * X.residue_map_abbrev y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.H_dominates_image β)))) = y''.val a)
    (complex_sign_to_zmod2 : ∀ a ∈ M.computable_with_exp_bound β, (∃ a' ∈ M.computable_with_exp_bound β, ∃ a'' ∈ M.computable_with_exp_bound β, a = M.par β * a' + M.par (S.H_dominates_image β) * a'') →
      b (y.val a + y'.val a) ≤ b c)
    {η : F} {torsion_implies_linear_action δ : Ω} (hwk : torsion_implies_linear_action ≠ 0) (hδ : δ = 0 ∨ torsion_implies_linear_action = c ∧ δ = 1)
    (hη : ∃ a ∈ M.computable_with_exp_bound β, ∃ a' ∈ M.computable_with_exp_bound β, torsion_implies_linear_action⁻¹ • η * M.gen X β ^ 2 - algebraMap Ω F δ =
      M.par β * a + M.par (S.H_dominates_image β) * a') :
    b (δ - (X.residue_map_abbrev y (partial_fraction_simple_pole X M β * η) + X.residue_map_abbrev y' (partial_fraction_simple_pole X M β * η))) ≤ b torsion_implies_linear_action := by
  obtain ⟨a, ha, a', ha', he⟩ := hη
  have h_derivation_6 : M.par β * a + M.par (S.H_dominates_image β) * a' ∈ M.computable_with_exp_bound β := by
    have hp' : M.par (S.H_dominates_image β) ∈ M.computable_with_exp_bound β := by
      rw [← M.module_map_invariance β]
      exact hF.h_correlation_vanishing _
    rw [← M.mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation hC β] at ha ha' hp' ⊢
    exact add_mem (mul_mem ((M.mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation hC β).2 (hF.h_correlation_vanishing β)) ha) (mul_mem hp' ha')
  have h2 : (2 : Ω) ≠ 0 := fun h => by
    rw [h, map_zero] at hb2
    exact zero_ne_one hb2
  obtain ⟨-, hx, -, hxy⟩ := hF.node β hβ
  have hg0 := hF.nilpotent_index_existence β
  have h_eta_cont_diff : partial_fraction_simple_pole X M β * η = algebraMap Ω F torsion_implies_linear_action *
      (algebraMap Ω F δ * (1 / (M.gen X β * M.par β * (M.par β - M.par (S.H_dominates_image β)))) +
        (M.par β * a + M.par (S.H_dominates_image β) * a') / (M.gen X β * M.par β * (M.par β - M.par (S.H_dominates_image β)))) := by
    rw [← he, Algebra.smul_def, map_inv₀]
    unfold partial_fraction_simple_pole
    have hw : algebraMap Ω F torsion_implies_linear_action ≠ 0 := (map_ne_zero _).2 hwk
    field_simp
    ring
  have h_det_bound_4 : ∀ y'' ∈ ({y, y'} : Set (valuation_subring_data_reduced_basis_valuation Ω F)), M.Over y'' β →
      2 * c * X.residue_map_abbrev y'' (partial_fraction_simple_pole X M β * η) = torsion_implies_linear_action * (δ + y''.val (M.par β * a + M.par (S.H_dominates_image β) * a')) := by
    intro y'' h_destructured_2 prime_spec_base_iff
    have h1 := hres y'' h_destructured_2 1 (by simpa using y''.zero_algebraMap hC.trivial_on_base 1)
    have h3 := hres y'' h_destructured_2 _ (h_derivation_6.1 y'' prime_spec_base_iff)
    rw [y''.ring_hom_preserves_one_discriminant_height_main hC] at h1
    rw [h_eta_cont_diff, (hC.h_frame_map_linearity Ω F X y'' _ 0 torsion_implies_linear_action).2, (hC.h_frame_map_linearity Ω F X y'' _ _ 0).1,
      (hC.h_frame_map_linearity Ω F X y'' _ 0 δ).2]
    linear_combination torsion_implies_linear_action * δ * h1 + torsion_implies_linear_action * h3
  have hR := h_det_bound_4 y (by simp) hy
  have hR' := h_det_bound_4 y' (by simp) hy'
  have hμ := complex_sign_to_zmod2 _ h_derivation_6 ⟨a, ha, a', ha', rfl⟩
  have e1 : X.residue_map_abbrev y (partial_fraction_simple_pole X M β * η) = torsion_implies_linear_action * (δ + y.val (M.par β * a + M.par (S.H_dominates_image β) * a')) / (2 * c) := by
    rw [← hR]
    field_simp
  have e2 : X.residue_map_abbrev y' (partial_fraction_simple_pole X M β * η) =
      torsion_implies_linear_action * (δ + y'.val (M.par β * a + M.par (S.H_dominates_image β) * a')) / (2 * c) := by
    rw [← hR']
    field_simp
  have key : δ - (X.residue_map_abbrev y (partial_fraction_simple_pole X M β * η) + X.residue_map_abbrev y' (partial_fraction_simple_pole X M β * η)) =
      -(torsion_implies_linear_action * (y.val (M.par β * a + M.par (S.H_dominates_image β) * a') + y'.val (M.par β * a + M.par (S.H_dominates_image β) * a'))) /
        (2 * c) := by
    rw [e1, e2]
    rcases hδ with rfl | ⟨rfl, rfl⟩
    · field_simp
      ring
    · field_simp
      ring
  have hbc : 0 < b c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc)
  rw [key, map_div₀, Valuation.map_neg, map_mul, map_mul, hb2, one_mul, div_le_iff₀ hbc]
  exact mul_le_mul_of_nonneg_left hμ zero_le

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.partial_fraction_valuation
