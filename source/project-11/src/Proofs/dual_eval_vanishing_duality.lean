module

public import Proofs.dual_module_eventually_fixing

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.duality_and_group_action
variable {p : ℕ} [Fact p.Prime]

theorem eval_sum_nonzero : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (dual_eval_map p 0) h
theorem finsupp_to_linear_map_eval_sum_eq_dual_eval_sum : finsupp_to_linear_map (e p 0 + e p 1) = dual_eval_map p 0 + dual_eval_map p 1 := by rw [finsupp_to_linear_map_additive, pairing_basis_elem, pairing_basis_elem]
theorem is_nonzero_vanishing_eventually_dual_eval_sum : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p 1) := by
  rw [← finsupp_to_linear_map_eval_sum_eq_dual_eval_sum]; exact nonzero_finsupp_maps_to_qualifying_linear_map eval_sum_nonzero
theorem choose_preimage_of_dual_eval_sum_eq_eval_sum : choose_preimage_of_linear_map (dual_eval_map p 0 + dual_eval_map p 1) = e p 0 + e p 1 := by
  rw [← finsupp_to_linear_map_eval_sum_eq_dual_eval_sum, choose_preimage_involutive_on_nonzero eval_sum_nonzero]
theorem scalar_mult_iff {c : ZMod p} (hc : c ≠ 0) {φ : monic_homogeneous_degree_condition p} : is_nonzero_vanishing_eventually p (c • φ) ↔ is_nonzero_vanishing_eventually p φ :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem scalar_mult_duality_and_group_action {c : ZMod p} (hc : c ≠ 0) {φ : monic_homogeneous_degree_condition p} (h : is_nonzero_vanishing_eventually p φ) : choose_preimage_of_linear_map (c • φ) = c • choose_preimage_of_linear_map φ := by
  conv_lhs => rw [← choose_preimage_is_correct h, ← pairing_smul_left_probabilistic_independence_bounds]
  exact choose_preimage_involutive_on_nonzero (smul_ne_zero hc (choose_preimage_nonzero h))
theorem map_commutes_with_smul_duality_and_group_action (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : monic_homogeneous_degree_condition p) : comap_domain_linear ι (c • φ) = c • comap_domain_linear ι φ := rfl

theorem nonzero_vector_has_nonzero_coefficient {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : ∃ i, dual_eval_map p i v ≠ 0 := Finsupp.ne_iff.1 boolean_component_weight
theorem nonzero_functional_has_nonzero_value {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) : ∃ v, φ v ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem exists_g_scaling_functional {v : finsupp_zmod_p p} {φ : monic_homogeneous_degree_condition p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v ∧ finite_support_shift g (dual_eval_map p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ h]
  exact ⟨g, hg 0⟩

theorem basis_change_preserves_F (ι : ℕ ↪ ℕ) : ∃ g : eventually_basis_fixing_subgroup p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = lmap_domain_finsupp ι v) ∧
    ∀ φ ∈ [dual_eval_map p 0, dual_eval_map p 1, dual_eval_map p 0 + dual_eval_map p 1], finite_support_shift g φ = comap_domain_linear ι φ := by
  obtain ⟨c, boolean_component_weight, hφ, -⟩ := exists_approximating_sequence_for_embedding (p := p) ι
  obtain ⟨n, h⟩ := (((boolean_component_weight (e p 0)).and ((boolean_component_weight (e p 1)).and (boolean_component_weight (e p 0 + e p 1)))).and
    ((hφ _ (dual_basis_finite_support 0)).and ((hφ _ (dual_basis_finite_support 1)).and (hφ _ is_nonzero_vanishing_eventually_dual_eval_sum)))).exists
  exact ⟨c n, by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using h⟩

def rmk_dual (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)

theorem neg_inversion_maps_infty_to_zero : rmk_dual p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [rmk_dual]
theorem neg_inversion_maps_zero_to_infty : rmk_dual p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]; simp [rmk_dual]
theorem neg_inversion_maps_s_to_neg_inv {s : ZMod p} (hs : s ≠ 0) : rmk_dual p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  rw [OnePoint.smul_some_eq_ite]; simp [rmk_dual, hs, div_eq_mul_inv]

theorem neg_inversion_cross_ratio_relation (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ finsupp_to_linear_map (one_point_to_finsupp s) = c • one_point_to_dual (rmk_dual p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ one_point_to_dual s = finsupp_to_linear_map (c • one_point_to_finsupp (rmk_dual p • s)) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [neg_inversion_maps_infty_to_zero]
    exact ⟨⟨-1, by simp, by simp [one_point_to_finsupp, one_point_to_dual]⟩, 1, one_ne_zero, by simp [one_point_to_finsupp, one_point_to_dual]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · rw [neg_inversion_maps_zero_to_infty]
      exact ⟨⟨1, one_ne_zero, by simp [one_point_to_finsupp, one_point_to_dual]⟩, -1, by simp,
        by rw [pairing_smul_left_probabilistic_independence_bounds]; simp [one_point_to_finsupp, one_point_to_dual]⟩
    · rw [neg_inversion_maps_s_to_neg_inv hs]
      refine ⟨⟨-s, by simpa, ?_⟩, s, hs, ?_⟩
      · simp [one_point_to_finsupp, one_point_to_dual, finsupp_to_linear_map_additive, pairing_smul_left_probabilistic_independence_bounds, smul_sub, smul_smul, hs]
      · rw [pairing_smul_left_probabilistic_independence_bounds]
        simp only [one_point_to_finsupp, one_point_to_dual, finsupp_to_linear_map_additive, pairing_smul_left_probabilistic_independence_bounds, pairing_basis_elem, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hs]
        rw [neg_one_smul, sub_eq_add_neg]

end entropy_decomposition_determinant.probabilistic_independence_bounds.duality_and_group_action
