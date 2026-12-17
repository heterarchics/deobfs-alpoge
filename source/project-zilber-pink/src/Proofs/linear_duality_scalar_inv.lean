module

public import Proofs.eventually_fixed_dual_module

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.duality_and_group_action
variable {p : ℕ} [Fact p.Prime]

theorem eval_sum_nonzero : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (dual_eval_map p 0) h
theorem linear_map_sum_decomposition : finsupp_to_character (e p 0 + e p 1) = dual_eval_map p 0 + dual_eval_map p 1 := by
  rw [finsupp_to_character_preserves_addition, finsupp_to_character_of_basis, finsupp_to_character_of_basis]
theorem sum_of_two_basis_elements_satisfies_property : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p 1) :=
  linear_map_sum_decomposition (p := p) ▸ nonzero_finsupp_gives_nontrivial_character eval_sum_nonzero
theorem inverse_map_sum_identity : choose_preimage_of_linear_map (dual_eval_map p 0 + dual_eval_map p 1) = e p 0 + e p 1 :=
  linear_map_sum_decomposition (p := p) ▸ choose_preimage_involutive_on_nonzero eval_sum_nonzero
theorem scalar_mult_invariance {c : ZMod p} (hc : c ≠ 0) {φ : complex_structure_matrix p} : is_nonzero_vanishing_eventually p (c • φ) ↔ is_nonzero_vanishing_eventually p φ :=
  ⟨fun h => inv_smul_smul₀ hc φ ▸ h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem scalar_mult_commutes_with_map {c : ZMod p} (hc : c ≠ 0) {φ : complex_structure_matrix p} (h : is_nonzero_vanishing_eventually p φ) :
    choose_preimage_of_linear_map (c • φ) = c • choose_preimage_of_linear_map φ := by
  rw [← choose_preimage_involutive_on_nonzero (smul_ne_zero hc (nontrivial_character_preimage_nonzero h)), finsupp_to_character_smul, inverse_of_finsupp_to_character h]
theorem map_commutes_with_smul_duality_and_group_action (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : complex_structure_matrix p) : comap_domain_linear ι (c • φ) = c • comap_domain_linear ι φ := rfl

theorem nonzero_vector_has_nonzero_component {v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) : ∃ i, dual_eval_map p i v ≠ 0 :=
  not_forall.1 fun h => boolean_component_weight (Finsupp.ext h)

theorem nonvanishing_functional_exists_nonzero {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) : ∃ v, φ v ≠ 0 :=
  not_forall.1 fun h => hφ.1 (LinearMap.ext h)

theorem complement_pair_existence {v : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) :
    ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = v ∧ twist_by_subgroup_element g (dual_eval_map p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) (fun i j => by simp [Subsingleton.elim i j, h])
  exact ⟨g, hg 0⟩

theorem exists_valid_set_orthogonality (ι : ℕ ↪ ℕ) : ∃ g : eventually_basis_fixing_subgroup p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = lmap_domain_finsupp ι v) ∧
    ∀ φ ∈ [dual_eval_map p 0, dual_eval_map p 1, dual_eval_map p 0 + dual_eval_map p 1], twist_by_subgroup_element g φ = comap_domain_linear ι φ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow (n := 2) (fun i => e p (ι i)) (fun i => dual_eval_map p (ι i))
    (fun _ => basis_vector_is_finite_support _) (fun i j => by simp [Fin.val_inj])
  have h0 := hg 0
  have h1 := hg 1
  simp at h0 h1
  have a := h0.2.trans (shift_embedding_commute ι 0).symm
  have b := h1.2.trans (shift_embedding_commute ι 1).symm
  refine ⟨g, by simp [h0, h1], by simp [a, b]; exact congrArg₂ (· + ·) a b⟩

def swap_parity_below_bound (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)
theorem matrix_sends_infinity_to_zero : swap_parity_below_bound p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  simp [OnePoint.smul_infty_eq_ite, swap_parity_below_bound]
theorem matrix_sends_zero_to_infinity : swap_parity_below_bound p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [OnePoint.smul_some_eq_ite, swap_parity_below_bound]
theorem one_point_smul_eq_neg_inv {s : ZMod p} (hs : s ≠ 0) :
    swap_parity_below_bound p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  simp [OnePoint.smul_some_eq_ite, swap_parity_below_bound, hs, neg_div]

theorem cross_action_proportionality (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ finsupp_to_character (one_point_to_finsupp s) = c • one_point_embedding (swap_parity_below_bound p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ one_point_embedding s = finsupp_to_character (c • one_point_to_finsupp (swap_parity_below_bound p • s)) := by
  induction s using OnePoint.rec with
  | infty => exact ⟨⟨-1, by simp, by simp [matrix_sends_infinity_to_zero, one_point_to_finsupp, one_point_embedding]⟩, 1, one_ne_zero, by
      simp [matrix_sends_infinity_to_zero, one_point_to_finsupp, one_point_embedding]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨⟨1, one_ne_zero, by simp [matrix_sends_zero_to_infinity, one_point_to_finsupp, one_point_embedding]⟩, -1, by simp,
        by simpa [matrix_sends_zero_to_infinity, one_point_to_finsupp, one_point_embedding] using (finsupp_to_character_smul (-1) (e p 1)).symm⟩
    · refine ⟨⟨-s, neg_ne_zero.2 hs, ?_⟩, s, hs, ?_⟩ <;>
        simp only [one_point_smul_eq_neg_inv hs, one_point_to_finsupp, one_point_embedding, finsupp_to_character_preserves_addition, finsupp_to_character_smul, finsupp_to_character_of_basis, smul_add,
          smul_sub, smul_smul] <;> field_simp <;> module

end entropy_decomposition_determinant.probabilistic_independence_bounds.duality_and_group_action
