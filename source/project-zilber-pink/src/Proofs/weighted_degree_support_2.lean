import Proofs.graded_support_derivations

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private def nonzero_index_complement_equiv_fin_prod (r m : ℕ) :
    ({v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0}ᶜ : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [const_fin_fun] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [const_fin_fun]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, boolean_component_weight⟩ := v
    have h₂ : j ≠ 0 := boolean_component_weight
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem nonzero_index_ncard_eq_rm (r m : ℕ) :
    ({v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0}ᶜ : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (nonzero_index_complement_equiv_fin_prod r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem zero_index_set_finiteness (r m : ℕ) : hasse_deriv_lift_condition {v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0} := by
  intro v boolean_component_weight u _ hu
  simp only [Set.mem_ofPred_eq] at boolean_component_weight ⊢
  omega

private theorem remove_max_element_preserves_finiteness {r m : ℕ} {S : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))} (hS : hasse_deriv_lift_condition S) {y : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : hasse_deriv_lift_condition (S \ {y}) := by
  intro v boolean_component_weight u hu₁ hu₂
  refine ⟨hS v boolean_component_weight.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨boolean_component_weight.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact boolean_component_weight.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem main_inequality_transfer (h_annulus_bound : ideal_supported_on_complement_minus_point) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) (hδ : 0 < δ)
    (h_delta_le_gamma : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))) (c : ℝ), hasse_deriv_lift_condition S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → ideal_supported_on_set (ideal_from_bounded_degree_elements p c Q) S →
      ideal_supported_on_set (ideal_from_bounded_degree_elements p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ h_sub_4
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using h_sub_4
  | succ n ih =>
    intro S c hS hsub hn hc h_sub_4
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have kernel_nonzero : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr kernel_nonzero)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have h_log_product_bound : ∀ v ∈ S \ {v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v boolean_component_weight =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr boolean_component_weight)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have reduce_polynomial_identity_to_S := h_annulus_bound p K r m S y Q c γ δ e hS hy0 hγ hδ h_delta_le_gamma he hpk h_sub_4
    have h_card_sum_3 := Set.ncard_add_ncard_compl S
    have h_card_eq_2 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have h_u_pos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (remove_max_element_preserves_finiteness hS hy0 h_log_product_bound)
      (fun v boolean_component_weight => ⟨hsub boolean_component_weight, by rintro rfl; exact hy0 boolean_component_weight⟩) hn' (by omega) reduce_polynomial_identity_to_S
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem main_to_final_step_weighted_degree_support_3 : main_to_final_step_weighted_degree_support_2 := by
  intro house_pow_le_pow_house h_annulus_bound p _ K _ _ _ r m Q γ δ e hQ hγ hδ h_delta_le_gamma he hp
  have hstart : ideal_supported_on_set (ideal_from_bounded_degree_elements p 0 Q) (Set.univ : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [degree_2], by rw [D_zero]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have h_sub_4 := main_inequality_transfer h_annulus_bound p K r m Q γ δ e hγ hδ h_delta_le_gamma he hp (r * m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, nonzero_index_ncard_eq_rm]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, total_coeff_degree⟩ :=
    house_pow_le_pow_house p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (zero_index_set_finiteness r m) hγ hδ h_delta_le_gamma he h_sub_4
  rw [nonzero_index_ncard_eq_rm] at total_coeff_degree
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, total_coeff_degree⟩

end bounded_height_framework.weighted_degree_support
