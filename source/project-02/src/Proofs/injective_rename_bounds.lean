module
public import Proofs.height_bound_conjecture_4
public import Proofs.algebraic_adjoin_differentials

public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
open MvPolynomial bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.local_approximation

variable {S : System} {lead : S.B → S.σ}

private def lead_variable_polynomial (S : System) (lead : S.B → S.σ) (s : S.σ) : MvPolynomial S.σ ℤ :=
  if lead (S.β (.inl s)) = s then 1 else X s

private theorem rename_nonzero_preservation (hl : S.lead_is_section lead) {H : MvPolynomial (S.independent_pair_structure lead) ℤ}
    (hH : H ≠ 0) : weighted_homogenize S lead (rename Subtype.val H) ≠ 0 := by
  intro h0
  have hy : ∀ s, lead_variable_polynomial S lead (lead (S.β (.inl s))) = 1 := fun s => by
    simp [lead_variable_polynomial, hl s]
  have key := aeval_homogenize_preserved (lead_variable_polynomial S lead) hy (rename Subtype.val H)
  have complex_sign_to_zmod2 : (lead_variable_polynomial S lead ∘ Subtype.val : S.independent_pair_structure lead → _) = X ∘ Subtype.val :=
    funext fun t => by simp [lead_variable_polynomial, t.2]
  rw [h0, map_zero, aeval_rename, complex_sign_to_zmod2] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

private theorem total_degree_bound_under_rename (p : MvPolynomial S.σ ℤ) :
    (weighted_homogenize S lead p).totalDegree ≤ (Fintype.card S.σ + 1) * p.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun α hα => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (α + complement_degree S lead p.totalDegree α) ≤ _
  have hα : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  have hcard : (lead_index_set S).card ≤ Fintype.card S.σ := Finset.card_image_le
  rw [map_add, complement_degree, map_sum]
  simp only [Finsupp.degree_single]
  calc _ ≤ p.totalDegree + ∑ _b ∈ lead_index_set S, p.totalDegree :=
        add_le_add hα (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      nlinarith

private theorem coeff_nat_abs_bound_under_rename (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((weighted_homogenize S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [weighted_homogenize, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

private theorem nat_abs_coeff_sum_invariant_under_injective_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) : ∑ α ∈ (rename f p).support, ((rename f p).coeff α).natAbs =
      ∑ α ∈ p.support, (p.coeff α).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

private theorem lift_growth_bound_algebraic_independence_bounding {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (g + 2) ^ (g + 2) ≤ G' g := by
  have fiber_product_construction : id ≤ G := fun b =>
    (Nat.le_self_pow (by omega) b).trans ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  calc (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le fiber_product_construction 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem implication_chain_step_4_holds : implication_chain_step_4 := by
  intro G G' hG S lead g hl hσ F _ x hx ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩
  have house_pow_le_pow_house := lift_growth_bound_algebraic_independence_bounding hG g
  refine ⟨weighted_homogenize S lead (rename Subtype.val H), rename_nonzero_preservation hl h_alg_indep_apply,
    ⟨⟨_, homogenized_is_weighted_homogeneous hl _⟩, ?_, fun γ => ?_⟩, ?_⟩
  · calc _ ≤ (Fintype.card S.σ + 1) * (rename Subtype.val H).totalDegree :=
          total_degree_bound_under_rename _
      _ ≤ (g + 2) * (g + 2) :=
        Nat.mul_le_mul (by omega) (((totalDegree_rename_le _ _).trans h_second_component_24.1).trans (by omega))
      _ = (g + 2) ^ 2 := (sq _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans house_pow_le_pow_house
  · refine (coeff_nat_abs_bound_under_rename _ γ).trans ?_
    rw [nat_abs_coeff_sum_invariant_under_injective_rename Subtype.val_injective]
    calc _ ≤ 2 ^ g := h_second_component_24.2
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans house_pow_le_pow_house
  · rw [aeval_homogenize_preserved _ (fun s => hx.2 s), aeval_rename]
    exact h_remaining_21

end bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
