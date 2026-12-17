import Proofs.valuation_truncation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_rank_and_snoc_bounds

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem span_coefficient_membership_and_bound {N : finite_intermediate_fields L t} {ν : ring_hom_data L t → V → ℝ≥0} {r s : ℕ} {e : Fin r → V}
    (ha : admissible_norm ν (.span Ω (Set.range e))) {g : Fin s → Fin r → Ω} (hg : ∀ i j, g i j ∈ N.1)
    (hgν : ∀ b i, ν b (∑ j, g i j • e j) ≤ 1) :
    ∀ x ∈ Submodule.span L (Set.range g), (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1 := by
  have hmem : ∀ x : Fin r → Ω, ∑ j, x j • e j ∈ Submodule.span Ω (Set.range e) := fun x =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨hg i, fun b => hgν b i⟩
  | zero =>
    refine ⟨fun j => N.1.zero_mem, fun b => ?_⟩
    obtain ⟨_, f, -, hon⟩ := ha.1 b
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [hon.witt_map_zero]
    exact zero_le_one
  | add x y _ _ hx hy =>
    refine ⟨fun j => N.1.add_mem (hx.1 j) (hy.1 j), fun b => ?_⟩
    obtain ⟨_, f, hs, hon⟩ := ha.1 b
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact (hon.c_plus_8_le_C (hs ▸ hmem x) (hs ▸ hmem y)).trans (max_le (hx.2 b) (hy.2 b))
  | smul c x _ hx =>
    have halg : algebraMap L Ω c ∈ N.1 := by
      rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω]
      exact N.1.algebraMap_mem _
    refine ⟨fun j => ?_, fun b => ?_⟩
    · rw [Pi.smul_apply, Algebra.smul_def]
      exact N.1.mul_mem halg (hx.1 j)
    · obtain ⟨_, f, hs, hon⟩ := ha.1 b
      have h : ∑ j, (c • x) j • e j = algebraMap L Ω c • ∑ j, x j • e j := by
        simp only [Pi.smul_apply, Algebra.smul_def, mul_smul, Finset.smul_sum]
      rw [h, hon.smul _ (hs ▸ hmem x)]
      by_cases hc : c = 0
      · simp [hc]
      · rw [b.2.1 c hc, one_mul]
        exact hx.2 b

theorem submodule_rank_bound_valuation_rank_and_snoc_bounds (h_valuation_norm_2 : valuation_lattice_structure_implication) (hC : conjecture_bundle_reduced_basis_valuation) (hS : norm_downward_closed) (hB : norm_on_span_of_independent)
    (hb : transcendental_extension_setup L t) (hM : integral_valuation_structure L t) (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → V → ℝ≥0) :
    ∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → number_field_p_adic_transfer N ν e →
      admissible_norm ν (.span Ω (Set.range e)) → (∀ b j, ν b (e j) ≤ 1) →
      ∀ U : Submodule L (Fin r → Ω), FiniteDimensional L U →
        (∀ x ∈ U, (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1) →
        (finrank L U : ℝ) ≤ r + finrank L⟮t⟯ N.1 * volume_of_submodule ν (.span Ω (Set.range e)) := by
  intro r
  induction r with
  | zero =>
    intro e he hr ha h1 U hU hx
    have h_bound_49 : finrank L U = 0 := Module.finrank_zero_of_subsingleton
    have frame_derivative_formula : ∀ b : ring_hom_data L t, atom_2 Ω (ν b) e = 1 := fun b => by simp [atom_2]
    have h_total_degree_le_s : volume_of_submodule ν (Submodule.span Ω (Set.range e)) = 0 := by
      rw [(hB L Ω t hb V V V ν 0 e ha he).2.1]
      have hz : (fun b : ring_hom_data L t => neg_log (atom_2 Ω (ν b) e)) = 0 := funext fun b => by
        rw [frame_derivative_formula b, valuation_one_eq_zero_reduced_basis_valuation]
        rfl
      rw [hz]
      exact hM.integral_axioms_2.zero_2
    rw [h_bound_49, h_total_degree_le_s]
    simp
  | succ n ih =>
    intro e he hr ha h1 U hU hx
    obtain ⟨D, hD0, h_obtain_mid, h_reg_cond⟩ := main_existence_bound_with_valuation_control h_valuation_norm_2 hC hS hB hb hM N ν e he hr ha h1
    obtain ⟨h_hom_bound, -⟩ := hM.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
    have := h_hom_bound
    have := hC.h_finite_dim_7 L N.1 D
    let φ : U →ₗ[L] Ω := (LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) (Fin.last n)).comp
      U.subtype
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    let ι : N.1 →ₗ[L] Ω :=
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange : LinearMap.range φ ≤ (bounded_element_submodule L D).map ι := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨hN, hν⟩ := hx u.1 u.2
      refine ⟨⟨u.1 (Fin.last n), hN _⟩, h_reg_cond _ ⟨fun i => u.1 i.castSucc, fun b => ?_⟩, rfl⟩
      have h := hν b
      rw [Fin.sum_univ_castSucc] at h
      exact h
    have hr1 : finrank L (LinearMap.range φ) ≤ finrank L (bounded_element_submodule L D) :=
      (Submodule.finrank_mono hrange).trans (Submodule.finrank_map_le _ _)
    have hdim : (finrank L (bounded_element_submodule L D) : ℝ) ≤ D.degree_2 + 1 := by exact_mod_cast hC.rank_upper_bound_2 L N.1 D hD0
    let τ : LinearMap.ker φ →ₗ[L] (Fin n → Ω) :=
      (LinearMap.pi fun i : Fin n =>
        LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) i.castSucc).comp
        (U.subtype.comp (LinearMap.ker φ).subtype)
    have hlast : ∀ k : LinearMap.ker φ, k.1.1 (Fin.last n) = 0 := fun k => LinearMap.mem_ker.mp k.2
    have hτ : Function.Injective τ := by
      intro k k' h
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hlast k, hlast k']
      · exact congrFun h i
    have existence_of_differentiable_determinant_function : finrank L (LinearMap.ker φ) = finrank L (LinearMap.range τ) :=
      (LinearMap.finrank_range_of_inj hτ).symm
    have hle : Submodule.span Ω (Set.range fun i : Fin n => e i.castSucc) ≤
        Submodule.span Ω (Set.range e) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
    have ih_result_5 := ih (fun i => e i.castSucc) (he.comp Fin.castSucc (Fin.castSucc_injective n))
      (ultrametric_condition_preserved_under_truncation hr) (hS L Ω t hb V V V ν _ _ ha hle) (fun b j => h1 b _) (LinearMap.range τ)
      inferInstance (by
        rintro _ ⟨k, rfl⟩
        obtain ⟨hN, hν⟩ := hx k.1.1 k.1.2
        refine ⟨fun j => hN _, fun b => ?_⟩
        have h := hν b
        rw [Fin.sum_univ_castSucc, hlast k, zero_smul, add_zero] at h
        exact h)
    rw [← hrk, existence_of_differentiable_determinant_function]
    push_cast
    have h_rprime_le_card : (finrank L (LinearMap.range φ) : ℝ) ≤ finrank L (bounded_element_submodule L D) := by exact_mod_cast hr1
    linarith

end bounded_height_framework.reduced_basis_valuation.valuation_rank_and_snoc_bounds

namespace bounded_height_framework.reduced_basis_valuation

open Module

theorem instance_reduced_basis_valuation_2 : six_hypotheses_imply_conclusion_reduced_basis_valuation := by
  intro h_valuation_norm_2 h_in_z_a hC hS hB _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r s e g he hr ha hg hgi hgν h1
  have h := valuation_rank_and_snoc_bounds.submodule_rank_bound_valuation_rank_and_snoc_bounds h_valuation_norm_2 hC hS hB hb (h_in_z_a L Ω t hb) N ν r e he hr ha h1
    (Submodule.span L (Set.range g)) (FiniteDimensional.span_of_finite L (Set.finite_range g))
    (valuation_rank_and_snoc_bounds.span_coefficient_membership_and_bound ha hg hgν)
  rwa [finrank_span_eq_card hgi, Fintype.card_fin] at h

end bounded_height_framework.reduced_basis_valuation
