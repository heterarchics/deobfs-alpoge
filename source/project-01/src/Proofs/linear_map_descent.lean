import Proofs.antisym_commutator_jacobian
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace height_chain_conjectures.frame_data_structures
open MvPolynomial hiding funext
open IntermediateField Matrix reduction_valuation_roth
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
omit [IsAlgClosed k] [CharZero k] in
theorem exterior_clifford_module_structure.conj {G : ι → MvPolynomial ι k} {g : Matrix ι ι k} (hg : g.det ≠ 0) (h : ∀ y, term_app F (g *ᵥ y) = g *ᵥ term_app G y) (c : ι → k) :
    exterior_clifford_module_structure F (g *ᵥ c) ↔ exterior_clifford_module_structure G c := exists₂_congr fun a b => and_congr_right fun _ => by
  have s : ∀ n, (term_app F)^[n] (g *ᵥ c) = g *ᵥ (term_app G)^[n] c := fun n =>
    ((Function.Semiconj.iterate_right (f := (g *ᵥ ·)) (fun y => (h y).symm) n).eq c).symm
  rw [s, s]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det g).2 hg.isUnit)).eq_iff
theorem homogeneous_injective_system.reduction_map_lift_addMonoidHom (h : homogeneous_injective_system d F) (hc : algebraically_closed_in_subfield k₀) {g : Matrix ι ι k} (hg : g.det ≠ 0) (H : ∀ c, exterior_clifford_module_structure F (g *ᵥ c) → ∀ i, c i ∈ k₀) :
    reducible_to_good_system k₀ d F := by
  obtain ⟨G, g1, g2⟩ : ∃ G : ι → MvPolynomial ι k, (∀ i, (G i).IsHomogeneous d) ∧ ∀ y, term_app G y = g⁻¹ *ᵥ term_app F (g *ᵥ y) := by
    refine ⟨fun i => ∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j),
      fun i => IsHomogeneous.sum _ _ _ fun j _ => ?_, fun y => funext fun i => ?_⟩
    · have := (h.hom j).aeval (fun a => ∑ b, C (g a b) * X b : ι → MvPolynomial ι k) fun a =>
        IsHomogeneous.sum _ _ 1 fun b _ => isHomogeneous_C_mul_X _ _
      rw [one_mul] at this
      exact this.C_mul _
    · have : ∀ j, eval y (bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = eval (g *ᵥ y) (F j) := fun j =>
        (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (fun t => eval t (F j)) (funext fun a => by simp [mulVec, dotProduct]))
      show eval y (∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = ∑ j, g⁻¹ i j * eval (g *ᵥ y) (F j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_C, this]
  have eta2_over_eta3_cubed : ∀ y, term_app F (g *ᵥ y) = g *ᵥ term_app G y := fun y => by rw [g2, mulVec_mulVec, mul_nonsing_inv _ hg.isUnit, one_mulVec]
  have analytic_zeta_polynomial_dependence_result : homogeneous_injective_system d G := ⟨h.two, g1, fun y e => by
    have : term_app F (g *ᵥ y) = 0 := by rw [eta2_over_eta3_cubed, show term_app G y = 0 from funext e, mulVec_zero]
    exact eq_zero_of_mulVec_eq_zero hg (h.factorial_from_nonvanishing _ (congrFun this))⟩
  refine ⟨g, G, hg, analytic_zeta_polynomial_dependence_result, fun i α => hc.mem_2 fun D hD => ?_, eta2_over_eta3_cubed⟩
  have z : card_ge_three_bound D (G i) = 0 := by_contra fun n => by
    obtain ⟨y, a, b, lt, e, z⟩ := finiteness_bound_condition_instance k ι d G analytic_zeta_polynomial_dependence_result _ n
    have p : exterior_clifford_module_structure G (term_app G y) := ⟨a, b, lt, by
      rw [← Function.iterate_succ_apply (term_app G) a, ← Function.iterate_succ_apply (term_app G) b, Function.iterate_succ_apply',
        Function.iterate_succ_apply', e]⟩
    exact z ((coeffwise_derivation_aeval_identity (E := D) (fun _ => rfl) (fun j => hD _ (H y ((exterior_clifford_module_structure.conj hg eta2_over_eta3_cubed y).2 ⟨a, b, lt, e⟩) j)) (G i)).symm.trans
      (hD _ (H (term_app G y) ((exterior_clifford_module_structure.conj hg eta2_over_eta3_cubed _).2 p) i)))
  exact (coeffwise_derivation_coeff D (G i) α).symm.trans (congrArg (fun P : MvPolynomial ι k => P.coeff α) z)
theorem homogeneous_injective_system.desc' (h : homogeneous_injective_system d F) (hc : algebraically_closed_in_subfield k₀)
    (H : ∀ D, CompatibleResidueMapClass k₀ D → ∃ m : Matrix ι ι k, ∀ p, exterior_clifford_module_structure F p → ∀ i, D (p i) = (m *ᵥ p) i) : reducible_to_good_system k₀ d F := by
  have : ∀ s : Finset ι, ∃ g : Matrix ι ι k, g.det ≠ 0 ∧ ∀ j ∈ s, exterior_clifford_module_structure F fun i => g i j := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert j s _ ih =>
      obtain ⟨g, g_at_base, hg⟩ := ih
      have e : ∀ y, eval y (∑ i, C (g.adjugate j i) * X i : MvPolynomial ι k) = (g.updateCol j y).det := fun y => by
        rw [← cramer_apply, cramer_eq_adjugate_mulVec]; simp [mulVec, dotProduct]
      obtain ⟨y, a, b, lt, p, z⟩ := finiteness_bound_condition_instance k ι d F h (∑ i, C (g.adjugate j i) * X i) fun z => g_at_base (by
        rw [← updateCol_eq_self g j, ← e, z, map_zero])
      refine ⟨g.updateCol j y, (e y).symm.trans_ne z, fun l hl => ?_⟩
      by_cases c : l = j
      · simp only [c, updateCol_self]
        exact ⟨a, b, lt, p⟩
      · simpa only [updateCol_ne c] using hg l ((Finset.mem_insert.1 hl).resolve_left c)
  obtain ⟨g, g_at_base, hg⟩ := this Finset.univ
  refine h.reduction_map_lift_addMonoidHom hc g_at_base fun c p i => hc.mem_2 fun D hD => congrFun (eq_zero_of_mulVec_eq_zero g_at_base (v := fun j => D (c j))
    (funext fun l => ?_)) i
  obtain ⟨m, hm⟩ := H D hD
  have := hm _ p l
  rw [mulVec_mulVec] at this
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    show ∀ j, D (g l j) = (m * g) l j from fun j => hm _ (hg j (Finset.mem_univ j)) l, mul_comm (c _)] at this
  exact add_eq_right.1 this

end
end height_chain_conjectures.frame_data_structures
