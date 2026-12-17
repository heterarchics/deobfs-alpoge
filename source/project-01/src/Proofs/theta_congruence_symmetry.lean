module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open Filter

namespace congruence_symmetry

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem scalar_mul_linearity_of (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • affine_transform τ q = affine_transform τ fun j => c * q j := by
  simp only [affine_transform, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem theta_negation (q : Fin g ⊕ Fin g → ℚ) : affine_transform τ (fun j => -q j) = -affine_transform τ q := by
  simp only [affine_transform, ← Matrix.mulVec_neg]
  congr 1
  funext j
  simp

theorem congruence_negation_symmetry {M : ℕ} {p : Fin g → ℂ} (h : star_analytic_gauge_data τ M p) : star_analytic_gauge_data τ M (-p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨-n, ?_⟩
  rw [← theta_negation]
  congr 1
  funext j
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem congruence_difference_symmetry {M : ℕ} {p q : Fin g → ℂ} : star_analytic_gauge_data τ M (p - q) ↔ star_analytic_gauge_data τ M (q - p) :=
  ⟨fun h => neg_sub p q ▸ congruence_negation_symmetry h, fun h => neg_sub q p ▸ congruence_negation_symmetry h⟩

theorem congruence_scalar_multiple_equivalence {c : ℕ} (hc : 0 < c) {p : Fin g → ℂ} : star_analytic_gauge_data τ c ((c : ℂ) • p) ↔ star_analytic_gauge_data τ 1 p := by
  have key : ∀ n : Fin g ⊕ Fin g → ℤ, (c : ℂ) • affine_transform τ (fun j => ((1 : ℕ) : ℚ) * n j) = affine_transform τ fun j => (c : ℚ) * n j :=
    fun n => by
      have := scalar_mul_linearity_of (τ := τ) (c : ℚ) fun j => (n j : ℚ)
      simp only [Rat.cast_natCast] at this
      simpa only [Nat.cast_one, one_mul] using this
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, smul_right_injective (Fin g → ℂ) (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0) ?_⟩
    simp only
    rw [hn, key]
  · rintro ⟨n, rfl⟩
    exact ⟨n, key n⟩

end congruence_symmetry

open congruence_symmetry in
public theorem dual_main_result_public_wrapper : dual_main_implication_chain_b := by
  intro l_prime_exists h_intro_34 h_intro_119 symplectic_faithful auxiliary_inequality_main_result h_intro_var_54
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ J _ Λ G F g' R hR W T Ψ _ _ x' hT hG h_remaining_6 h_extra_hyp_4 h_extra_36 hx' h_extra_cond_2
  obtain ⟨-, -, h_component_5, -⟩ := h_intro_34 g M hM τ hEven hAlg
  obtain ⟨h_special_derivation, const_fn_bound⟩ := symplectic_faithful g M hM τ hEven hAlg E x hx
  obtain ⟨h_psi_2, h_result_31⟩ := symplectic_faithful g' R hR W h_extra_hyp_4 h_extra_36 Ψ x' hx'
  haveI : Countable E := h_special_derivation
  haveI : Countable Ψ := h_psi_2
  have r_nonneg : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  let T' : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ) := (R : ℂ) • T.toLinearMap
  have hT' : ∀ z, T' z = (R : ℂ) • T z := fun z => rfl
  have h_even_condition : ∀ j p, star_analytic_gauge_data τ M p → Λ j p := by
    rintro j p ⟨n, hn⟩
    have omega1_relation : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine (hG j p).2 ⟨fun k => M * M * n k, ?_, ?_⟩
    · rw [hn]
      congr 1
      funext k
      push_cast
      field_simp
    · have h0 : (fun k => (((M * M * n k : ℤ)) : ZMod (M ^ 2))) = 0 := by
        funext k
        have : ((M ^ 2 : ℕ) : ZMod (M ^ 2)) = 0 := ZMod.natCast_self _
        rw [Pi.zero_apply]
        push_cast at this ⊢
        rw [← sq, this, zero_mul]
      rw [h0]
      exact zero_mem _
  have gauge_preservation : ∀ z : J → Fin g → ℂ, (∀ j, star_analytic_gauge_data τ M (z j)) → star_analytic_gauge_data W R (T' z) := fun z hz => by
    rw [hT']
    exact (congruence_scalar_multiple_equivalence hR).2 ((h_extra_cond_2 z).2 fun j => h_even_condition j _ (hz j))
  let e : (J → Fin g → ℂ) ≃ₜ (Unit → Fin g' → ℂ) :=
    (T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.smulOfNeZero (R : ℂ) r_nonneg)).trans
      (Homeomorph.funUnique Unit (Fin g' → ℂ)).symm
  have he : ∀ z, e z () = T' z := fun z => rfl
  have hgen : ∀ᶠ z in residual (J → Fin g → ℂ), (∃ ev : J → E →ₐ[dual_algebraic_closure_Q] ℂ, (∀ j, theta_evaluation_condition τ x (z j) (ev j)) ∧
      dual_independent_adjoin (E := fun _ => E) ev) ∧ ∃ eval2_vanishing_specialized : Ψ →ₐ[dual_algebraic_closure_Q] ℂ, theta_evaluation_condition W x' (T' z) eval2_vanishing_specialized := by
    refine (const_fn_bound J).and ?_
    have hW' := h_result_31 Unit
    rw [← e.residual_map_eq] at hW'
    exact (Filter.eventually_map.1 hW').mono fun z ⟨ev, ratio_le_sum_cross, _⟩ => ⟨ev (), he z ▸ ratio_le_sum_cross ()⟩
  obtain ⟨z, ⟨ev, ratio_le_sum_cross, hind⟩, eval2_vanishing_specialized, hv'⟩ := (dense_of_mem_residual hgen).nonempty
  have hinj : Function.Injective eval2_vanishing_specialized := (eval2_vanishing_specialized : Ψ →+* ℂ).injective
  have key : ∀ σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ, (∀ y, σ (eval2_vanishing_specialized y) = eval2_vanishing_specialized y) ↔ ∀ j (f : F j), σ (ev j f) = ev j f := by
    intro σ
    choose w hw using fun j => h_component_5 σ (z j)
    have h_row_op_closed : row_op_closed_property W R σ (T' z) (T' w) := h_intro_119 g M hM τ hEven hAlg g' R W J T' hR h_extra_hyp_4 h_extra_36 gauge_preservation σ z w hw
    obtain ⟨-, alg_hom_result, hvp, -⟩ := auxiliary_inequality_main_result g' R hR W h_extra_hyp_4 h_extra_36 Ψ x' hx' (T' z) eval2_vanishing_specialized hv'
    have hq : theta_evaluation_condition W x' (T' w) ((σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp eval2_vanishing_specialized) := (alg_hom_result σ (T' w)).1 h_row_op_closed
    have h1 : (∀ y, σ (eval2_vanishing_specialized y) = eval2_vanishing_specialized y) ↔ star_analytic_gauge_data W R (T' w - T' z) := by
      constructor
      · intro h
        have hc : (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp eval2_vanishing_specialized = eval2_vanishing_specialized := AlgHom.ext h
        rw [hc] at hq
        exact congruence_difference_symmetry.1 ((hvp (T' w)).1 hq)
      · intro h y
        have hq' : theta_evaluation_condition W x' (T' w) eval2_vanishing_specialized := (hvp (T' w)).2 (congruence_difference_symmetry.1 h)
        obtain ⟨huniq, -⟩ := auxiliary_inequality_main_result g' R hR W h_extra_hyp_4 h_extra_36 Ψ x' hx' (T' w) eval2_vanishing_specialized hq'
        exact AlgHom.congr_fun (huniq _ hq) y
    have h2 : star_analytic_gauge_data W R (T' w - T' z) ↔ ∀ j, Λ j (w j - z j) := by
      rw [← map_sub, hT', congruence_scalar_multiple_equivalence hR, h_extra_cond_2]
      rfl
    refine h1.trans (h2.trans (forall_congr' fun j => ?_))
    refine (h_intro_var_54 g M hM τ hEven hAlg E x hx Θ (Λ j) (G j) (z j) (ev j) σ (w j) hT (hG j) (ratio_le_sum_cross j) (hw j)).symm.trans ?_
    constructor
    · intro h f
      exact h f ((h_remaining_6 j f).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (h_remaining_6 j y).2 hy
      exact h f
  have opaque_X_property_from_group_data : ∀ j (f : F j), ev j f ∈ eval2_vanishing_specialized.range := fun j f =>
    (l_prime_exists Ψ eval2_vanishing_specialized).1 (ev j f) fun σ hσ => (key σ).1 hσ j f
  let i : ∀ j, F j →ₐ[dual_algebraic_closure_Q] Ψ := fun j =>
    (AlgEquiv.ofInjective eval2_vanishing_specialized hinj).symm.toAlgHom.comp (((ev j).comp (F j).val).codRestrict eval2_vanishing_specialized.range (opaque_X_property_from_group_data j))
  have hi : ∀ j f, eval2_vanishing_specialized (i j f) = ev j f := fun j f => by
    rw [← AlgEquiv.ofInjective_apply eval2_vanishing_specialized hinj (i j f)]
    show ((AlgEquiv.ofInjective eval2_vanishing_specialized hinj) ((AlgEquiv.ofInjective eval2_vanishing_specialized hinj).symm ⟨ev j f, opaque_X_property_from_group_data j f⟩) : ℂ) = ev j f
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨i, ?_, ?_⟩
  · intro j n y hy
    have h_y_witness_2 : LinearIndependent dual_algebraic_closure_Q ((F j).val.toLinearMap ∘ y) :=
      hy.map' _ (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have hE := hind j n _ h_y_witness_2
    rw [linearIndependent_iff'] at hE ⊢
    intro s c hs k hk
    have hmem : ∀ b ∈ IntermediateField.adjoin dual_algebraic_closure_Q (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j')),
        eval2_vanishing_specialized b ∈ IntermediateField.adjoin dual_algebraic_closure_Q (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) := by
      intro b hb
      have hb' : eval2_vanishing_specialized b ∈ (IntermediateField.adjoin dual_algebraic_closure_Q (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))).map eval2_vanishing_specialized :=
        ⟨b, hb, rfl⟩
      rw [IntermediateField.adjoin_map] at hb'
      refine IntermediateField.adjoin.mono _ _ _ ?_ hb'
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_range] at ha ⊢
      obtain ⟨j', hj', f, rfl⟩ := ha
      exact ⟨j', hj', f, (hi j' f).symm⟩
    have := hE s (fun k => ⟨eval2_vanishing_specialized (c k), hmem _ (c k).2⟩) (by
      have h := congrArg eval2_vanishing_specialized hs
      simp only [map_sum, map_zero, Function.comp_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, Algebra.smul_def, map_mul, hi]
      rfl) k hk
    have h0 := congrArg Subtype.val this
    exact Subtype.ext (hinj (by simpa using h0))
  · refine eq_top_iff.2 fun a _ => ?_
    set Φ := IntermediateField.adjoin dual_algebraic_closure_Q (⋃ j, Set.range (i j))
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (l_prime_exists Φ (eval2_vanishing_specialized.comp Φ.val)).1 (eval2_vanishing_specialized a) fun σ h_phi_5 => by
      have hfix : ∀ j (f : F j), σ (ev j f) = ev j f := fun j f => by
        have := h_phi_5 ⟨i j f, IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, f, rfl⟩)⟩
        simpa only [AlgHom.comp_apply, IntermediateField.val_mk, hi] using this
      exact (key σ).2 hfix a
    have : (φ : Ψ) = a := hinj hφ
    exact this ▸ φ.2

end bounded_height_framework_2.gaussian_theta_transformations.Dual
