import Proofs.schneider_transcendence_height
import Proofs.shift_valuation_hensel_lifting
import Proofs.laurent_series_valuation_2

noncomputable section

open Polynomial bounded_height_framework.V

namespace bounded_height_framework.schneider_transcendence_height.valuation_restriction_and_hensel_lifting

theorem hensels_lemma_power_series {K : Type} [Field K] (f : (PowerSeries K)[X]) (hf : f.Monic) (a₀ : K)
    (h₀ : (f.map PowerSeries.constantCoeff).eval a₀ = 0)
    (h₁ : (f.map PowerSeries.constantCoeff).derivative.eval a₀ ≠ 0) :
    ∃ a : PowerSeries K, f.IsRoot a ∧ PowerSeries.constantCoeff a = a₀ := by
  have key : ∀ g : (PowerSeries K)[X],
      PowerSeries.constantCoeff (g.eval (PowerSeries.C a₀)) = (g.map PowerSeries.constantCoeff).eval a₀ := by
    intro g
    rw [eval_map, ← PowerSeries.constantCoeff_C a₀, eval₂_hom, PowerSeries.constantCoeff_C]
  obtain ⟨a, ha, hmem⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) f hf
    (PowerSeries.C a₀) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, key, h₀]) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff, key, ← derivative_map]
      exact h₁.isUnit)
  refine ⟨a, ha, ?_⟩
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hmem
  exact hmem

theorem val_agrees_with_phi_height_bound_roth_theorem_2 {K E : Type} [Field K] [Field E] (z : pointed_stalk_hom K E) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [pointed_stalk_hom.val, h]

theorem valuation_polynomial_eval_lift {K E : Type} [Field K] [Field E] [CharZero E] {k : ℕ} (z : pointed_stalk_hom K E)
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (t₀ : Fin k → ℚ)
    (hψ : ∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E))
    (Q : (MvPolynomial (Fin k) ℚ)[X]) {ρ : K} (hρ : ρ ∈ z.A) :
    (Q.map ψ).eval ρ ∈ z.A ∧ z.val ((Q.map ψ).eval ρ) = aeval (z.val ρ) (Q.map (MvPolynomial.eval t₀)) := by
  let h_ball_approximation : MvPolynomial (Fin k) ℚ →+* z.A := ψ.codRestrict z.A fun p => (hψ p).1
  have hφ : z.φ.comp h_ball_approximation = (algebraMap ℚ E).comp (MvPolynomial.eval t₀) := by
    refine RingHom.ext fun p => ?_
    have := (hψ p).2
    rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (hψ _).1] at this
    rw [RingHom.comp_apply, RingHom.comp_apply, eq_ratCast (algebraMap ℚ E)]
    exact this
  have e1 : (Q.map ψ).eval ρ = ((Q.map h_ball_approximation).eval ⟨ρ, hρ⟩ : z.A) := by
    rw [eval_map, eval_map, ← Subring.coe_subtype, hom_eval₂]
    rfl
  refine ⟨e1 ▸ SetLike.coe_mem _, ?_⟩
  rw [e1, val_agrees_with_phi_height_bound_roth_theorem_2 z (SetLike.coe_mem _), val_agrees_with_phi_height_bound_roth_theorem_2 z hρ, aeval_def, eval₂_map, eval_map, Subtype.coe_eta,
    hom_eval₂, hφ]

def total_count {k : ℕ} (a : ℚ) : MvPolynomial (Fin (k + 1)) ℚ →+* MvPolynomial (Fin k) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cons (MvPolynomial.C a) MvPolynomial.X)

private theorem constant_coeff_comp_shift_eq_comp_eval {K : Type} [Field K] [CharZero K] {k : ℕ}
    (ψ : MvPolynomial (Fin k) ℚ →+* K) (a : ℚ) :
    PowerSeries.constantCoeff.comp (shift ψ a) = ψ.comp (total_count a) := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, shift_C, PowerSeries.constantCoeff_C, total_count, MvPolynomial.eval₂Hom_C]
    exact eq_ratCast (algebraMap ℚ K) q ▸ (eq_ratCast (ψ.comp MvPolynomial.C) q).symm
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [RingHom.comp_apply, shift_X_zero, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
        add_zero, total_count, MvPolynomial.eval₂Hom_X', Fin.cons_zero]
      exact eq_ratCast (algebraMap ℚ K) _ ▸ (eq_ratCast (ψ.comp MvPolynomial.C) _).symm
    · simp [total_count]

private theorem eval_succ_comp_shift_eq_eval {k : ℕ} (t₀ : Fin (k + 1) → ℚ) :
    (MvPolynomial.eval (t₀ ∘ Fin.succ)).comp (total_count (t₀ 0)) = MvPolynomial.eval t₀ := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
  · simp [total_count]
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [total_count]
    · simp [total_count]

theorem sub_fin_succ (E : Type) [Field E] [CharZero E] : ∀ (k : ℕ) (t₀ : Fin k → ℚ),
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (z : pointed_stalk_hom K E) (ψ : MvPolynomial (Fin k) ℚ →+* K),
      dominates_or_invertible z ∧ Function.Injective ψ ∧ (∀ p, ψ p ∈ z.A ∧ z.val (ψ p) = ((MvPolynomial.eval t₀ p : ℚ) : E)) ∧
      ∀ (Q : (MvPolynomial (Fin k) ℚ)[X]) (lattice_height_bound_2 : E), Q.Monic → aeval lattice_height_bound_2 (Q.map (MvPolynomial.eval t₀)) = 0 →
        aeval lattice_height_bound_2 (Q.map (MvPolynomial.eval t₀)).derivative ≠ 0 →
          ∃ ρ ∈ z.A, (Q.map ψ).IsRoot ρ ∧ z.val ρ = lattice_height_bound_2
  | 0, t₀ => by
    let z : pointed_stalk_hom E E := ⟨⊤, (⊤ : Subring E).subtype⟩
    have frame_derivative_formula : ∀ y, z.val y = y := fun y => by simp [pointed_stalk_hom.val, z]
    refine ⟨E, inferInstance, inferInstance, z, (algebraMap ℚ E).comp (MvPolynomial.eval t₀),
      fun a => Or.inl (Subring.mem_top a), ?_, fun p => ⟨Subring.mem_top _, by simp [frame_derivative_formula, eq_ratCast]⟩, ?_⟩
    · intro p q h
      have h' : MvPolynomial.eval t₀ p = MvPolynomial.eval t₀ q := (algebraMap ℚ E).injective h
      rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eq_C_of_isEmpty q] at h' ⊢
      simp only [MvPolynomial.eval_C] at h'
      rw [h']
    · intro Q lattice_height_bound_2 _ h₀ _
      refine ⟨lattice_height_bound_2, Subring.mem_top _, ?_, frame_derivative_formula lattice_height_bound_2⟩
      rw [IsRoot, ← map_map, eval_map, ← aeval_def, h₀]
  | k + 1, t₀ => by
    obtain ⟨K, _, _, z, ψ, hz, h_psi_injective_2, hψ, complete_subfield_norm_equality⟩ := sub_fin_succ E k (t₀ ∘ Fin.succ)
    obtain ⟨z', hz', hlift⟩ := exists_lifting_valuation_to_laurent z hz
    have hcs := constant_coeff_comp_shift_eq_comp_eval ψ (t₀ 0)
    have homogeneous_form_eval_diophantine_approximation_main_2 := eval_succ_comp_shift_eq_eval t₀
    have hcc : ∀ p, PowerSeries.constantCoeff (shift ψ (t₀ 0) p) = ψ (total_count (t₀ 0) p) :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* K => f p) hcs
    have eval_diophantine_fn : ∀ p, MvPolynomial.eval (t₀ ∘ Fin.succ) (total_count (t₀ 0) p) = MvPolynomial.eval t₀ p :=
      fun p => congrArg (fun f : MvPolynomial (Fin (k + 1)) ℚ →+* ℚ => f p) homogeneous_form_eval_diophantine_approximation_main_2
    have : CharZero (LaurentSeries K) :=
      charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
    refine ⟨LaurentSeries K, inferInstance, this, z', (HahnSeries.ofPowerSeries ℤ K).comp (shift ψ (t₀ 0)), hz',
      (HahnSeries.ofPowerSeries_injective).comp (coset_translation_injective ψ h_psi_injective_2 _), fun p => ?_, ?_⟩
    · have hm : PowerSeries.constantCoeff (shift ψ (t₀ 0) p) ∈ z.A := (hcc p).symm ▸ (hψ _).1
      refine ⟨(hlift _ hm).1, ?_⟩
      rw [RingHom.comp_apply, (hlift _ hm).2, hcc, (hψ _).2, eval_diophantine_fn]
    · intro Q lattice_height_bound_2 hQ h₀ h₁
      have is_unit_preserved_under_ring_map : (Q.map (total_count (t₀ 0))).map (MvPolynomial.eval (t₀ ∘ Fin.succ)) = Q.map (MvPolynomial.eval t₀) := by
        rw [map_map, homogeneous_form_eval_diophantine_approximation_main_2]
      obtain ⟨ρ', h_norm_eq, h_one_le_rho, h_norm_equality⟩ := complete_subfield_norm_equality (Q.map (total_count (t₀ 0))) lattice_height_bound_2 (hQ.map _) (by rwa [is_unit_preserved_under_ring_map]) (by rwa [is_unit_preserved_under_ring_map])
      have hf : (Q.map (shift ψ (t₀ 0))).map PowerSeries.constantCoeff = (Q.map (total_count (t₀ 0))).map ψ := by
        rw [map_map, map_map, hcs]
      have hd := valuation_polynomial_eval_lift z ψ (t₀ ∘ Fin.succ) hψ (Q.map (total_count (t₀ 0))).derivative h_norm_eq
      simp only [← derivative_map] at hd
      rw [h_norm_equality, is_unit_preserved_under_ring_map] at hd
      obtain ⟨a, ha, ha0⟩ := hensels_lemma_power_series (Q.map (shift ψ (t₀ 0))) (hQ.map _) ρ'
        (by rw [hf]; exact h_one_le_rho) (by
          rw [hf]
          intro h0
          rw [h0] at hd
          exact h₁ (hd.2.symm.trans (by rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (Subring.zero_mem _)]; exact map_zero z.φ)))
      have hm : PowerSeries.constantCoeff a ∈ z.A := ha0 ▸ h_norm_eq
      refine ⟨(a : LaurentSeries K), (hlift a hm).1, ?_, by rw [(hlift a hm).2, ha0, h_norm_equality]⟩
      rw [IsRoot, ← map_map, eval_map, eval₂_hom]
      rw [IsRoot] at ha
      rw [ha, map_zero]

end bounded_height_framework.schneider_transcendence_height.valuation_restriction_and_hensel_lifting
