module
public import Proofs.derivation_jacobian_3

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

private def mk_power_series_element {ι T F : Type} [Field F] (x : ι → F) (w : ι → MvPowerSeries T F) (i : ι) :
    convergent_power_series_subalgebra x w :=
  ⟨w i, valuation_on_variables i⟩

private theorem aeval_power_series_coeq {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (P : MvPolynomial ι F) :
    ((aeval (mk_power_series_element x w) P : convergent_power_series_subalgebra x w) : MvPowerSeries T F) = aeval w P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => simp [h, mk_power_series_element]

private theorem derivation_commutes_with_alg_hom {σ R B : Type} [Fintype σ] [CommRing R] [CommRing B]
    [Algebra R B] (φ : MvPolynomial σ R →ₐ[R] B) (d : Derivation R B B) (P : MvPolynomial σ R) :
    d (φ P) = ∑ l, φ (MvPolynomial.pderiv l P) * d (φ (X l)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n h =>
    have hX : ∑ l, φ p * φ (MvPolynomial.pderiv l (X n)) * d (φ (X l)) = φ p * d (φ (X n)) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro l _ hl
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hl)]
      · simp
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib,
      hX]
    rw [h, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem derivation_power_series_formula {ι F L : Type} [Fintype ι] [Field F] [Field L]
    [Algebra F L] {T : Finset ι} {poly_ring : ι → MvPolynomial ι ℤ} {x : ι → F}
    (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) {w : ι → MvPowerSeries T F}
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0)
    (ψ : convergent_power_series_subalgebra x w →ₐ[F] L) (D : Derivation F L L) (f : convergent_power_series_subalgebra x w) :
    D (ψ f) = ∑ t : T, D (ψ ⟨w t, valuation_on_variables (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        (mem_convergent_power_series_subalgebra.mp f.2).bounded_pderiv hx hw0 h_w_mem_t hw t⟩ := by
  classical
  let b : ι → convergent_power_series_subalgebra x w := mk_power_series_element x w
  have hb : ∀ P : MvPolynomial ι F,
      ((aeval b P : convergent_power_series_subalgebra x w) : MvPowerSeries T F) = aeval w P :=
    aeval_power_series_coeq
  let pd : T → convergent_power_series_subalgebra x w → convergent_power_series_subalgebra x w := fun t g =>
    ⟨MvPowerSeries.pderiv t (g : MvPowerSeries T F),
      (mem_convergent_power_series_subalgebra.mp g.2).bounded_pderiv hx hw0 h_w_mem_t hw t⟩
  have hpd : ∀ t g, ((pd t g : convergent_power_series_subalgebra x w) : MvPowerSeries T F) =
      MvPowerSeries.pderiv t (g : MvPowerSeries T F) := fun _ _ => rfl
  let δ : convergent_power_series_subalgebra x w → L := fun g => ∑ t : T, D (ψ (b t)) * ψ (pd t g)
  change D (ψ f) = δ f
  have h_poly_property_2 : ∀ P : MvPolynomial ι F,
      D (ψ (aeval b P)) = ∑ l, ψ (aeval b (MvPolynomial.pderiv l P)) * D (ψ (b l)) := by
    intro P
    simpa using derivation_commutes_with_alg_hom (ψ.comp (aeval b)) D P
  have mv_poly_prop_2 : ∀ t (P : MvPolynomial ι F),
      pd t (aeval b P) = ∑ l, aeval b (MvPolynomial.pderiv l P) * pd t (b l) := by
    intro t P
    apply Subtype.ext
    rw [hpd, hb, derivation_commutes_with_alg_hom (aeval w) (MvPowerSeries.pderiv t) P]
    push_cast [hb, hpd]
    simp [b, mk_power_series_element]
  let mapped_polys : ι → MvPolynomial ι F := fun i => MvPolynomial.map (algebraMap ℤ F) (poly_ring i)
  have hρ : ∀ i ∉ T, aeval b (mapped_polys i) = 0 := by
    intro i hi
    apply Subtype.ext
    rw [hb, ZeroMemClass.coe_zero]
    exact (MvPolynomial.aeval_map_algebraMap F w (poly_ring i)).trans (hw i hi)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ q : MvPolynomial ι ℤ,
      eval x (MvPolynomial.map (algebraMap ℤ F) q) = aeval x q := by
    intro q
    rw [eval_map, aeval_def]
  have hc : ∀ P : MvPolynomial ι F, MvPowerSeries.constantCoeff (aeval w P) = eval x P := by
    intro P
    simpa using
      constant_coeff_mul_aeval (x := x) hw0 (f := aeval w P) (G := P) (H := 1)
        (by simp)
  have kernel_nonzero : ∀ g : convergent_power_series_subalgebra x w,
      MvPowerSeries.constantCoeff (g : MvPowerSeries T F) ≠ 0 → ψ g ≠ 0 := by
    intro g hg h0
    have hi : formally_rational_at_point x w (g : MvPowerSeries T F)⁻¹ := formally_rational_at_point.one_inv_x hw0 g.2 hg
    have h1 : g * ⟨_, hi⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hg)
    have h2 := congrArg ψ h1
    rw [map_mul, h0, zero_mul, map_one] at h2
    exact zero_ne_one h2
  have h_pd_zero : ∀ t, pd t 0 = 0 := fun t => Subtype.ext (by simp [hpd])
  have h_pd_ortho : ∀ t s : T, pd t (b s) = if s = t then 1 else 0 := by
    intro t s
    apply Subtype.ext
    rw [hpd]
    simp only [b, mk_power_series_element]
    rw [h_w_mem_t s, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      simp [MvPowerSeries.pderiv_X_self]
    · simp [MvPowerSeries.pderiv_X_of_ne h]
  have matrix_def : (Matrix.of fun i l : ι => if i ∈ T then (if i = l then (1 : F) else 0) else
      eval x (MvPolynomial.pderiv l (mapped_polys i))).det ≠ 0 := by
    intro h
    obtain ⟨v, frame_derivative_formula, h_eval_property⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply frame_derivative_formula
    refine hx.2 v (fun l hl => ?_) (fun i hi => ?_)
    · simpa [Matrix.mulVec, dotProduct, hl] using congrFun h_eval_property l
    · have := congrFun h_eval_property i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply, mapped_polys,
        MvPolynomial.pderiv_map, homogeneous_form_eval_diophantine_approximation_main_2] at this
      rw [← this]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h_deriv_eq_delta : ∀ l, D (ψ (b l)) = δ (b l) := by
    let v : ι → L := fun l => D (ψ (b l)) - δ (b l)
    suffices frame_derivative_formula : v = 0 from fun l => sub_eq_zero.mp (congrFun frame_derivative_formula l)
    let M : Matrix ι ι (convergent_power_series_subalgebra x w) := Matrix.of fun i l =>
      if i ∈ T then (if i = l then 1 else 0) else aeval b (MvPolynomial.pderiv l (mapped_polys i))
    have hM : MvPowerSeries.constantCoeff ((M.det : convergent_power_series_subalgebra x w) : MvPowerSeries T F)
        ≠ 0 := by
      have e := RingHom.map_det
        (MvPowerSeries.constantCoeff.comp (convergent_power_series_subalgebra x w).val.toRingHom) M
      rw [RingHom.comp_apply] at e
      convert matrix_def using 2
      rw [show ((M.det : convergent_power_series_subalgebra x w) : MvPowerSeries T F) =
        (convergent_power_series_subalgebra x w).val.toRingHom M.det from rfl, e]
      congr 1
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, RingHom.comp_apply]
      split_ifs
      · simp
      · simp
      · exact (congrArg MvPowerSeries.constantCoeff (hb _)).trans (hc _)
    have det_bound_divisibility : (M.map ψ).det ≠ 0 := by
      rw [show M.map ψ = (ψ : convergent_power_series_subalgebra x w →+* L).mapMatrix M from rfl,
        ← RingHom.map_det]
      exact kernel_nonzero _ hM
    by_contra frame_derivative_formula
    apply det_bound_divisibility
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, frame_derivative_formula, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, M, Pi.zero_apply]
    by_cases hi : i ∈ T
    · simp only [hi, ite_true, apply_ite ψ, map_one, map_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ]
      simp only [v, δ, sub_eq_zero]
      obtain ⟨s, rfl⟩ : ∃ s : T, (s : ι) = i := ⟨⟨i, hi⟩, rfl⟩
      rw [Finset.sum_eq_single s]
      · simp [h_pd_ortho]
      · intro t _ ht
        simp [h_pd_ortho, Ne.symm ht]
      · simp
    · simp only [hi, ite_false]
      have e1 : ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mapped_polys i))) * D (ψ (b l)) = 0 := by
        rw [← h_poly_property_2, hρ i hi, map_zero, map_zero]
      have e2 : ∀ t, ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mapped_polys i))) * ψ (pd t (b l)) = 0 := by
        intro t
        have := congrArg ψ (mv_poly_prop_2 t (mapped_polys i))
        rw [hρ i hi, h_pd_zero, map_zero, map_sum] at this
        simpa [map_mul] using this.symm
      calc ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mapped_polys i))) * v l
          = ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mapped_polys i))) * D (ψ (b l)) -
              ∑ t : T, D (ψ (b t)) *
                ∑ l, ψ (aeval b (MvPolynomial.pderiv l (mapped_polys i))) * ψ (pd t (b l)) := by
            simp only [v, δ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by simp [e1, e2]
  have h_deriv_eq_3 : ∀ P : MvPolynomial ι F, D (ψ (aeval b P)) = δ (aeval b P) := by
    intro P
    rw [h_poly_property_2]
    change _ = ∑ t : T, D (ψ (b t)) * ψ (pd t (aeval b P))
    simp only [mv_poly_prop_2, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h_deriv_eq_delta l]
    simp only [δ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h_delta_leibniz : ∀ g h : convergent_power_series_subalgebra x w, δ (g * h) = ψ g * δ h + ψ h * δ g := by
    intro g h
    have h_pd_product_rule : ∀ t, pd t (g * h) = g * pd t h + h * pd t g := fun t => Subtype.ext (by
      simp only [hpd, Subalgebra.coe_add, Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul])
    simp only [δ, h_pd_product_rule, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨G, H, hH, h_mem_subalg⟩ := mem_convergent_power_series_subalgebra.mp f.2
  have hS : f * aeval b H = aeval b G :=
    Subtype.ext (by rw [Subalgebra.coe_mul, hb, hb]; exact h_mem_subalg)
  have h1 := congrArg (fun g => D (ψ g)) hS
  have h2 := congrArg δ hS
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, h_deriv_eq_3] at h1
  rw [h_delta_leibniz, ← h_deriv_eq_3] at h2
  have key : ψ (aeval b H) * D (ψ f) = ψ (aeval b H) * δ f := by
    linear_combination h1 - h2 + ψ f * h_deriv_eq_3 H
  exact mul_left_cancel₀ (kernel_nonzero _ (by rw [hb, hc]; exact hH)) key

end valuation_height_bounds_3.derivations_and_power_series_independence
