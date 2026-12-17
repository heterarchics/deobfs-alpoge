module
public import Proofs.torsion_bound_weierstrass
public import Proofs.truncated_poly_valuation
public import Proofs.hermitian_modular_forms
public import Proofs.analytic_j_invariant
public import Proofs.j_invariant_analytic_divisibility

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups

private lemma modular_form_analyticity {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) :
    AnalyticAt ℂ (fun z => R ψ τ₀ (ofComplex z)) τ₁ := by
  have hb : ∀ i, AnalyticAt ℂ (fun z => b i (ofComplex z)) τ₁ := fun i =>
    (UpperHalfPlane.mdifferentiable_iff.1 (hR.expansion i).1).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ₁.2)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.pos.2.ne'
  have heq : (fun z => R ψ τ₀ (ofComplex z)) = fun z =>
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₀ * b i' (ofComplex z) := by
    funext z
    rw [← hR.tensor ψ τ₀ (ofComplex z) hψ, inv_mul_cancel_left₀ hn]
  rw [heq]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun i' _ => analyticAt_const.mul (hb i'))

private lemma eval2_natDegree_bound {S K : Type*} [CommRing S] [CommRing K] (f : S →+* K) (a : K)
    (P : MvPolynomial (Fin 2) S) :
    (MvPolynomial.eval₂ (C.comp f) ![C a, X] P).natDegree ≤ P.degreeOf 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [Fin.prod_univ_two]
  simp only [RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← C_pow, ← mul_assoc, ← C_mul]
  exact (natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hs)

private lemma vanishing_order_bound_j_invariant_torsion_3 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (effective_transfer_hyp : analytic_order_comparison t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (τ₀ τ₁ : ℍ) (hmo : modular_matrix_vanishing ψ τ₀ τ₁) (h0 : modular_j_invariant_ratio τ₁ ≠ 0) (h_1728_ne_zero : modular_j_invariant_ratio τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁) :
    e ≤ A / p := by
  classical
  set S := Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) with hS
  have hmem : ∀ ψ', ψ' ∈ S ↔ ψ'.det = t := fun ψ' => by simp [hS]
  obtain ⟨Q, hQ, total_coeff_degree, hconj⟩ := kohnen_structure.monic_polynomial_factorization_j_invariant_torsion hR
  obtain ⟨φ, -, hφ, hfac⟩ := hconj (RingEquiv.refl _)
  have h_adjoin_divisibility : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (cyclotomic_subring p).subtype
      ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂]) = ∏ ψ' ∈ S, (X - C (R ψ' z₁ z₂)) := by
    intro z₁ z₂
    simpa [hφ rfl] using hfac z₁ z₂
  have hd : Q.natDegree = S.card := by
    have := congrArg natDegree (h_adjoin_divisibility τ₀ τ₀)
    rwa [hQ.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at this
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨ψ, (hmem ψ).2 hψ⟩
  set c : ℂ[X] := MvPolynomial.eval₂ (C.comp (cyclotomic_subring p).subtype) ![C (modular_j_invariant_ratio τ₀), X]
    (Q.coeff 0) with hc
  have h_eval_3 : ∀ w, c.eval w =
      MvPolynomial.eval₂ (cyclotomic_subring p).subtype ![modular_j_invariant_ratio τ₀, w] (Q.coeff 0) := by
    intro w
    rw [hc, ← coe_evalRingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext x
      simp
    · funext i
      fin_cases i <;> simp
  have hfz : ∀ z : ℂ, c.eval (modular_j_invariant_ratio (ofComplex z)) = ∏ ψ' ∈ S, -R ψ' τ₀ (ofComplex z) := by
    intro z
    rw [h_eval_3, ← MvPolynomial.coe_eval₂Hom, ← coeff_map, h_adjoin_divisibility, coeff_zero_eq_eval_zero,
      eval_prod]
    simp
  have han : AnalyticAt ℂ (fun z => c.eval (modular_j_invariant_ratio (ofComplex z))) τ₁ := by
    simp_rw [hfz]
    exact Finset.analyticAt_fun_prod _ fun ψ' h => ((hle ψ' ((hmem ψ').1 h)).1).neg
  have hg : ∀ ψ' ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
      ∀ᶠ z in nhds (τ₁ : ℂ), R ψ' τ₀ (ofComplex z) = (z - τ₁) ^ e • g z := fun ψ' h =>
    (natCast_le_analyticOrderAt (hle ψ' ((hmem ψ').1 h)).1).1 (hle ψ' ((hmem ψ').1 h)).2
  choose! g hga h_estimate_2 using hg
  have add_order_eq_n : ((e * S.card : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z => (c.map (RingHom.id ℂ)).eval (modular_j_invariant_ratio (ofComplex z))) τ₁ := by
    rw [Polynomial.map_id]
    refine (natCast_le_analyticOrderAt han).2 ⟨fun z => ∏ ψ' ∈ S, -g ψ' z,
      Finset.analyticAt_fun_prod _ fun ψ' h => (hga ψ' h).neg, ?_⟩
    filter_upwards [(Filter.eventually_all_finset S).2 h_estimate_2] with z hz
    rw [hfz, Finset.prod_congr rfl fun ψ' h => by rw [hz ψ' h], smul_eq_mul, pow_mul,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ' _ => ?_
    rw [smul_eq_mul, mul_neg]
  have hdvd := vanishing_order_divisibility (RingHom.id ℂ) c τ₁ (modular_j_invariant_ratio τ₁) rfl h0 h_1728_ne_zero _ add_order_eq_n
  have hc0 : c ≠ 0 := by
    intro hc0
    have kernel_nonzero : ∀ ψ' ∈ S, ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, R ψ' τ₀ (ofComplex z) ≠ 0 := by
      intro ψ' h
      refine ((hle ψ' ((hmem ψ').1 h)).1.eventually_eq_zero_or_eventually_ne_zero).resolve_left
        fun hz => ?_
      exact (effective_transfer_hyp ψ ψ' τ₀ τ₁ hψ ((hmem ψ').1 h) hmo).1 (analyticOrderAt_eq_top.2 hz)
    obtain ⟨z, hz⟩ := ((Filter.eventually_all_finset S).2 kernel_nonzero).exists
    have h1 := hfz z
    rw [hc0, eval_zero] at h1
    exact Finset.prod_ne_zero_iff.2 (fun ψ' h => neg_ne_zero.2 (hz ψ' h)) h1.symm
  have poly_existence : e * S.card ≤ S.card * A / p := by
    have h1 := natDegree_le_of_dvd hdvd hc0
    rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one] at h1
    have h2 := (total_coeff_degree 0).2
    rw [hd, Nat.sub_zero] at h2
    exact h1.trans ((eval2_natDegree_bound _ _ _).trans h2)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Nat.le_div_iff_mul_le hp] at poly_existence ⊢
  refine Nat.le_of_mul_le_mul_left ?_ hcard
  calc S.card * (e * p) = e * S.card * p := by ring
    _ ≤ S.card * A := poly_existence

theorem modular_vanishing_factorization {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (effective_transfer_hyp : analytic_order_comparison t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (τ₀ τ₁ : ℍ) (hmo : modular_matrix_vanishing ψ τ₀ τ₁) (h0 : modular_j_invariant_ratio τ₁ ≠ 0) (h_1728_ne_zero : modular_j_invariant_ratio τ₁ ≠ 1728) :
    ∃ (e : ℕ) (H : ℂ → ℂ), AnalyticAt ℂ H τ₁ ∧ H τ₁ ≠ 0 ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₁) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁) ∧
      e ≤ A / p := by
  have det_t_map := fun ψ' (hψ' : ψ'.det = t) => effective_transfer_hyp ψ ψ' τ₀ τ₁ hψ hψ' hmo
  have h_map_injective : analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁ =
      ((analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁).toNat : ℕ∞) :=
    (ENat.natCast_toNat (det_t_map ψ hψ).1).symm
  set e := (analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁).toNat with he
  obtain ⟨H, h_analytic_on_nhd_2, kernel_ball_eq, h_eval_bound⟩ :=
    analytic_factorization_j_invariant (modular_form_analyticity hR ψ hψ τ₀ τ₁) h0 h_1728_ne_zero e h_map_injective.ge
  have hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁ := fun ψ' hψ' =>
    ⟨modular_form_analyticity hR ψ' hψ' τ₀ τ₁, h_map_injective ▸ (det_t_map ψ' hψ').2⟩
  exact ⟨e, H, h_analytic_on_nhd_2, h_eval_bound h_map_injective, kernel_ball_eq, hle,
    vanishing_order_bound_j_invariant_torsion_3 hR effective_transfer_hyp ψ hψ τ₀ τ₁ hmo h0 h_1728_ne_zero e hle⟩

theorem p_adic_root_multiplicity {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (Q : Polynomial (MvPolynomial (Fin 2) (cyclotomic_subring p))) (hQ : Q.Monic)
    (hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (cyclotomic_subring p).subtype
        ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)))
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : modular_j_invariant_ratio τ₁ ≠ 0)
    (h_1728_ne_zero : modular_j_invariant_ratio τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_poly_identity : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₁) ^ e * H z)
    (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomic_subring p, x ∈ E) (x₀ x₁ : E) (hx₀ : (x₀ : ℂ) = modular_j_invariant_ratio τ₀)
    (hx₁ : (x₁ : ℂ) = modular_j_invariant_ratio τ₁) (h_ring_hypothesis : H τ₁ ∈ E) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (bivariate_polynomial_substitution (cyclotomic_subfield_inclusion p E hE) Q x₀).coeff i) ∧
      (truncated_polynomial_transform (bivariate_polynomial_substitution (cyclotomic_subfield_inclusion p E hE) Q x₀) x₁ e).IsRoot ⟨H τ₁, h_ring_hypothesis⟩ := by
  classical
  have h_nat_degree : (Q.map (MvPolynomial.map (cyclotomic_subfield_inclusion p E hE))).Monic := hQ.map _
  have total_coeff_degree : (Q.map (MvPolynomial.map (cyclotomic_subfield_inclusion p E hE))).natDegree = Q.natDegree :=
    hQ.natDegree_map _
  have h_diff_on : bivariate_polynomial_substitution (RingHom.id E) (Q.map (MvPolynomial.map (cyclotomic_subfield_inclusion p E hE))) x₀ =
      bivariate_polynomial_substitution (cyclotomic_subfield_inclusion p E hE) Q x₀ := by
    simp only [bivariate_polynomial_substitution, Polynomial.map_map]
    congr 1
    ext <;> simp [cyclotomic_subfield_inclusion]
  have H_product_rule : ∀ z₁ z₂ : ℍ, (Q.map (MvPolynomial.map (cyclotomic_subfield_inclusion p E hE))).map
      ((MvPolynomial.eval ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂]).comp (MvPolynomial.map E.subtype)) =
      ∏ k : {ψ : Matrix (Fin 2) (Fin 2) (ZMod p) // ψ.det = t}, (X - C (R k.1 z₁ z₂)) := by
    intro z₁ z₂
    have hcomp : ((MvPolynomial.eval ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂]).comp
        (MvPolynomial.map E.subtype)).comp (MvPolynomial.map (cyclotomic_subfield_inclusion p E hE)) =
        MvPolynomial.eval₂Hom (cyclotomic_subring p).subtype ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂] := by
      ext <;> simp [cyclotomic_subfield_inclusion]
    rw [Polynomial.map_map, hcomp, hfac, Finset.prod_subtype
      (p := fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) _ (fun ψ => by simp)]
  obtain ⟨h1, h2⟩ := divisibility_and_root_of_transformed_polynomial _ h_nat_degree
    (fun k : {ψ : Matrix (Fin 2) (Fin 2) (ZMod p) // ψ.det = t} => R k.1) H_product_rule τ₀ τ₁ x₀ x₁ hx₀
    hx₁ h0 h_1728_ne_zero e fun k => hle k.1 k.2
  rw [h_diff_on, total_coeff_degree] at h1
  rw [h_diff_on] at h2
  exact ⟨h1, h2 ⟨ψ, hψ⟩ H hH h_poly_identity h_ring_hypothesis⟩

end valuation_height_bounds_4.entropy_structure
