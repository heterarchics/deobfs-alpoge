module
public import Proofs.poly_height_lower_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework

open entropy_decomposition_determinant Polynomial

namespace dehomogenize_homogeneous_coefficients

section subalgebra_extension_existence

variable {R : Type} [CommRing R] {q : ℕ}

theorem homogeneous_bivariate_coeff_degree {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem fin2_finsupp_eq_of_sum_eq {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) : d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem to_univariate_in_x1 (G : MvPolynomial (Fin 2) R) :
    dehomogenize_mvpoly G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [dehomogenize_mvpoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem dehomogenize_coeff_of_homogeneous {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (dehomogenize_mvpoly G).coeff (d 1) = G.coeff d := by
  rw [to_univariate_in_x1, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    by_cases h1 : d 1 = b 1
    · exact absurd (fin2_finsupp_eq_of_sum_eq (by rw [homogeneous_bivariate_coeff_degree hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem dehomogenize_coeff_vanishes_above_degree {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (dehomogenize_mvpoly G).coeff j = 0 := by
  rw [to_univariate_in_x1, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := homogeneous_bivariate_coeff_degree hG (MvPolynomial.mem_support_iff.1 hb)
  have kernel_nonzero : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, kernel_nonzero]

theorem dehomogenize_leading_coeff_dehomogenize_homogeneous_coefficients {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (dehomogenize_mvpoly G).coeff q = eval_two_var_poly G 0 1 := by
  have h := dehomogenize_coeff_of_homogeneous hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, eval_two_var_poly, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have hsum := homogeneous_bivariate_coeff_degree hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => homogeneous_poly_eval_bound_galois_valuation_analytic_structure (fin2_finsupp_eq_of_sum_eq (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem dehomogenize_injective_on_homogeneous {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : dehomogenize_mvpoly G = dehomogenize_mvpoly H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← dehomogenize_coeff_of_homogeneous hG d hd, ← dehomogenize_coeff_of_homogeneous hH d hd, h]
  · have h_min_spec : G.coeff d = 0 := by
      by_contra h'; exact hd (homogeneous_bivariate_coeff_degree hG h')
    have h_alg_indep_apply : H.coeff d = 0 := by
      by_contra h'; exact hd (homogeneous_bivariate_coeff_degree hH h')
    rw [h_min_spec, h_alg_indep_apply]

theorem dehomogenize_natDegree_eq_dehomogenize_homogeneous_coefficients {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : eval_two_var_poly G 0 1 ≠ 0) : (dehomogenize_mvpoly G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [dehomogenize_leading_coeff_dehomogenize_homogeneous_coefficients hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => dehomogenize_coeff_vanishes_above_degree hG hN

theorem scaled_product_linear_factors_homogeneous (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem dehomogenize_scaled_product_linear_factors (c : R) (θ : Fin q → R) :
    dehomogenize_mvpoly (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [dehomogenize_mvpoly, map_prod, Polynomial.algebraMap_eq]

end subalgebra_extension_existence

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem witt_vector_mem_p_span_iff_coeff_zero (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem hensel_lift_witt_vector_hensel_lift_witt_vectors (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have h_nat_degree_bound_2 : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, h_tsupport_subset⟩ := HenselianRing.is_henselian _ h_nat_degree_bound_2 (WittVector.teichmuller p a) (by
      rw [witt_vector_mem_p_span_iff_coeff_zero, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha, mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (witt_vector_mem_p_span_iff_coeff_zero p _).1 h_tsupport_subset
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end dehomogenize_homogeneous_coefficients

open dehomogenize_homogeneous_coefficients

theorem homogeneous_witt_poly_factorization : dehomogenize_homogeneous_coefficients := by
  intro p _ q G _ hG hg h_delta_3 u w hΔ hrel
  classical
  set f := dehomogenize_mvpoly G with hf_def
  set φ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := WittVector.constantCoeff
  have hg0 : eval_two_var_poly G 0 1 ≠ 0 := hg.ne_zero
  have total_coeff_degree : f.natDegree = q := dehomogenize_natDegree_eq_dehomogenize_homogeneous_coefficients hG hg0
  have hlead : f.leadingCoeff = eval_two_var_poly G 0 1 := by
    rw [leadingCoeff, total_coeff_degree, hf_def, dehomogenize_leading_coeff_dehomogenize_homogeneous_coefficients hG]
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (eval_two_var_poly G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have h_nat_degree_2 : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), total_coeff_degree]
  have hc : φ h_delta_3 ≠ 0 := (hΔ.map φ).ne_zero
  have scaled_eval_bound_2 : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ h_delta_3) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ h_delta_3)⁻¹ * u.map φ, Polynomial.C (φ h_delta_3)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ h_delta_3)⁻¹ * u.map φ * fb + Polynomial.C (φ h_delta_3)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ h_delta_3)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [scaled_eval_bound_2, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (B := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (p := fb)
    simpa [aroots, h_nat_degree_2] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun v => (e.symm v : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have fb_ne_zero : fb ≠ 0 := fun h => by simp [h] at h_nat_degree_2; omega
  have bounded_integral_power_and_root : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots fb_ne_zero).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have homogeneous_poly_deriv_at_zero : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) scaled_eval_bound_2
    simp only [eval_add, eval_mul, bounded_integral_power_and_root v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    hensel_lift_witt_vector_hensel_lift_witt_vectors p f (by rw [hlead]; exact hg) (a v) (bounded_integral_power_and_root v) (homogeneous_poly_deriv_at_zero v)
  choose θ h_theta_eq zero_lin_term_eq_one using hL
  have h_siegel_exists : (fun v => (θ v).coeff 0) = a := funext zero_lin_term_eq_one
  have h_theta_injective : Function.Injective θ := fun v v' h => ha (by rw [← zero_lin_term_eq_one, ← zero_lin_term_eq_one, h])
  refine ⟨θ, by rw [h_siegel_exists]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map h_theta_injective Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots rational_in_zmultiples_implies_zero).2 (h_theta_eq v)
  have card_kernel_le_s : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [card_kernel_le_s, ← total_coeff_degree]; exact card_roots' f)
  have hfac : f = Polynomial.C (eval_two_var_poly G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, card_kernel_le_s, total_coeff_degree])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine dehomogenize_injective_on_homogeneous hG (scaled_product_linear_factors_homogeneous _ θ) ?_
  rw [dehomogenize_scaled_product_linear_factors, ← hf_def]
  exact hfac

end bounded_height_framework.height_bound_framework
