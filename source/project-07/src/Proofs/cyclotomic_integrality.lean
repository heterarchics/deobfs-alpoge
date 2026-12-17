module
public import Proofs.sl2_det_decomposition

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma element_of_is_integral {p : ℕ} [Fact p.Prime] {x : ℂ}
    (hx : x ∈ cyclotomic_subring p) : IsIntegral ℤ x := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : cyclotomic_subring p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hx

private lemma aeval_preserves_integrality_valuation_height_bounds_5 {p : ℕ} [Fact p.Prime]
    (P : Polynomial (cyclotomic_subring p)) {z : ℂ} (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (Polynomial.aeval z P) := by
  have hmem : Polynomial.aeval z P ∈ integralClosure ℤ ℂ := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact Subalgebra.mul_mem _ (element_of_is_integral (P.coeff i).2)
      (Subalgebra.pow_mem _ hz _)
  exact hmem

theorem integrality_preservation_valuation_height_bounds_5 (hS : vector_q_expansion_conjecture_valuation_height_bounds_5_3) {p : ℕ} [Fact p.Prime]
    {ι : Type} [Fintype ι] (F : ι → ℍ → ℂ) (b : ℕ) (β : ι → ℕ → ℂ)
    (dg_deg_bot_eq : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι, ∀ i τ, F i (γ • τ) = F (e i) τ)
    (hβ : ∀ i n, β i n ∈ cyclotomic_subring p) (exp_nilpotent_intertiner : ∀ i, qparam_expansion_property p b (F i) (β i))
    {τ₀ : ℍ} (hj : IsIntegral ℤ (modular_j_invariant_ratio τ₀)) (i : ι) : IsIntegral ℤ (F i τ₀) := by
  classical
  set s : Multiset ℂ := Finset.univ.val.map fun i => F i τ₀ with hs
  have he : ∀ k, IsIntegral ℤ (s.esymm k) := by
    intro k
    obtain ⟨P, -, -, hP⟩ := hS (cyclotomic_subring p) ⊤ ι F p b (fun i n => ⟨β i n, hβ i n⟩)
      (Fact.out : p.Prime).pos dg_deg_bot_eq (fun _ _ => Submodule.mem_top) (fun i τ => (exp_nilpotent_intertiner i).2 τ) k
    rw [hs, hP τ₀]
    exact aeval_preserves_integrality_valuation_height_bounds_5 P hj
  have hlift : (s.map fun t => Polynomial.X - Polynomial.C t).prod ∈
      Polynomial.lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm]
    refine Subsemiring.sum_mem _ fun j _ => Subsemiring.mul_mem _ (Subsemiring.pow_mem _ ?_ _)
      (Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts _ _))
    · simpa using Polynomial.C_mem_lifts (algebraMap (integralClosure ℤ ℂ) ℂ) (-1)
    · exact Polynomial.C_mem_lifts (algebraMap (integralClosure ℤ ℂ) ℂ) ⟨_, he j⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    (Polynomial.monic_multiset_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C t)
  refine isIntegral_trans (A := integralClosure ℤ ℂ) _ ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_multiset_prod]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2
    ⟨Polynomial.X - Polynomial.C (F i τ₀), Multiset.mem_map.2 ⟨F i τ₀, ?_, rfl⟩, by simp⟩)
  exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩

theorem integral_j_invariant_from_matrix (hT : axiom_bundle_for_modular_invariant_program) {l : ℕ} (hl : l.Prime) {τ₀ : ℍ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (h_tau_pos : perm_preserves_agreement_sets A τ₀ τ₀) :
    IsIntegral ℤ (modular_j_invariant_ratio τ₀) := by
  obtain ⟨γ, b, h_sl2_decomp⟩ := sl2_decomposition_of_det_l_matrix hl A hA
  obtain ⟨F, -, hlead, -, hF⟩ := hT.pocklington_condition l hl
  have h_last_bound : 0 < l := hl.pos
  let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (τ₀ : ℂ) + x.2.1) / x.2.2)
  have existence_special_eigenvector : ∀ x ∈ factorization_triples l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
    intro x hx
    simp only [factorization_triples, Finset.mem_filter] at hx
    obtain ⟨-, hmul, -⟩ := hx
    have h1 : 0 < x.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hmul; omega
    have h2 : 0 < x.2.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hmul; omega
    have hasFDeriv_im_of_hasDerivAt : 0 < ((x.1 * (τ₀ : ℂ) + x.2.1) / x.2.2).im := by
      rw [Complex.div_natCast_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
        add_zero, UpperHalfPlane.coe_im]
      have := τ₀.im_pos
      positivity
    simp only [pt, ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
  obtain ⟨x, hx, hK⟩ : ∃ x ∈ factorization_triples l,
      congruence_matrix_family l b = !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
    cases b with
    | none => exact ⟨(l, 0, 1), by simp [factorization_triples]; omega, by simp [congruence_matrix_family]⟩
    | some k => exact ⟨(1, k.val, l), by simp [factorization_triples]; omega, by simp [congruence_matrix_family]⟩
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    have hx' := hx
    simp only [factorization_triples, Finset.mem_filter] at hx'
    exact Nat.cast_ne_zero.2 (by omega)
  have j_eq_x : modular_j_invariant_ratio (pt x) = modular_j_invariant_ratio τ₀ := by
    rw [hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding.2]
    refine ⟨γ, UpperHalfPlane.ext ?_⟩
    have hD : ((algebraMap ℤ ℝ (γ 1 0) : ℂ) * (pt x : ℂ) + (algebraMap ℤ ℝ (γ 1 1) : ℂ)) ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) (pt x)
      simpa [UpperHalfPlane.denom] using this
    rw [coe_specialLinearGroup_apply, div_eq_iff hD, existence_special_eigenvector x hx]
    have e := h_tau_pos.2
    rw [h_sl2_decomp, hK] at e
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    field_simp
    linear_combination e
  have h0 : (F.map (Int.castRingHom ℂ)).eval (modular_j_invariant_ratio τ₀) = 0 := by
    rw [hF τ₀ pt existence_special_eigenvector]
    exact Finset.prod_eq_zero hx (sub_eq_zero.2 j_eq_x.symm)
  refine ⟨-F, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hlead, neg_neg]
  · rw [Polynomial.eval₂_neg, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, h0, neg_zero]

end valuation_height_bounds_4
