import Proofs.spectral_valuation_idempotents
import Proofs.polynomial_function_closure

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.weight_decomposition_proximity Polynomial
open Algebra (adjoin)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {n k : ℕ} {A M : sq_matrix n ℂ} {v : Val ℂ} {f : ℤ[X]} {B : ℝ} {z : ℂ}

open scoped ComplexOrder in
theorem lift_map_ring_equiv_compat {Q η : sq_matrix n ℝ} (q : Q.PosDef) (e : ηᵀ * Q * η = Q) :
    cyclic_vector_property_cartan_subalgebra_spectral (η.map Complex.ofRealHom) ∧ ∀ μ ∈ spectrum ℂ (η.map Complex.ofRealHom), ‖μ‖ = 1 := by
  have p : (Q.map Complex.ofRealHom).PosDef := one_over_E_positive q
  have s : ∀ u, η.map Complex.ofRealHom *ᵥ star u = star (η.map Complex.ofRealHom *ᵥ u) := fun u => funext fun i => by
    simp [mulVec, dotProduct]
  have i : ∀ u w, (η.map Complex.ofRealHom *ᵥ u) ⬝ᵥ Q.map Complex.ofRealHom *ᵥ η.map Complex.ofRealHom *ᵥ w =
      u ⬝ᵥ Q.map Complex.ofRealHom *ᵥ w := fun u w => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, e]
  generalize η.map Complex.ofRealHom = H at s i
  generalize Q.map Complex.ofRealHom = P at p i
  have a : ∀ (μ : ℂ) u, u ≠ 0 → H *ᵥ u = μ • u → star μ * μ = 1 := fun μ u z k => mul_right_cancel₀ (p.dotProduct_mulVec_pos z).ne' (by
    rw [one_mul, ← smul_eq_mul, mul_smul, ← dotProduct_smul μ, ← smul_dotProduct, ← mulVec_smul, ← star_smul, ← k, ← s, i])
  refine ⟨fun W h y => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W y).1 fun l hl => ?_, fun μ m => ?_⟩
  · obtain ⟨u, hu⟩ := vecMul_surjective_iff_isUnit.2 p.isUnit fun j => l (Pi.single j 1)
    replace hu : ∀ w, l w = u ⬝ᵥ P *ᵥ w := fun w => by
      rw [dotProduct_mulVec, show u ᵥ* P = _ from hu, dotProduct_comm]
      conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul l _ _
    by_contra z
    obtain ⟨w, w_of_EE_identity, w_is_grade_zero, μ, w_of_WEx_identity⟩ := invariant_subspace_has_eigenvector (A := H) (W := ⟨⟨⟨{u | ∀ (μ : ℂ) w, H *ᵥ w = μ • w → u ⬝ᵥ P *ᵥ w = 0}, fun a b μ w k => by
      rw [add_dotProduct, a μ w k, b μ w k, add_zero]⟩, fun _ _ _ => zero_dotProduct _⟩, fun c _ a μ w k => by
        rw [smul_dotProduct, a μ w k, smul_zero]⟩) (w := u) (fun u b μ w k => by
      obtain rfl | o := eq_or_ne w 0
      · rw [mulVec_zero, dotProduct_zero]
      · rw [← one_smul ℂ w, ← a μ w o k, mul_smul, ← k, mulVec_smul, dotProduct_smul, i, b μ w k, smul_zero])
      (fun μ w k => (hu w).symm.trans ((Submodule.mem_dualAnnihilator l).1 hl w (h μ w k))) fun t => z (by rw [hu, t, zero_dotProduct])
    exact (p.dotProduct_mulVec_pos (star_ne_zero.2 w_is_grade_zero)).ne' (by rw [star_star]; exact w_of_EE_identity (star μ) _ (by rw [s, w_of_WEx_identity, star_smul]))
  · obtain ⟨u, z, k⟩ := spectrum_iff_eigenvalue_cartan_subalgebra_spectral.1 m
    have := congrArg norm (a μ u z k)
    rw [norm_mul, norm_star, norm_one] at this
    exact (mul_self_eq_one_iff.1 this).resolve_right (by linarith [norm_nonneg μ])
theorem separable_minpoly_integral_bound {A : sq_matrix n ℚ} (d : cyclic_vector_property_cartan_subalgebra_spectral (map_ofReal_formula A)) : (minpoly ℚ A).Separable ∧ (IsIntegral ℤ A → ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ n ∧
    aeval A f = 0 ∧ (f.map (algebraMap ℤ ℂ)).Separable ∧ ∀ z, aeval z f = 0 → z ∈ spectrum ℂ (map_ofReal_formula A)) := by
  have m := minpoly.monic (isIntegral A)
  have s : (minpoly ℚ A).Separable := PerfectField.separable_iff_squarefree.2 fun s ⟨t, e⟩ => by
    have z : aeval (map_ofReal_formula A) (s * t) = 0 := (d.of_exists_and_bound (aeval_map_algebraMap ℂ (map_ofReal_formula A) (s * t) ▸ aeval_mem_adjoin_singleton ℂ _)).ext
      fun μ w k => (nilpotent_eigenvector_is_zero ⟨2, by
        rw [← map_pow, show (s * t) ^ 2 = minpoly ℚ A * t by rw [e]; ring, map_mul, show map_ofReal_formula A = (Algebra.ofId ℚ ℂ).mapMatrix A from rfl,
          aeval_algHom_apply, minpoly.aeval, map_zero, zero_mul]⟩ k).trans (zero_mulVec w).symm
    have := minpoly.dvd ℚ A (p := s * t) (map_injective (algebraMap ℚ ℂ).injective ((aeval_algHom_apply
      (Algebra.ofId ℚ ℂ).mapMatrix A _).symm.trans (z.trans (Matrix.map_zero _ (map_zero _)).symm)))
    rw [mul_assoc] at e
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right (right_ne_zero_of_mul (e ▸ m.ne_zero))).1 (by rwa [one_mul, ← e]))
  refine ⟨s, fun ⟨p, p1, p2⟩ => ?_⟩
  obtain ⟨f, e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ p1 (minpoly.dvd ℚ A ((aeval_map_algebraMap ℚ A p).trans p2))
  rw [m.leadingCoeff, map_one, mul_one] at e
  have i := (algebraMap ℤ ℚ).injective_int
  refine ⟨f, monic_of_injective i (e ▸ m), (natDegree_map_eq_of_injective i f).symm.trans_le (e ▸ (natDegree_le_of_dvd
    A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero).trans_eq (by simp)), by rw [← aeval_map_algebraMap ℚ, e, minpoly.aeval], by
      rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ, ← Polynomial.map_map, e]; exact s.map, fun z t => mem_spectrum_iff_isRoot_charpoly.2 ?_⟩
  rw [show (map_ofReal_formula A).charpoly = _ from charpoly_map A (algebraMap ℚ ℂ), IsRoot, eval_map_algebraMap]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero A.minpoly_dvd_charpoly (by rwa [← e, aeval_map_algebraMap])
theorem product_norm_bound_spectral_bounds_and_nilpotency (s : Multiset ℂ) (b : 1 ≤ B) (c : s.card ≤ k) (h : ∀ x ∈ s, ‖x‖ ≤ B) : ‖s.prod‖ ≤ B ^ k := by
  refine le_trans ?_ (pow_le_pow_right₀ b c)
  clear c
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    exact mul_le_mul (h a (by simp)) (ih fun x m => h x (by simp [m])) (norm_nonneg _) (zero_le_one.trans b)
theorem homogeneous_poly_eval_growth_bound {g : ℂ[X]} (m : g.Monic) (c : g.natDegree ≤ k) (h : ∀ x, g.IsRoot x → ‖x‖ ≤ B) (t : ‖z‖ ≤ B) :
    ‖g.eval z‖ ≤ (2 * B + 1) ^ k := by
  rw [(IsAlgClosed.splits g).eq_prod_roots_of_monic m, eval_multiset_prod, Multiset.map_map]
  refine product_norm_bound_spectral_bounds_and_nilpotency _ (by linarith [norm_nonneg z]) (by simpa using (card_roots' g).trans c) (Multiset.forall_mem_map_iff.2 fun x o => ?_)
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
  linarith [norm_sub_le z x, h x (isRoot_of_mem_roots o)]
theorem coeff_is_integral {K : Type} [CommRing K] [IsDomain K] {F : K[X]} {z : K} (m : F.Monic) (r : F.IsRoot z) : ∃ g, F = (X - C z) * g ∧ g.Monic ∧
    g.natDegree ≤ F.natDegree ∧ g.eval z = F.derivative.eval z := by
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 r
  exact ⟨g, rfl, (monic_X_sub_C z).of_mul_monic_left m, natDegree_le_of_dvd (dvd_mul_left _ _) m.ne_zero, by simp⟩
theorem gcd_in_span_bound (m : f.Monic) (c : f.natDegree ≤ k) (s : (f.map (algebraMap ℤ ℂ)).Separable) {B : ℕ} (h : ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ B) :
    ∃ d : ℕ, 0 < d ∧ d ≤ ((2 * B + 1) ^ k) ^ k ∧ (d : ℤ[X]) ∈ Ideal.span {f, f.derivative} := by
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl
    ((natDegree_derivative_le f).trans ((Nat.sub_le _ _).trans (Nat.le_succ _))) (.inr (Nat.succ_ne_zero _))
  have m' := m.map (algebraMap ℤ ℂ)
  have g := m.natDegree_map (algebraMap ℤ ℂ)
  have r := resultant_eq_prod_eval _ (f.map (algebraMap ℤ ℂ)).derivative _ ((natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans (Nat.le_succ _))) (IsAlgClosed.splits (f.map (algebraMap ℤ ℂ)))
  conv_lhs at r => rw [derivative_map, g, resultant_map_map]
  rw [m'.leadingCoeff, one_pow, one_mul] at r
  simp only [← eval_map_algebraMap] at h
  generalize f.resultant _ _ _ = d at e r
  refine ⟨d.natAbs, Int.natAbs_pos.2 fun z => ?_, ?_, Ideal.mem_span_pair.2 ⟨C d.sign * p, C d.sign * q, ?_⟩⟩
  · obtain ⟨x, a, b⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 (r.symm.trans (by rw [z, map_zero])))
    exact s.aeval_derivative_ne_zero (isRoot_of_mem_roots a) b
  · have : ‖algebraMap ℤ ℂ d‖ ≤ ((2 * B + 1) ^ k) ^ k := by
      rw [r]
      refine product_norm_bound_spectral_bounds_and_nilpotency _ (one_le_pow₀ (le_add_of_nonneg_left (by positivity))) ((Multiset.card_map _ _).trans_le
        ((card_roots' _).trans (g.trans_le c))) (Multiset.forall_mem_map_iff.2 fun x o => ?_)
      obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := coeff_is_integral m' (isRoot_of_mem_roots o)
      exact (congrArg norm u4).symm.trans_le (homogeneous_poly_eval_growth_bound double_submodule_via_product (triple_product_of_t_minus_one_is_zero.trans (g.trans_le c))
        (fun y t => h y (by rw [u1, eval_mul, t.eq_zero, mul_zero])) (h x (isRoot_of_mem_roots o)))
    rw [eq_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at this
    exact_mod_cast this
  · rw [← map_natCast C, Int.natCast_natAbs, ← Int.sign_mul_self_eq_abs, map_mul, ← e]
    ring
theorem le_of_gen_le (h : IsIntegral ℤ z) : v.ν z ≤ 1 := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := (⟨⟨⟨⟨⟨{x | v.ν x ≤ 1}, fun a b => (map_mul v.ν _ _).trans_le
    (mul_le_one₀ a (v.ν.nonneg _) b)⟩, v.ν.map_one.le⟩, fun a b => (v.le_add_dup _ _).trans (max_le a b), v.ν.map_zero.trans_le zero_le_one⟩,
    fun a => (v.ν.map_neg _).trans_le a⟩, fun x => (le_total (v.ν x) 1).imp_right fun a => (map_inv₀ v.ν x).trans_le
      (inv_le_one_of_one_le₀ a)⟩ : ValuationSubring ℂ)))
  exact y.2
theorem monomial_inverse_map (h : IsIntegral ℤ z) (a : lifting_condition_integrality_embedding_bounded v 1 A) : lifting_condition_integrality_embedding_bounded v 1 (z • A) :=
  fun i j => (map_mul v.ν _ _).trans_le (mul_le_one₀ (le_of_gen_le h) (v.ν.nonneg _) (a i j))
theorem valuation_smul_power_bound (dg : cyclic_vector_property_cartan_subalgebra_spectral A) (m : f.Monic) (c : f.natDegree ≤ k) (s : (f.map (algebraMap ℤ ℂ)).Separable) (e : aeval A f = 0) {d N : ℕ}
    (o : (d : ℤ[X]) ∈ Ideal.span {f, f.derivative}) (a : lifting_condition_integrality_embedding_bounded v 1 ((N : ℂ) • A)) {ψ : ℂ → ℤ} (h : local_chart_independence_structure A M fun μ => ψ μ) :
    lifting_condition_integrality_embedding_bounded v 1 ((N ^ k * d : ℂ) • M) := by
  classical
  obtain ⟨p, q, o⟩ := Ideal.mem_span_pair.1 o
  obtain ⟨R, r, c⟩ : ∃ R : Finset ℂ, f.map (algebraMap ℤ ℂ) = ∏ μ ∈ R, (X - C μ) ∧ R.card ≤ k := ⟨⟨_, nodup_roots s⟩,
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (m.map _), (card_roots' _).trans (natDegree_map_le.trans c)⟩
  have height_zero_real : ∀ μ, aeval μ f = 0 ↔ μ ∈ R := fun μ => by
    rw [← eval_map_algebraMap, r]
    simp [eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have i : ∀ μ ∈ R, IsIntegral ℤ μ := fun μ t => ⟨f, m, (height_zero_real μ).2 t⟩
  have j : ∀ a : ℤ, IsIntegral ℤ (a : ℂ) := fun a => isIntegral_algebraMap
  have j' : IsIntegral ℤ (N : ℂ) := Int.cast_natCast (R := ℂ) N ▸ j N
  have g : ∀ T ⊆ R, lifting_condition_integrality_embedding_bounded v 1 ((N : ℂ) ^ T.card • aeval A (∏ μ ∈ T, (X - C μ))) := fun T => T.induction_on (fun _ => by
    simpa using identity_matrix_degree_zero) fun μ T t ih u => by
      rw [Finset.prod_insert t, Finset.card_insert_of_notMem t, map_mul, pow_succ', ← smul_mul_smul_comm, map_sub, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, smul_add, ← neg_smul]
      exact homogenize_with_none (a.add (monomial_inverse_map j' (monomial_inverse_map (i μ (u (by simp))).neg identity_matrix_degree_zero))) (ih ((Finset.subset_insert _ _).trans u))
  rw [mul_smul, show (d : ℂ) • M = ∑ l ∈ R, (ψ l * aeval l q) • aeval A (∏ μ ∈ R.erase l, (X - C μ)) from dg.ext fun l w t => by
    obtain rfl | w_is_grade_zero := eq_or_ne w 0
    · rw [mulVec_zero, mulVec_zero]
    have u := aeval_eigenvalue_map A (f.map (algebraMap ℤ ℂ)) l w t
    rw [aeval_map_algebraMap, e, zero_mulVec, eq_comm, smul_eq_zero] at u
    replace u := (eval_map_algebraMap f l).symm.trans (u.resolve_right w_is_grade_zero)
    have x := congrArg (aeval l) o
    rw [map_add, map_mul, map_mul, u, mul_zero, zero_add, map_natCast, ← eval_map_algebraMap f.derivative, ← derivative_map, r,
      ← Finset.mul_prod_erase _ _ ((height_zero_real l).1 u), derivative_mul, eval_add, eval_mul, eval_mul] at x
    simp only [sum_mulVec, smul_mulVec, h l w t, aeval_eigenvalue_map A _ l w t, smul_smul]
    rw [Finset.sum_eq_single_of_mem l ((height_zero_real l).1 u) fun b _ y => by
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨y.symm, (height_zero_real l).1 u⟩) (by simp), mul_zero, zero_smul], ← x]
    simp only [derivative_X_sub_C, eval_one, eval_sub, eval_X, eval_C]
    exact congrArg (· • w) (by ring), Finset.smul_sum]
  intro a b
  rw [Matrix.sum_apply]
  refine sum_bounded_by _ zero_le_one fun l t => ?_
  rw [smul_comm, ← Nat.sub_add_cancel ((Finset.card_erase_le (a := l)).trans c), pow_add, mul_smul ((N : ℂ) ^ _)]
  exact monomial_inverse_map ((j _).mul (adjoin_le_integralClosure (i l t) (aeval_mem_adjoin_singleton ℤ l))) (monomial_inverse_map (j'.pow _) (g _ (R.erase_subset l))) a b

end almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
