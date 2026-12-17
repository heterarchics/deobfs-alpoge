import Proofs.ackermann_valuation_transfer
import Proofs.valuation_subring_factorization

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.field_extension_existence
open Polynomial fast_growing_bounds_algebraic.K tower_exp_and_integral_bounds
variable {κ : Type} [Fintype κ] {R : ℕ} {g : MvPolynomial (κ ⊕ Unit) ℂ}
theorem bounded_degree_polynomials_finite_valuation_subring_factorization (κ : Type) [Fintype κ] (R : ℕ) : {P : MvPolynomial κ ℂ | analytic_path_structure R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : monic_weighted_homogeneous_structure κ R => arithmetical_definability.root_set_finite_in_char_zero (K := ℂ) R).image perm_cond_apply).subset fun P h => ⟨_, fun _ => h.2 _, truncation_inverse_of_bounded_degree h.1⟩
def beta_characterization_via_ring_hom (ζ : κ → ℂ) : MvPolynomial (κ ⊕ Unit) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval (Sum.elim (fun i => C (ζ i)) fun _ => X)
omit [Fintype κ] in
theorem aeval_eval_commutes_valuation_subring_factorization (ζ : κ → ℂ) (t : ℂ) (g) : (beta_characterization_via_ring_hom ζ g).eval t = MvPolynomial.eval (Sum.elim ζ fun _ => t) g :=
  (MvPolynomial.comp_aeval_apply _ (aeval t) g).trans (congrArg (MvPolynomial.eval · g) (funext (Sum.rec (by simp) (by simp))))
def homogeneous_scaling_property (d : ℕ) (g : MvPolynomial (κ ⊕ Unit) ℂ) : Prop := ∀ (s : ℂ) ζ, beta_characterization_via_ring_hom (s • ζ) g = C (s ^ d) * beta_characterization_via_ring_hom ζ g
theorem index_var (h : analytic_path_structure R g) {h_q} (n : beta_characterization_via_ring_hom h_q g ≠ 0) : ∃ d ≤ R, ∃ g', analytic_path_structure R g' ∧ beta_characterization_via_ring_hom h_q g' ≠ 0 ∧ homogeneous_scaling_property d g' ∧
    ∀ ζ t, (∀ s : ℂ, s ≠ 0 → (beta_characterization_via_ring_hom (s • ζ) g).eval t = 0) → (beta_characterization_via_ring_hom ζ g').eval t = 0 := by
  classical
  let w : κ ⊕ Unit → ℕ := Sum.elim 1 0
  let c := fun d => MvPolynomial.weightedHomogeneousComponent w d g
  have co := fun d => MvPolynomial.coeff_weightedHomogeneousComponent (w := w) d g
  have e : g = ∑ d ∈ Finset.range (R + 1), c d := MvPolynomial.ext _ _ fun μ => by
    simp only [MvPolynomial.coeff_sum, c, co, Finset.sum_ite_eq, Finset.mem_range]
    refine (ite_eq_left_iff.2 fun z => by_contra fun q => z (Nat.lt_succ_of_le (le_trans ?_
      ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 (Ne.symm q))).trans h.1)))).symm
    exact Finset.sum_le_sum fun i _ => by cases i <;> simp [w]
  have hg : ∀ d, homogeneous_scaling_property d (c d) := fun d s ζ => by
    rw [(c d).as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ m => ?_
    rw [← MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d g (MvPolynomial.mem_support_iff.1 m)]
    simp [beta_characterization_via_ring_hom, MvPolynomial.aeval_monomial, Finsupp.weight_apply, Finsupp.sum_fintype, w, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, mul_left_comm, mul_assoc]
  obtain ⟨d, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((map_sum (beta_characterization_via_ring_hom h_q) c _).symm.trans_ne (e ▸ n))
  refine ⟨d, Nat.le_of_lt_succ (Finset.mem_range.1 m), c d, ⟨(MvPolynomial.totalDegree_le_of_support_subset fun μ => ?_).trans h.1, fun μ => ?_⟩,
    n, hg d, fun ζ t z => ?_⟩
  · simp +contextual [c, co]
  · rw [co]; split_ifs; exacts [h.2 μ, zero_bounded_tower_exp_and_integral_bounds (predicate_implies_R_at_least_one (h.2 μ))]
  have := congrArg (coeff · d) (eq_zero_of_infinite_isRoot (∑ k ∈ Finset.range (R + 1), monomial k ((beta_characterization_via_ring_hom ζ (c k)).eval t))
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => Eq.trans (by
      conv_rhs => rw [e]
      simp [eval_finset_sum, hg _ s ζ, mul_comm]) (z s q)))
  simpa [coeff_monomial, Finset.mem_range.1 m] using this
theorem mv_poly_height_bound_pow {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} (n : Fintype.card σ ≤ R) (h : analytic_path_structure R P) {e : ℕ} (l : e ≤ R) : analytic_path_structure (nat_poly_bound_growth_bound_predicates^[8] R) (P ^ e) := by
  simpa using product_card_bound_analytic_combinatorics n (s := Finset.range e) (by simpa) fun _ _ => h
def eigenframe_def (R : ℕ) (u : (κ → ℂ) × ℂ) : Prop := ∃ (g : {g : MvPolynomial (κ ⊕ Unit) ℂ // analytic_path_structure R g}) (i j : Fin (R + 1)) (p h : Fin (R + 1) → ℂ),
  (∀ t, (∑ k, p k * t ^ k.1) * ∑ k, h k * t ^ k.1 = MvPolynomial.eval (Sum.elim u.1 fun _ => t) g.1) ∧ u.2 = p i * h j
theorem finite_vanishing_set_of_sigma (ζ : κ → ℂ) : {c | eigenframe_def R (ζ, c)}.Finite := by
  haveI := (bounded_degree_polynomials_finite_valuation_subring_factorization (κ ⊕ Unit) R).to_subtype
  refine (Set.finite_iUnion fun v : {g : MvPolynomial (κ ⊕ Unit) ℂ | analytic_path_structure R g} × Fin (R + 1) × Fin (R + 1) => coeff_product_factorizations_finite (beta_characterization_via_ring_hom ζ v.1) v.2.1 v.2.2).subset
    fun c ⟨g, i, j, p, h, e, q⟩ => Set.mem_iUnion_of_mem (g, i, j) ⟨∑ k, monomial k.1 (p k), ∑ k, monomial k.1 (h k), Polynomial.funext fun t => ?_, ?_⟩
  · simpa [eval_finset_sum, aeval_eval_commutes_valuation_subring_factorization] using e t
  · simpa [coeff_monomial, Fin.val_inj] using q
omit [Fintype κ] in
theorem coeff_product_vanishing_valuation_subring_factorization (k : analytic_path_structure R g) {ζ p h} (n : beta_characterization_via_ring_hom ζ g ≠ 0) (e : p * h = beta_characterization_via_ring_hom ζ g) {i j} (l : i ≤ R) (l' : h.coeff j ≠ 0) : eigenframe_def R (ζ, p.coeff i * h.coeff j) := by
  have d : (beta_characterization_via_ring_hom ζ g).natDegree ≤ R := (MvPolynomial.aeval_natDegree_le (n := 1) _ k.1 _ (Sum.rec (by simp) (by simp))).trans_eq (mul_one R)
  have d1 := Nat.lt_succ_of_le ((natDegree_le_of_dvd ⟨_, e.symm⟩ n).trans d)
  have d2 := Nat.lt_succ_of_le ((natDegree_le_of_dvd (Dvd.intro_left _ e) n).trans d)
  exact ⟨⟨g, k⟩, ⟨i, Nat.lt_succ_of_le l⟩, ⟨j, (le_natDegree_of_ne_zero l').trans_lt d2⟩, fun k => p.coeff k, fun k => h.coeff k, fun t => by
    rw [← aeval_eval_commutes_valuation_subring_factorization, ← e, eval_mul, eval_eq_sum_range' d1, eval_eq_sum_range' d2, Finset.sum_range, Finset.sum_range], rfl⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem complex_invariance_under_sigma_fixes (B : growth_param_conditions R) (n : Fintype.card κ ≤ R) : complex_invariance (A 1 R) (eigenframe_def (κ := κ) R) := by
  classical
  rintro w a w' a' e ⟨g, i, j, k⟩
  refine ⟨g, i, j, (?_ : complex_invariance (A 1 R) fun u : (κ → ℂ) × ℂ => ∃ p h : Fin (R + 1) → ℂ, (∀ t, (∑ k, p k * t ^ k.1) * ∑ k, h k * t ^ k.1 =
    MvPolynomial.eval (Sum.elim u.1 fun _ => t) g.1) ∧ u.2 = p i * h j) w a w' a' e k⟩
  have : sc_reaches_class (iterated_ack_right_bound B) (Fintype.card κ) 0 := ⟨n⟩
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound B) g.2
  exact valuation_bound_implies_coverage B
end fast_growing_bounds_algebraic.M.field_extension_existence
