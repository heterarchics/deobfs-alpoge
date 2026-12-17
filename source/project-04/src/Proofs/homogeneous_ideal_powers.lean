import Proofs.injective_polynomial_tuple
import Proofs.homogeneous_polynomial_grading
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.X
open MvPolynomial Module Finset
noncomputable section
variable {K : Type} [Field K] {N s : ℕ}

abbrev finsupp_degree_m (σ : Type) [Fintype σ] [DecidableEq σ] (m : ℕ) : Type := {α : σ →₀ ℕ // α ∈ finsuppAntidiag univ m}
theorem finsupp_degree_m.max_fiber_cardinality {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {α : σ →₀ ℕ} : α ∈ finsuppAntidiag univ m ↔ α.degree = m := by
  simp [Finsupp.degree_eq_sum]
theorem homogeneous_poly_sum_over_monomials_homogeneous_ideal_membership_4 {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] {m : ℕ} {G : MvPolynomial σ R} (h : G.IsHomogeneous m) :
    G = ∑ α : finsupp_degree_m σ m, monomial α.1 (G.coeff α.1) := by
  rw [sum_coe_sort _ fun α => monomial α (G.coeff α)]
  refine G.as_sum.trans (sum_subset (fun α hα => finsupp_degree_m.max_fiber_cardinality.2 (by_contra fun c => mem_support_iff.1 hα (h.coeff_eq_zero c)))
    fun α _ hα => by rw [notMem_support_iff.1 hα, map_zero])
theorem card_finsupp_degree_m (n m : ℕ) : Fintype.card (finsupp_degree_m (Fin (n + 1)) m) = (m + n).choose n := by
  rw [Fintype.card_coe, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin,
    show n + 1 + m - 1 = m + n by omega, Nat.choose_symm_add]
theorem choose_mul_pow_bound (n a s : ℕ) (hs : 1 ≤ s) : (s * a + n).choose n ≤ s ^ n * (a + n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine Nat.le_of_mul_le_mul_right ?_ n.succ_pos
    rw [← add_assoc, ← add_assoc, mul_assoc, ← Nat.add_one_mul_choose_eq, ← Nat.add_one_mul_choose_eq, pow_succ']
    exact (Nat.mul_le_mul (by nlinarith : _ ≤ s * (a + n + 1)) ih).trans_eq (by ring)

def reduction_maps_element_into_image (N s : ℕ) : ℕ := (N + 1) * (s * ((N + 1) * s ^ N))

theorem power_in_ideal_span_homogeneous_ideal_membership_4 {k : Type} [Field k] [IsAlgClosed k] (f : E291425.injective_polynomial_tuple k N) (i : Fin (N + 1)) :
    (X i ^ f.d) ^ ((N + 1) * f.d ^ N) ∈ Ideal.span (Set.range f.F) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a = (N + 1) * f.d ^ N := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (N + 2) → E291425.mv_poly_8_vars k N, Y = Fin.cons (X i ^ f.d) f.F := ⟨_, rfl⟩
  have parameter_y_at_least_one : ∀ j, (Y j).IsHomogeneous f.d := hY ▸ Fin.cases (isHomogeneous_X_pow i _) f.hom
  obtain ⟨c, c1, c0⟩ : ∃ c : finsupp_degree_m (Fin (N + 2)) a → k,
      (Matrix.of fun (β : finsupp_degree_m (Fin (N + 1)) (f.d * a)) (α : finsupp_degree_m (Fin (N + 2)) a) =>
        (aeval Y (monomial α.1 (1 : k))).coeff β.1).mulVecLin c = 0 ∧ c ≠ 0 :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, card_finsupp_degree_m, card_finsupp_degree_m]
      refine (choose_mul_pow_bound N a _ f.d_pos).trans_lt (Nat.lt_of_mul_lt_mul_right (a := N + 1) ?_)
      rw [← add_assoc, ← Nat.add_one_mul_choose_eq, mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right (by rw [ha, mul_comm]; omega) (Nat.choose_pos (by omega))))
  obtain ⟨P, hP⟩ : ∃ P : E291425.mv_poly_8_vars k (N + 1), P = ∑ α : finsupp_degree_m (Fin (N + 2)) a, monomial α.1 (c α) := ⟨_, rfl⟩
  have p1 : P.IsHomogeneous a := hP ▸ .sum _ _ _ fun α _ => isHomogeneous_monomial _ (finsupp_degree_m.max_fiber_cardinality.1 α.2)
  have p0 : P ≠ 0 := fun e => c0 (funext fun α => by
    simpa [hP, coeff_sum, coeff_monomial, Subtype.val_inj] using congrArg (·.coeff α.1) e)
  have p2 : aeval Y P = 0 := by
    rw [homogeneous_poly_sum_over_monomials_homogeneous_ideal_membership_4 (p1.aeval Y parameter_y_at_least_one)]
    refine sum_eq_zero fun β _ => monomial_eq_zero.2 (.trans ?_ (congrFun c1 β))
    simp only [hP, map_sum, coeff_sum, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact sum_congr rfl fun α _ => by rw [← mul_one (c α), ← C_mul_monomial, map_mul, algHom_C, algebraMap_eq, coeff_C_mul]; ring
  have ev : ∀ Q : E291425.mv_poly_8_vars k (N + 1), (finSuccEquiv k (N + 1) Q).eval₂ f.pull.toRingHom (X i ^ f.d) = aeval Y Q := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [finSuccEquiv_apply]
    | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
    | mul_X p j hp =>
      rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, aeval_X, hY]
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ, E291425.injective_polynomial_tuple.pull]
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ : ∃ Q : Polynomial (E291425.mv_poly_8_vars k N), Q.Monic ∧ Q.eval₂ f.pull.toRingHom (X i ^ f.d) = 0 ∧
      Q ∣ finSuccEquiv k (N + 1) P := by
    have key : ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] (φ : A →+* B),
        Function.Injective φ → ∀ x, φ.IsIntegralElem x → ∀ p : Polynomial A, p.eval₂ φ x = 0 →
        ∃ Q : Polynomial A, Q.Monic ∧ Q.eval₂ φ x = 0 ∧ Q ∣ p := fun A B _ _ _ _ _ φ h x hx p hp => by
      letI := φ.toAlgebra
      haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).2 h
      exact ⟨minpoly A x, minpoly.monic hx, minpoly.aeval A x, minpoly.isIntegrallyClosed_dvd hx hp⟩
    exact key _ _ _ f.pull_map_injective _ (f.pull_is_integral _) _ ((ev P).trans p2)
  obtain ⟨R, hR⟩ := ev_negation_identity
  have hd : Q.map constantCoeff = Polynomial.X ^ Q.natDegree ∧ Q.natDegree ≤ a := by
    obtain ⟨Q, rfl⟩ := (finSuccEquiv k (N + 1)).surjective Q
    have d : Q ∣ P := (map_dvd_iff (finSuccEquiv k (N + 1))).1 ⟨R, hR⟩
    obtain ⟨f1, f2⟩ := E291425.witt_vector_height_bounds.is_nonzero_homogeneous_intro p1 p0
    have parametric_hypotheses_imply_cardinality_bound := (f1.val_aeval_dvd d).2
    have pair_four_eq_and : ∀ j, constantCoeff ((finSuccEquiv k (N + 1) Q).coeff j) ≠ 0 → j = Q.totalDegree := fun j hj => by
      rw [constantCoeff_eq, finSuccEquiv_coeff_coeff] at hj
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_succ] using not_not.1 (mt parametric_hypotheses_imply_cardinality_bound.coeff_eq_zero hj)
    have pair_five_eq_ex := pair_four_eq_and _ (by rw [q_bracket_bound.coeff_natDegree, map_one]; exact one_ne_zero)
    refine ⟨Polynomial.ext fun j => ?_, pair_five_eq_ex.trans_le (f2 ▸ totalDegree_le_of_dvd_of_isDomain d p0)⟩
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    split_ifs with e
    · rw [e, q_bracket_bound.coeff_natDegree, map_one]
    · exact not_not.1 fun c => e ((pair_four_eq_and j c).trans pair_five_eq_ex.symm)
  refine ha ▸ Ideal.pow_mem_of_pow_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 ?_) hd.2
  have e := congrArg (Ideal.Quotient.mk (Ideal.span (Set.range f.F))) pm_identity
  rw [Polynomial.hom_eval₂, show (Ideal.Quotient.mk (Ideal.span (Set.range f.F))).comp f.pull.toRingHom =
      (algebraMap k _).comp constantCoeff from ringHom_ext (fun a => by simp; rfl) fun j => by
        simpa [E291425.injective_polynomial_tuple.pull] using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩),
    ← Polynomial.eval₂_map, hd.1, Polynomial.eval₂_X_pow] at e
  simpa using e

theorem graded_algebra_pow (Φ : injective_polynomial_tuple K N s) (hs : 1 ≤ s) (i : Fin (N + 1)) :
    X i ^ (s * ((N + 1) * s ^ N)) ∈ Ideal.span (Set.range Φ.F) := by
  classical
  obtain ⟨A, hA⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (power_in_ideal_span_homogeneous_ideal_membership_4
    ⟨fun j => map (algebraMap K (AlgebraicClosure K)) (Φ.F j), s, hs, fun j => (Φ.hom j).map _,
      fun y h => Φ.lie_module_property y fun j => (eval_map _ _ _).symm.trans (h j)⟩ i)
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K (AlgebraicClosure K)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K _).injective)
  have ex : ∀ p : birational_change (AlgebraicClosure K) N, ∃ q : birational_change K N, ∀ α, q.coeff α = π (p.coeff α) := fun p =>
    ⟨∑ β ∈ p.support, monomial β (π (p.coeff β)), fun α => by
      by_cases h : p.coeff α = 0 <;> simp [coeff_sum, coeff_monomial, h]⟩
  choose B hB using fun j => ex (A j)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨B, MvPolynomial.ext _ _ fun α => ?_⟩
  have e := congrArg (fun p => π (p.coeff α)) hA
  simp only [smul_eq_mul, coeff_sum, coeff_mul, coeff_map, map_sum, mul_comm _ (algebraMap _ _ _), ← Algebra.smul_def,
    map_smul, ← hB, ← pow_mul, coeff_X_pow, apply_ite π, map_zero] at e
  simp only [smul_eq_mul, coeff_sum, coeff_mul, coeff_X_pow, mul_comm ((B _).coeff _), e]
  rw [show π 1 = 1 by simpa using LinearMap.congr_fun hπ 1]

theorem homogeneous_decomposition_in_ideal_homogeneous_ideal_membership_4 (Φ : injective_polynomial_tuple K N s) (hs : 1 ≤ s) {t : ℕ} (ht : reduction_maps_element_into_image N s ≤ t + s) {G : birational_change K N} (hG : G.IsHomogeneous (t + s)) :
    ∃ A : Fin (N + 1) → birational_change K N, (∀ i, (A i).IsHomogeneous t) ∧ G = ∑ i, A i * Φ.F i := by
  classical
  obtain ⟨A, hA⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (show G ∈ Ideal.span (Set.range Φ.F) by
    rw [homogeneous_poly_sum_over_monomials_homogeneous_ideal_membership_4 hG]
    refine sum_mem fun α _ => ?_
    obtain ⟨i, -, hi⟩ := exists_le_of_sum_le (f := fun _ => s * ((N + 1) * s ^ N)) (g := α.1) univ_nonempty (by
      rw [← Finsupp.degree_eq_sum, finsupp_degree_m.max_fiber_cardinality.1 α.2]; simpa [reduction_maps_element_into_image] using ht)
    rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi), monomial_add_single]
    exact Ideal.mul_mem_left _ _ (graded_algebra_pow Φ hs i))
  refine ⟨fun i => homogeneousComponent t (A i), fun i => homogeneousComponent_isHomogeneous _ _, MvPolynomial.ext _ _ fun α => ?_⟩
  by_cases h : α.degree = t + s
  · simp only [← hA, smul_eq_mul, coeff_sum, coeff_mul, coeff_homogeneousComponent]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p hp => ?_
    split_ifs with e
    · rfl
    · rw [(Φ.hom i).coeff_eq_zero fun c => e (by rw [← mem_antidiagonal.1 hp, map_add, c] at h; omega), mul_zero, mul_zero]
  · rw [hG.coeff_eq_zero h, (IsHomogeneous.sum _ _ _ fun i _ =>
      (homogeneousComponent_isHomogeneous t (A i)).mul (Φ.hom i)).coeff_eq_zero h]

def gen (Φ : injective_polynomial_tuple K N s) (a b : ℕ) (p : finsupp_degree_m (Fin (N + 1)) a × finsupp_degree_m (Fin (N + 1)) b) : birational_change K N :=
  aeval Φ.F (monomial p.1.1 (1 : K)) * monomial p.2.1 1

theorem span_gen_equals_homogeneous_submodule (Φ : injective_polynomial_tuple K N s) (hs : 1 ≤ s) (a : ℕ) {b : ℕ} (hb : a = 0 ∨ reduction_maps_element_into_image N s ≤ b) :
    Submodule.span K (Set.range (gen Φ a b)) = homogeneousSubmodule _ K (s * a + b) := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨p, rfl⟩
    exact ((isHomogeneous_monomial _ (finsupp_degree_m.max_fiber_cardinality.1 p.1.2)).aeval _ Φ.hom).mul (isHomogeneous_monomial _ (finsupp_degree_m.max_fiber_cardinality.1 p.2.2))
  induction a with
  | zero =>
    intro G hG
    rw [homogeneous_poly_sum_over_monomials_homogeneous_ideal_membership_4 (m := b) (G := G) (by simpa using hG)]
    refine sum_mem fun β _ => ?_
    convert Submodule.smul_mem _ (G.coeff β.1) (Submodule.subset_span (R := K)
      (Set.mem_range_self (f := gen Φ 0 b) (⟨0, by simp⟩, β))) using 1
    simp [gen, smul_monomial]
  | succ a ih =>
    intro G hG
    obtain ⟨A, h1, rfl⟩ := homogeneous_decomposition_in_ideal_homogeneous_ideal_membership_4 Φ hs (t := s * a + b) (G := G) (by omega) (by rwa [add_right_comm])
    refine sum_mem fun i _ => (Submodule.span_le.2 ?_ : _ ≤ Submodule.comap (LinearMap.mulRight K (Φ.F i))
      (Submodule.span K (Set.range (gen Φ (a + 1) b)))) (ih (by omega) (h1 i))
    rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨(⟨p.1.1 + Finsupp.single i 1, finsupp_degree_m.max_fiber_cardinality.2 (by simp [finsupp_degree_m.max_fiber_cardinality.1 p.1.2])⟩, p.2), ?_⟩
    simp only [gen, monomial_add_single, map_mul, pow_one, aeval_X, LinearMap.mulRight_apply]
    ring

end
end height_chain_conjectures.X
