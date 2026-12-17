module
public import Proofs.germ_derivations_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)

namespace polynomial_height_and_tower_bounds

section Norm
variable {σ τ : Type}

theorem mv_polynomial_l1_norm_support_subset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  refine Finset.sum_subset h fun m _ hm => ?_
  simp [notMem_support_iff.mp hm]

theorem mv_polynomial_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P + Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P + mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  classical
  rw [mv_polynomial_l1_norm_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    mv_polynomial_l1_norm_support_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    mv_polynomial_l1_norm_support_subset Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem mv_polynomial_l1_norm_finset_sum_le {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mv_polynomial_l1_norm_polynomial_l1_norm_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mv_polynomial_l1_norm_polynomial_l1_norm_height]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mv_polynomial_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem mv_polynomial_l1_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mv_polynomial_l1_norm_polynomial_l1_norm_height]
  · simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, support_monomial, hc]

theorem mv_polynomial_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P * Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P * mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun m _ => (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [monomial_mul_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_mul]

theorem max_coeff_prod_le_prod_polynomial_l1_norm_height {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mv_polynomial_l1_norm_polynomial_l1_norm_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, ← monomial_zero', mv_polynomial_l1_norm_monomial]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem max_coeff_pow_le_pow_polynomial_l1_norm_height (P : MvPolynomial σ ℤ) (n : ℕ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P ^ n) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P ^ n := by
  simpa using max_coeff_prod_le_prod_polynomial_l1_norm_height (Finset.range n) fun _ => P

theorem aeval_height_and_degree_bound {π : Type} (q : π → ℤ) {B d : ℕ} (hB : 1 ≤ B) (hq : ∀ k, (q k).natAbs ≤ B)
    (P : MvPolynomial (π ⊕ τ) ℤ) (hP : P.totalDegree ≤ d) :
    (aeval (Sum.elim (fun k => C (q k)) X) P).totalDegree ≤ d ∧
      mv_polynomial_l1_norm_polynomial_l1_norm_height (aeval (Sum.elim (fun k => C (q k)) X) P) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P * B ^ d := by
  classical
  set f : π ⊕ τ → MvPolynomial τ ℤ := Sum.elim (fun k => C (q k)) X with hf
  have h_eq_aeval : ∀ v, (f v).totalDegree ≤ 1 := by
    rintro (k | t)
    · show (C (q k)).totalDegree ≤ 1
      rw [totalDegree_C]
      exact Nat.zero_le 1
    · show (X t : MvPolynomial τ ℤ).totalDegree ≤ 1
      rw [totalDegree_X]
  have h_l1_norm_bound : ∀ v, mv_polynomial_l1_norm_polynomial_l1_norm_height (f v) ≤ B := by
    rintro (k | t)
    · show mv_polynomial_l1_norm_polynomial_l1_norm_height (C (q k)) ≤ B
      rw [← monomial_zero', mv_polynomial_l1_norm_monomial]
      exact hq k
    · show mv_polynomial_l1_norm_polynomial_l1_norm_height (X t : MvPolynomial τ ℤ) ≤ B
      rw [X, mv_polynomial_l1_norm_monomial]
      exact hB
  have log_height_bound : ∀ m ∈ P.support, (aeval f (monomial m (P.coeff m))).totalDegree ≤ d ∧
      mv_polynomial_l1_norm_polynomial_l1_norm_height (aeval f (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs * B ^ d := by
    intro m hm
    have total_coeff_degree : ∑ v ∈ m.support, m v ≤ d := (le_totalDegree hm).trans hP
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans total_coeff_degree)
      refine (totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (m v) (h_eq_aeval v)
    · refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
      rw [← monomial_zero', mv_polynomial_l1_norm_monomial]
      refine Nat.mul_le_mul_left _ ?_
      refine (max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans ?_
      calc ∏ v ∈ m.support, mv_polynomial_l1_norm_polynomial_l1_norm_height (f v ^ m v) ≤ ∏ v ∈ m.support, B ^ m v :=
            Finset.prod_le_prod fun v _ => (max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans (Nat.pow_le_pow_left (h_l1_norm_bound v) _)
        _ = B ^ ∑ v ∈ m.support, m v := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B ^ d := Nat.pow_le_pow_right hB total_coeff_degree
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (log_height_bound m hm).1)
  · refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    rw [mv_polynomial_l1_norm_polynomial_l1_norm_height, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (log_height_bound m hm).2

end Norm

section good_hypothesis
variable {κ ι : Type} (φ : κ → MvPolynomial ι ℤ)

abbrev sigma_support_type := Σ o : κ, (φ o).support

def lifted_polynomial (o : κ) : MvPolynomial (sigma_support_type φ ⊕ ι) ℤ :=
  ∑ m ∈ (φ o).support.attach, X (Sum.inl ⟨o, m⟩) * rename Sum.inr (monomial (m : ι →₀ ℕ) 1)

def bad_prime_set (k : sigma_support_type φ) : ℤ := (φ k.1).coeff k.2

theorem subst_lifted_eq_map (o : κ) :
    subst (fun k => (bad_prime_set φ k : ℚ)) (lifted_polynomial φ o) = map (Int.castRingHom ℚ) (φ o) := by
  conv_rhs => rw [as_sum (φ o), map_sum, ← Finset.sum_attach (φ o).support]
  rw [lifted_polynomial, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : ι →₀ ℕ))]
  simp [bad_prime_set, Finsupp.prod]

theorem C_mul_X0_pow_X1_pow_eq_monomial (k : sigma_support_type φ) (m : ι →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (sigma_support_type φ ⊕ ι) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

theorem height_sum_monomials_le_card {α σ : Type} (t : Finset α) (e : α → σ →₀ ℕ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ j ∈ t, monomial (e j) (1 : ℤ)) ≤ t.card := by
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
  simp [mv_polynomial_l1_norm_monomial]

theorem support_card_le_pow_height [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases frame_derivative_formula : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) frame_derivative_formula
      · simp [Finsupp.notMem_support_iff.mp frame_derivative_formula]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

theorem decompose_degree_and_height_bound (o : κ) {D : ℕ} (hD : (φ o).totalDegree ≤ D) :
    (lifted_polynomial φ o).totalDegree ≤ D + 1 ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height (lifted_polynomial φ o) ≤ (φ o).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : lifted_polynomial φ o = ∑ m ∈ (φ o).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨o, m⟩) 1 + (m : ι →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => C_mul_X0_pow_X1_pow_eq_monomial φ _ _
    rw [h]
    exact (height_sum_monomials_le_card _ _).trans (Finset.card_attach).le

theorem decompose_encodable [Fintype ι] (a D : ℕ) (hι : Fintype.card ι ≤ 2 ^ (a + 2)) (o : κ)
    (hD : (φ o).totalDegree ≤ D) : bounded_height_number_field_structure ((D + 1) * 2 ^ (a + 2)) (lifted_polynomial φ o) := by
  obtain ⟨h1, h2⟩ := decompose_degree_and_height_bound φ o hD
  have hpos : 1 ≤ 2 ^ (a + 2) := Nat.one_le_two_pow
  refine ⟨h1.trans (Nat.le_mul_of_pos_right _ hpos), ?_⟩
  change mv_polynomial_l1_norm_polynomial_l1_norm_height (lifted_polynomial φ o) ≤ _
  calc mv_polynomial_l1_norm_polynomial_l1_norm_height (lifted_polynomial φ o) ≤ (D + 1) ^ Fintype.card ι := h2.trans (support_card_le_pow_height _ hD)
    _ ≤ (D + 1) ^ 2 ^ (a + 2) := Nat.pow_le_pow_right (Nat.succ_pos D) hι
    _ ≤ (2 ^ (D + 1)) ^ 2 ^ (a + 2) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ = 2 ^ ((D + 1) * 2 ^ (a + 2)) := (pow_mul _ _ _).symm

theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {π τ : Type} (q : π → ℤ) (P : MvPolynomial (π ⊕ τ) ℤ) :
    map (Int.castRingHom ℚ) (aeval (Sum.elim (fun k => C (q k)) X) P) = subst (fun k => (q k : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, subst, subst, subst, map_add]
  | mul_X P n hP =>
    rw [map_mul, map_mul, hP]
    simp only [subst, map_mul, aeval_X]
    cases n <;> simp

end good_hypothesis

section Growth

theorem f_h_increasing (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

theorem f_h_monotone {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem iterated_exp_succ_unfold (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

theorem sum_le_tower_two_succ {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [iterated_exp_succ_unfold]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

theorem kappa_multiplicative {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [iterated_exp_succ_unfold]
  exact Nat.mul_le_mul hx hy

theorem pow_bounded_by_double_tower {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

theorem function_growth_bounds (h_growth_axioms : four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (a L : ℕ) :
    (size L + 1) * (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) ≤ size (L + 900 * (a + 1)) := by
  have hD : size L + 1 ≤ 2 ^ 2 ^ (L + 1) := sum_le_tower_two_succ le_rfl Nat.one_le_two_pow
  have hD' : size L + 1 ≤ 2 ^ 2 ^ (L + a + 2) := hD.trans (f_h_monotone (by omega))
  have hA : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 2) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (f_h_monotone (by omega))
  have hg : (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 3) := kappa_multiplicative hD' hA
  have ha : 2 ^ (a + 1) ≤ 2 ^ 2 ^ (L + a + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (f_h_monotone (by omega))
  have hsum : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + a + 4) := sum_le_tower_two_succ ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + a + 4) := (f_h_increasing 2).trans (f_h_monotone (by omega))
  have hbase : 2 ^ (a + 1) + (size L + 1) * 2 ^ (a + 2) + 2 ≤ 2 ^ 2 ^ (L + a + 5) := sum_le_tower_two_succ hsum htwo
  have exp_nilpotent_intertiner : (2 ^ (a + 1) + 11) ^ (2 * 81) ≤ 2 ^ ((a + 5) * 162) := by
    rw [pow_mul (2 : ℕ) (a + 5) 162]
    refine Nat.pow_le_pow_left ?_ _
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    have h : 2 ^ (a + 5) = 16 * 2 ^ (a + 1) := by rw [show a + 5 = (a + 1) + 4 by omega, pow_add]; ring
    omega
  have is_match_at := ((h_growth_axioms _).2.1 81 ((size L + 1) * 2 ^ (a + 2))).trans (pow_bounded_by_double_tower hbase exp_nilpotent_intertiner)
  have size_l_bound : size L + 1 ≤ 2 ^ 2 ^ (L + a + 5 + (a + 5) * 162) := hD.trans (f_h_monotone (by omega))
  exact (kappa_multiplicative size_l_bound is_match_at).trans (f_h_monotone (by omega))

end Growth

end polynomial_height_and_tower_bounds

open polynomial_height_and_tower_bounds in
theorem iterates_imply_main_conclusion_height_bound_roth_theorem_2 : polynomial_height_and_tower_bounds := by
  classical
  intro h_growth_axioms h_conjugation a X L K ι _ _ _ T ρ h x hι h_a_le_l hX hρ hh jacobian_nondegenerate
  have hcast : ∀ {σ : Type} (P : MvPolynomial σ ℤ) (y : σ → K), aeval y (map (Int.castRingHom ℚ) P) = aeval y P := by
    intro σ P y
    rw [← algebraMap_int_eq, aeval_map_algebraMap]
  let φ : Option ι → MvPolynomial ι ℤ := fun o => o.elim h ρ
  have total_coeff_degree : ∀ o, (φ o).totalDegree ≤ size L := by
    rintro (_ | i)
    · exact hh.1
    · exact (hρ i).1
  have hnorm : ∀ o, mv_polynomial_l1_norm_polynomial_l1_norm_height (φ o) ≤ X ^ size L := by
    rintro (_ | i)
    · exact hh.2
    · exact (hρ i).2
  have hb := fun o => decompose_encodable φ a (size L) hι o (total_coeff_degree o)
  have h_jacobian : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst (fun k => (bad_prime_set φ k : ℚ)) (lifted_polynomial φ (some i))) x := by
    simp only [subst_lifted_eq_map]
    refine ⟨fun i hi => ?_, fun v frame_derivative_formula hrel => jacobian_nondegenerate.2 v frame_derivative_formula fun i hi => ?_⟩
    · rw [hcast]
      exact jacobian_nondegenerate.1 i hi
    · have := hrel i hi
      simpa [φ, pderiv_map, hcast] using this
  have hcard : Fintype.card ι ≤ 2 * 2 ^ (a + 1) := by
    rw [← pow_succ']
    exact hι
  obtain ⟨P, hPb, hP0, hPz⟩ := h_conjugation (2 ^ (a + 1)) ((size L + 1) * 2 ^ (a + 2)) ℚ K (sigma_support_type φ) ι
    (fun k => (bad_prime_set φ k : ℚ)) T (fun i => lifted_polynomial φ (some i)) (lifted_polynomial φ none) x hcard (fun i => hb (some i))
    (hb none) h_jacobian
  set N := (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (a + 1)))^[81] ((size L + 1) * 2 ^ (a + 2)) with hN
  have is_unit_preserved_under_ring_map := ring_hom_commutes_with_aeval_adic_valuation_main_theorems (bad_prime_set φ) P
  have hB : ∀ k, (bad_prime_set φ k).natAbs ≤ X ^ size L := fun k =>
    (Finset.single_le_sum (f := fun m => ((φ k.1).coeff m).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
      (hnorm k.1)
  have hX1 : 1 ≤ X ^ size L := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hq_exists, h_intro_59⟩ := aeval_height_and_degree_bound (bad_prime_set φ) hX1 hB P hPb.1
  have h_eventually_le_log := function_growth_bounds h_growth_axioms a L
  rw [← hN] at h_eventually_le_log
  refine ⟨aeval (Sum.elim (fun k => C (bad_prime_set φ k)) MvPolynomial.X) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h_log_height_nonneg_2
    apply hP0
    rw [← is_unit_preserved_under_ring_map, h_log_height_nonneg_2, map_zero]
  · exact hq_exists.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h_eventually_le_log)
  · calc _ ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P * (X ^ size L) ^ N := h_intro_59
      _ ≤ 2 ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ hPb.2
      _ ≤ X ^ N * (X ^ size L) ^ N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
      _ = X ^ ((size L + 1) * N) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ X ^ size (L + 900 * (a + 1)) := Nat.pow_le_pow_right (by omega) h_eventually_le_log
  · have hh' : aeval x (subst (fun k => (bad_prime_set φ k : ℚ)) (lifted_polynomial φ none)) = aeval x h := by
      rw [subst_lifted_eq_map]
      exact hcast _ _
    rw [hh', ← is_unit_preserved_under_ring_map, hcast] at hPz
    exact hPz

end bounded_height_framework.V.height_bound_roth_theorem
