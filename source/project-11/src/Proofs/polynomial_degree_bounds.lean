import Proofs.witt_vector_approximation_4
import Proofs.common_kernel_bound
import Proofs.scaled_space_membership
import Proofs.weighted_sum_generating_fn

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open Fintype (card)

section Degrees
variable {σ τ K : Type} [Field K]

private lemma total_degree_mul_bound_witt_vector_valuation_filtration_3 {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))

private lemma total_degree_pow_bound_witt_vector_valuation_filtration_3 {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact total_degree_mul_bound_witt_vector_valuation_filtration_3 ih hP c

private lemma total_degree_finset_prod_bound_witt_vector_valuation_filtration_3 {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact total_degree_mul_bound_witt_vector_valuation_filtration_3 (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c

end Degrees

private lemma pderiv_total_degree_le_coeff_nat_abs_norm {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma map_totalDegree_le_witt_vector_valuation_filtration_3 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma det_totalDegree_bound {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have H_product_rule : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma weight_pow_mul {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : mv_polynomial_weight_bounded w N P) (k : ℕ) : mv_polynomial_weight_bounded w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using mv_polynomial_weight_bounded.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

section Spaces
variable (K : Type) [Field K]

private def bounded_degree_submodule_witt_vector_valuation_filtration_3 (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun k : Fin n → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) (1 : K))

private lemma bounded_degree_submodule_finrank_bound (n d : ℕ) : Module.finrank K (bounded_degree_submodule_witt_vector_valuation_filtration_3 K n d) ≤ (d + 1) ^ n :=
  (finrank_range_le_card (R := K) _).trans (by simp)

private lemma bounded_degree_submodule_finite (n d : ℕ) : Module.Finite K (bounded_degree_submodule_witt_vector_valuation_filtration_3 K n d) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

private lemma support_bounded_implies_in_submodule {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (h : ∀ c ∈ P.support, ∀ i, c i ≤ d) :
    P ∈ bounded_degree_submodule_witt_vector_valuation_filtration_3 K n d := by
  classical
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have h_nat_degree_bound : monomial c (P.coeff c) = P.coeff c • monomial c (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_nat_degree_bound]
  refine Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => ⟨c i, Nat.lt_succ_of_le (h c hc i)⟩, ?_⟩)
  ext i
  simp

private lemma total_degree_support_bound_witt_vector_valuation_filtration_3 {n d : ℕ} {P : MvPolynomial (Fin n) K} (h : P.totalDegree ≤ d) :
    ∀ c ∈ P.support, ∀ i, c i ≤ d := by
  intro c hc i
  refine le_trans ?_ ((le_totalDegree hc).trans h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private def def_witt_vector_approximation_2_2 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ) :
    (T × (Fin n → Fin (d + 1)) → K) →ₗ[K] number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m :=
  Fintype.linearCombination K fun x =>
    monomial x.1.1 (monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K))

variable {K}

private lemma evaluation_map_coeff_formula {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (def_witt_vector_approximation_2_2 K T d u).coeff b = ∑ x : T × (Fin n → Fin (d + 1)), if x.1.1 = b then
      u x • monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K) else 0 := by
  classical
  simp only [def_witt_vector_approximation_2_2, Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

private lemma evaluation_map_support_restriction {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (def_witt_vector_approximation_2_2 K T d u).coeff b ∈ restrictSupport K {a | ∀ i, a i ≤ d} := by
  classical
  rw [evaluation_map_coeff_formula]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ((mem_restrictSupport_iff K).2 fun c hc => ?_)
    have hc' := Finset.mem_singleton.1 (support_monomial_subset hc)
    subst hc'
    intro i
    simpa using Nat.lt_succ_iff.1 (x.2 i).isLt
  · exact zero_mem _

private lemma evaluation_map_support_in_T {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) {b : Fin n × Fin m →₀ ℕ}
    (hb : b ∈ (def_witt_vector_approximation_2_2 K T d u).support) : b ∈ T := by
  classical
  by_contra hT
  refine (mem_support_iff.1 hb) ?_
  rw [evaluation_map_coeff_formula]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · exact absurd (h ▸ x.1.2) hT
  · rfl

private lemma def_injective {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    {u : T × (Fin n → Fin (d + 1)) → K} (hu : u ≠ 0) : def_witt_vector_approximation_2_2 K T d u ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hu
  intro h
  have h1 := congrArg (fun q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m =>
    (q.coeff x₀.1.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (x₀.2 i : ℕ))) h
  simp only [evaluation_map_coeff_formula, mvpoly_zero_coeff_valuation_weight_filtration, coeff_sum] at h1
  rw [Finset.sum_eq_single x₀] at h1
  · simp only [↓reduceIte, coeff_smul, coeff_monomial, smul_eq_mul, mul_one] at h1
    exact hx₀ h1
  · intro x _ hx
    split_ifs with hb
    · rw [coeff_smul, coeff_monomial]
      split_ifs with hk
      · exfalso
        apply hx
        have h2 : ∀ i, (x.2 i : ℕ) = x₀.2 i := fun i => by
          simpa using congrArg (fun f : Fin n →₀ ℕ => f i) hk
        exact Prod.ext (Subtype.ext hb) (funext fun i => Fin.ext (h2 i))
      · simp
    · simp
  · simp

end Spaces

private lemma weight_bound_by_column_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ m * ∑ i, Finsupp.weight (number_field_height_closure.modified_weight p i)
        b := by
  simp only [substitution_coefficient_estimates.weight_eq_sum_2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  have hsum : ∑ i : Fin n, m * (b v * number_field_height_closure.modified_weight p i v) = m * (b v * p ^ ((v.2 : ℕ) +
      1)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp [number_field_height_closure.modified_weight]
  rw [hsum, number_field_height_closure.secondary_exponent]
  have boolean_component_weight : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  calc b v * (((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        = ((v.2 : ℕ) + 1) * (b v * p ^ ((v.2 : ℕ) + 1)) := by ring
    _ ≤ m * (b v * p ^ ((v.2 : ℕ) + 1)) := Nat.mul_le_mul_right _ boolean_component_weight

private lemma weight_as_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (number_field_height_closure.secondary_exponent p) b = ∑ v ∈ b.support, b v * number_field_height_closure.secondary_exponent p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def def_witt_vector_approximation_2_3 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀
        ℕ) :
    number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (number_field_height_closure.modified_weight p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (number_field_height_closure.secondary_exponent p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma def_decomposition (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n ×
        Fin m →₀ ℕ))
    (q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    weighted_sum_operator p K D w Δ η q = ∑ b ∈ T, q.coeff b • def_witt_vector_approximation_2_3 p K D w Δ η b := by
  unfold weighted_sum_operator
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [def_witt_vector_approximation_2_3, smul_eq_C_mul, map_mul, mul_assoc]

private lemma arithmetic_inequality_witt_vector_valuation_filtration_3 {n g m D A P : ℕ} (hn : 0 < n) (hg : n ≤ g) (hm : 0 < m) (hD : 0 < D) :
    n * P + (n * (D * P) + 2 * (g * m * D * P) * (n * A) +
      4 * (n + 1) * (A + 1) * (g * m * D * P)) <
      7 * (g + 1) * (A + 1) * (g * m * D) * (P + 1) := by
  have implies_sum_bounds : n ≤ g * m * D := by
    calc n = n * 1 * 1 := by ring
      _ ≤ g * m * D := Nat.mul_le_mul (Nat.mul_le_mul hg hm) hD
  have inv_decomp_hypotheses : n * D ≤ g * m * D := Nat.mul_le_mul_right _ (by nlinarith)
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have etale_lifting_3 : 2 ≤ (g + 1) * (A + 1) := by nlinarith
  have e1 : n * P ≤ g * m * D * P := Nat.mul_le_mul_right _ implies_sum_bounds
  have e2 : n * (D * P) ≤ g * m * D * P := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ inv_decomp_hypotheses
  have eval_rename_sum_inr_eq_aeval_map : 2 * (g * m * D * P) * (n * A) ≤ 2 * (g * m * D * P) * ((g + 1) * (A + 1)) :=
    Nat.mul_le_mul_left _ hB
  have bounded_rational_projection_from_linear_map : 4 * (n + 1) * (A + 1) * (g * m * D * P) ≤ 4 * (g + 1) * (A + 1) * (g * m * D * P) := by
    gcongr
  have bounded_height_and_index_main_implication : 2 * (g * m * D * P) ≤ (g + 1) * (A + 1) * (g * m * D * P) := Nat.mul_le_mul_right _ etale_lifting_3
  have nonzero_weight_existence_main_implication_chains_2 : 0 < (g + 1) * (A + 1) * (g * m * D) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by omega) hm) hD)
  nlinarith

private lemma numerical_bound_hypothesis_number_field_approximation_and_witt_vectors_3 : numerical_bound_hypothesis_number_field_approximation_and_witt_vectors_2 := by
  intro g δ l y n hn hy
  have h2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => Nat.lt_two_pow_self
  have a3 : l + 10 * g + 10 ≤ 2 ^ l * 2 ^ (4 * g + 4) := by
    have product_le_exponential : 10 * g + 10 ≤ 2 ^ (4 * g + 4) := by
      calc 10 * g + 10 ≤ (4 * g + 1) * 2 ^ 4 := by omega
        _ ≤ 2 ^ (4 * g) * 2 ^ 4 := Nat.mul_le_mul_right _ (h2 _)
        _ = 2 ^ (4 * g + 4) := (pow_add _ _ _).symm
    calc l + 10 * g + 10 ≤ (l + 1) * (10 * g + 10) := by nlinarith
      _ ≤ 2 ^ l * 2 ^ (4 * g + 4) := Nat.mul_le_mul (h2 l) product_le_exponential
  have hF : 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      2 ^ (2 * l + δ + 6 * g + 8) := by
    have a1 : g + 1 ≤ 2 ^ g := h2 g
    have a2 : 2 ^ δ + 1 ≤ 2 ^ (δ + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := δ)
      omega
    calc 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        2 ^ 3 * 2 ^ g * 2 ^ (δ + 1) * (2 ^ g * 2 ^ l * (2 ^ l * 2 ^ (4 * g + 4))) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ (2 * l + δ + 6 * g + 8) := by ring
  have hn2 : n ≤ 2 ^ n := (Nat.le_succ n).trans (h2 n)
  have exp_nilpotent_intertiner : 6 + n + (2 * l + δ + 6 * g + 8) * n ≤ 2 ^ y := by
    have := Nat.mul_le_mul_left (2 * l + δ + 6 * g + 8) hn
    nlinarith
  calc 64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤
      2 ^ 6 * 2 ^ n * (2 ^ (2 * l + δ + 6 * g + 8)) ^ n := by
        gcongr
        norm_num
    _ = 2 ^ (6 + n + (2 * l + δ + 6 * g + 8) * n) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner

private lemma coeff_total_degree_bound_witt_vector_approximation_2 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n)
        K) n m)
    (q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤
        d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * number_field_height_closure.secondary_exponent p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((weighted_sum_operator p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [def_decomposition p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [def_witt_vector_approximation_2_3, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (total_degree_finset_prod_bound_witt_vector_valuation_filtration_3 _ _ (fun v => b v * (B * number_field_height_closure.secondary_exponent p v))
      (fun v _ c' => total_degree_pow_bound_witt_vector_valuation_filtration_3 (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * number_field_height_closure.secondary_exponent p v) = B * Finsupp.weight
          (number_field_height_closure.secondary_exponent p) b := by
          rw [weight_as_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma weight_bound_of_evaluation (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n)
        K) n m)
    (q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n m) (hη : ∀ v, mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent
        p) (number_field_height_closure.secondary_exponent p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ N) :
    mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) N (weighted_sum_operator p K D w Δ η q) := by
  unfold weighted_sum_operator
  refine mv_polynomial_weight_bounded.finsum_x fun b hb => ?_
  refine ((mv_polynomial_weight_bounded.C 0 _).mul (mv_polynomial_weight_bounded.finset_prod_x fun v _ => weight_pow_mul (hη v) (b v))).mono ?_
  rw [zero_add, ← weight_as_sum]
  exact hwt b hb

private lemma main_existence_with_coefficient_vanishing (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (hCS : witt_vector_frobenius_compatibility p K)
    (h_analyticity : counting_inequality_witt_vector_approximation_2) (n l y g A : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin (2 ^ l) → number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n (2 ^ l))
    (hη : ∀ v, mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) (number_field_height_closure.secondary_exponent p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (n + 1) * (A + 1) * number_field_height_closure.secondary_exponent p v)
    (hΔ : Δ.totalDegree ≤ n * A) (hn : 0 < n) (hg : n ≤ g) (hp : 2 * 2 ^ l ≤ p)
    (sieve_card_bound : 64 * n * (7 * (g + 1) * (A + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y) :
    ∃ q : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n (2 ^ l), q ≠ 0 ∧
      (∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n (2 ^ l)) ∧
      (∀ b ∈ q.support, ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + 10 * n + 10) * p ^
          2 ^ l) ∧
      mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q ∧
      (∀ (e' : Fin n → ℤ) i₀, mv_polynomial_weight_bounded (number_field_height_closure.modified_weight p i₀) ((l + 10 * n + 10 + ∑ i, (e'
          i).natAbs) * p ^ 2 ^ l)
        (number_field_height_closure.frobenius_lift_algebra_endomorphism p _ (2 ^ l) e' i₀ q)) ∧
      ∀ b, (∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          →
        (weighted_sum_operator p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) Δ η
          q).coeff b = 0 := by
  classical
  obtain ⟨w₀, hw⟩ := h_analyticity p n l y _ hn hp sieve_card_bound
  set P := p ^ 2 ^ l with hP
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set c := l + 10 * n + 10 with hc
  set T := 7 * (g + 1) * (A + 1) * W * (P + 1) with hT
  have hP0 : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have hm0 : 0 < 2 ^ l := by positivity
  have h_w_nonneg : 0 < W := Nat.mul_pos (Nat.mul_pos (by omega) hm0) (by omega)
  have valuation_subring_integral_2 : 0 < T := Nat.mul_pos (Nat.mul_pos (by positivity) h_w_nonneg) (by omega)
  let G : Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := (substitution_coefficient_estimates.weight_bounded_set_finite_substitution_coefficient_estimates (p := p) n (2 ^
      l) w₀).toFinset
  have hG : ∀ b, b ∈ G ↔ Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ :=
      fun b => Set.Finite.mem_toFinset _
  have h_forall_q_2 : ∀ (Q : (Fin n × Fin (2 ^ l) →₀ ℕ) → Prop) [DecidablePred Q],
      (∀ b, Q b → Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀) → {b | Q b}.ncard = (G.filter
          Q).card := by
    intro Q _ hQ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hG]
    exact ⟨fun h => ⟨hQ b h, h⟩, fun h => h.2⟩
  let Typ := G.filter
      fun b => Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧ ∀ i,
          Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ c * P
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀
  let kth_power_subalgebra_galois_action : (Fin n → ℤ) × Fin n → Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := fun block_index_injection => G.filter fun b =>
    Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧ (c + ∑ i, (block_index_injection.1 i).natAbs) * P < Finsupp.weight
        (number_field_height_closure.modified_weight p block_index_injection.2) b
  let doubled_fin := (box ×ˢ (Finset.univ : Finset (Fin n))).sigma kth_power_subalgebra_galois_action
  let index_type_sum_torus_fourier_theta_series := G.filter fun b => Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧
    ∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * P < l * P
  have height_product_bound_height_invariance_and_dependence : ∀ (e : Fin n → ℤ) (i₀ : Fin n) (b : Fin n × Fin (2 ^ l) →₀ ℕ),
      Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ →
      (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (number_field_height_closure.modified_weight p i₀) b → e ∈ box := by
    intro e i₀ b hb hlt
    have h1 : Finsupp.weight (number_field_height_closure.modified_weight p i₀) b ≤ w₀ :=
        (substitution_coefficient_estimates.weight_monotone_in_weights (substitution_coefficient_estimates.weight_i_le_weight_total p i₀) b).trans hb
    have h2 : ∑ i, (e i).natAbs ≤ (c + ∑ i, (e i).natAbs) * P :=
      (Nat.le_mul_of_pos_right _ hP0).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h3 : (e i).natAbs ≤ w₀ :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((e j).natAbs)) (Finset.mem_univ i)).trans
        (by omega)
    rcases Int.natAbs_eq (e i) with h4 | h4 <;> constructor <;> omega
  have h_minkowski_growth : (∑ᶠ (e : Fin n → ℤ) (i₀ : Fin n),
      {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧
        (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (number_field_height_closure.modified_weight p i₀) b}.ncard) =
            doubled_fin.card := by
    rw [Finset.card_sigma]
    simp_rw [finsum_eq_sum_of_fintype]
    rw [finsum_eq_sum_of_support_subset _ (s := box) ?_, Finset.sum_product]
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i₀ _ => h_forall_q_2 _ fun b h => h.1
    · intro e he
      obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 he)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hi
      exact Finset.mem_coe.2 (height_product_bound_height_invariance_and_dependence e i₀ b hb.1 hb.2)
  have h_finsupp_set : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ c * P}.ncard = Typ.card := h_forall_q_2 _
          fun b h => h.1
  have I_cubed_eq_neg_I : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * P < l * P}.ncard = index_type_sum_torus_fourier_theta_series.card :=
    h_forall_q_2 _ fun b h => h.1
  rw [h_minkowski_growth, h_finsupp_set, I_cubed_eq_neg_I] at hw
  let eval_linear_map := def_witt_vector_approximation_2_2 K Typ P
  have hQs : ∀ u b, b ∈ (eval_linear_map u).support → b ∈ Typ :=
    fun u b hb => evaluation_map_support_in_T Typ P u hb
  have one_minus_eps_commutes_with_ad : ∀ u b, (eval_linear_map u).coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K n (2 ^ l) :=
    fun u b => evaluation_map_support_restriction Typ P u b
  have h_aeval_bound : ∀ u b, ((eval_linear_map u).coeff b).totalDegree ≤ n * P := by
    intro u b
    have hmem := (mem_restrictSupport_iff K).1 (one_minus_eps_commutes_with_ad u b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => P) fun i _ => hmem ha i).trans (by simp)
  have weight_bound : ∀ b ∈ Typ, Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ W * P := by
    intro b hb
    have h := (Finset.mem_filter.1 hb).2.2
    calc Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ 2 ^ l * ∑ i, Finsupp.weight
          (number_field_height_closure.modified_weight p i) b := weight_bound_by_column_sum b
      _ ≤ 2 ^ l * ∑ _i : Fin n, c * P := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => h i)
      _ = n * 2 ^ l * c * P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ g * 2 ^ l * D * P := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) (by simp only [hc, hD]; omega))
  have h_weight_bound : ∀ u, ∀ b ∈ (eval_linear_map u).support, Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ :=
    fun u b hb => (hG b).1 (Finset.mem_filter.1 (hQs u b hb)).1
  let Z := def_witt_vector_approximation_2_3 p K D (W * P) Δ η
  let linear_constraints : number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin n) K) n (2 ^ l) →ₗ[K] number_field_height_closure.mv_polynomial_indexed
      (MvPolynomial (Fin n) K) n (2 ^ l) :=
    ∑ a ∈ Typ, ((lcoeff (MvPolynomial (Fin n) K) a).smulRight (Z a)).restrictScalars K
  have h_jacobian_comp : ∀ q, linear_constraints q = ∑ a ∈ Typ, q.coeff a • Z a := fun q => by
    simp [linear_constraints]
  let ι := {x // x ∈ doubled_fin} ⊕ {x // x ∈ index_type_sum_torus_fourier_theta_series}
  let f : ι → (Typ × (Fin n → Fin (P + 1)) → K) →ₗ[K] MvPolynomial (Fin n) K := Sum.elim
    (fun x => ((lcoeff (MvPolynomial (Fin n) K) x.1.2).comp
      (number_field_height_closure.frobenius_lift_algebra_endomorphism p (MvPolynomial (Fin n) K) (2 ^ l) x.1.1.1
          x.1.1.2).toLinearMap).restrictScalars K ∘ₗ
        eval_linear_map)
    (fun x => (lcoeff (MvPolynomial (Fin n) K) x.1).restrictScalars K ∘ₗ linear_constraints ∘ₗ eval_linear_map)
  let submodule_family : ι → Submodule K (MvPolynomial (Fin n) K) :=
    Sum.elim (fun _ => bounded_degree_submodule_witt_vector_valuation_filtration_3 K n P) (fun _ => bounded_degree_submodule_witt_vector_valuation_filtration_3 K n (T - 1))
  have hf1 : ∀ x u, f (Sum.inl x) u = (number_field_height_closure.frobenius_lift_algebra_endomorphism p _ (2 ^ l) x.1.1.1 x.1.1.2 (eval_linear_map
      u)).coeff x.1.2 :=
    fun _ _ => rfl
  have hf2 : ∀ x u, f (Sum.inr x) u = (weighted_sum_operator p K D (W * P) Δ η (eval_linear_map u)).coeff x.1 := by
    intro x u
    change (linear_constraints (eval_linear_map u)).coeff x.1 = _
    rw [h_jacobian_comp, def_decomposition p K D (W * P) Δ η Typ (eval_linear_map u) (hQs u)]
  have h_recursive_bound : ∀ k u, f k u ∈ submodule_family k := by
    rintro (x | x) u
    · rw [hf1]
      refine support_bounded_implies_in_submodule K fun c' hc' i => ?_
      have h := (hCS n (2 ^ l) (MvPolynomial (Fin n) K) x.1.1.1 x.1.1.2 (eval_linear_map u)).2.1
        (support_restricted_submodule_number_field_approximation_and_witt_vectors p K n (2 ^ l)) (one_minus_eps_commutes_with_ad u) x.1.2
      exact (mem_restrictSupport_iff K).1 h hc' i
    · rw [hf2]
      refine support_bounded_implies_in_submodule K (total_degree_support_bound_witt_vector_valuation_filtration_3 K ?_)
      have h := coeff_total_degree_bound_witt_vector_approximation_2 p K D (W * P) (n * P) (n * A)
        (4 * (n + 1) * (A + 1)) Δ η
        (eval_linear_map u) (h_aeval_bound u) hΔ (fun v c' => (hη v).2 c') (fun b hb => weight_bound b (hQs u b hb)) x.1
      have h2 := arithmetic_inequality_witt_vector_valuation_filtration_3 (A := A) (P := P) hn hg hm0 (show 0 < D by omega)
      exact Nat.le_sub_one_of_lt (lt_of_le_of_lt h h2)
  have h_finite_subset : ∀ k, Module.Finite K (submodule_family k) := by
    rintro (x | x) <;> exact bounded_degree_submodule_finite K n _
  have hcard : Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) = Typ.card * (P + 1) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have analytic_approx : T - 1 + 1 = T := Nat.sub_add_cancel valuation_subring_integral_2
  have h_factorization_4 : ∑ k, Module.finrank K (submodule_family k) <
      Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) := by
    rw [hcard, Fintype.sum_sum_type]
    calc _ ≤ doubled_fin.card * (P + 1) ^ n + index_type_sum_torus_fourier_theta_series.card * (T - 1 + 1) ^ n := by
          refine Nat.add_le_add ?_ ?_
          · refine (Finset.sum_le_sum (g := fun _ => (P + 1) ^ n) fun x _ =>
              bounded_degree_submodule_finrank_bound K n P).trans ?_
            simp
          · refine (Finset.sum_le_sum (g := fun _ => (T - 1 + 1) ^ n) fun x _ =>
              bounded_degree_submodule_finrank_bound K n (T - 1)).trans ?_
            simp
      _ = (doubled_fin.card + (7 * (g + 1) * (A + 1) * W) ^ n * index_type_sum_torus_fourier_theta_series.card) * (P + 1) ^ n := by
          rw [analytic_approx, hT, mul_pow]
          ring
      _ < Typ.card * (P + 1) ^ n := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  obtain ⟨u, hu0, hu⟩ := common_kernel_existence (K := K) (ι := ι)
      (fun _ => 0) f submodule_family h_finite_subset (fun k u _ => h_recursive_bound k u)
    h_factorization_4
  refine ⟨eval_linear_map u, def_injective Typ P hu0, one_minus_eps_commutes_with_ad u,
    fun b hb i => (Finset.mem_filter.1 (hQs u b hb)).2.2 i, fun b hb => weight_bound b (hQs u b hb),
    fun e i₀ b hb => ?_, fun b h_j_bound_2 => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hwb : Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ := (hCS n (2 ^ l) _ e i₀ (eval_linear_map u)).1 w₀
        (h_weight_bound u) b hb
    have hmem : (⟨(e, i₀), b⟩ : (_ : (Fin n → ℤ) × Fin n) × (Fin n × Fin (2 ^ l) →₀ ℕ)) ∈ doubled_fin :=
      Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨height_product_bound_height_invariance_and_dependence e i₀ b hwb hlt, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, hlt⟩⟩
    have h0 := hu (Sum.inl ⟨_, hmem⟩)
    rw [hf1] at h0
    exact (mem_support_iff.1 hb) h0
  · by_cases hwb : Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀
    · have hmem : b ∈ index_type_sum_torus_fourier_theta_series := Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, h_j_bound_2⟩
      have h0 := hu (Sum.inr ⟨b, hmem⟩)
      rwa [hf2] at h0
    · by_contra h0
      exact hwb (weight_bound_of_evaluation p K D (W * P) w₀ Δ η (eval_linear_map u) (fun v => (hη v).1) (h_weight_bound u) b
        (mem_support_iff.2 h0))

theorem main_existence_theorem_witt_vector_approximation_2 : main_existence_statement_witt_vector_approximation_2 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ g δ l y e hCS h_analyticity η hη hν hg hρ hp hy
  have hf : ∀ i, (variable_substitution_map_witt_vector_approximation_2 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold variable_substitution_map_witt_vector_approximation_2
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have hΔ : (witt_jacobian_determinant_constant_coeff (p := p) (variable_substitution_map_witt_vector_approximation_2 e ρ)).totalDegree ≤ card (σ ⊕ ν) * 2 ^ δ := by
    unfold witt_jacobian_determinant_constant_coeff
    refine (map_totalDegree_le_witt_vector_valuation_filtration_3 _ _).trans (det_totalDegree_bound _ _ fun i j => ?_)
    exact (pderiv_total_degree_le_coeff_nat_abs_norm _ _).trans (hf i)
  have hn : 0 < card (σ ⊕ ν) := by
    rw [Fintype.card_sum]
    omega
  exact main_existence_with_coefficient_vanishing p K hCS h_analyticity (card (σ ⊕ ν)) l y g (2 ^ δ) _ η hη hΔ hn hg hp
    (numerical_bound_hypothesis_number_field_approximation_and_witt_vectors_3 g δ l y _ hg hy)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
