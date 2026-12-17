import Proofs.witt_vector_filtration_13
import Proofs.wit_vector_lifting

noncomputable section

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.bounded_pole_structure bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)
open Fintype (card)

private lemma aeval_rename_commute_witt_vector_valuation_filtration_3 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    witt_eval_hom_witt_vector_polynomial_idioms p K x (rename f P) = witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ f) P := by
  simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_rename]

private lemma constant_coeff_aeval_commute {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [witt_eval_hom_witt_vector_polynomial_idioms, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_X]

private lemma jacobian_determinant_equals_resultant {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (witt_vector_variable_substitution e ρ i)).det = rename e (det_ratio_def ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (witt_vector_variable_substitution e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [witt_vector_variable_substitution, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, det_ratio_def, AlgHom.map_det]
  rfl

private lemma coeff_zero_of_ev_poly {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K a).coeff 0 = X (embed_index_gaussian_theta_transformations m a) := by
  simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma coeff_succ_of_ev_poly {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (successor_index_embedding m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma eval_witt_polynomial_expansion {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n M) (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * degree_weight_witt_verschiebung_filtration p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : valuation_weight_filtration.mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) w q) :
    eval₂ (aeval x₀).toRingHom g (auxiliary_weighted_sum_operator p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (weight_exponent p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold auxiliary_weighted_sum_operator
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have eta_bound : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * degree_weight_witt_verschiebung_filtration p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, eta_bound]
  have H_product_rule : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * degree_weight_witt_verschiebung_filtration p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have house_pow_le_pow_house : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [H_product_rule, ← house_pow_le_pow_house]
  ring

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

private lemma total_degree_pderiv_le {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma map_totalDegree_le_gaussian_theta_transformations_3 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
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

private lemma weight_expand_sum {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b = ∑ v ∈ b.support, b v * degree_weight_witt_verschiebung_filtration p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

private def aux_poly_term (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b)) * ∏ v ∈ b.support, η v ^ b v

private lemma aux_poly_expand (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    auxiliary_weighted_sum_operator p K D w Δ η q = ∑ b ∈ T, q.coeff b • aux_poly_term p K D w Δ η b := by
  unfold auxiliary_weighted_sum_operator
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [aux_poly_term, smul_eq_C_mul, map_mul, mul_assoc]

private lemma aux_poly_coeff_totalDegree_bound (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m)
    (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * degree_weight_witt_verschiebung_filtration p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((auxiliary_weighted_sum_operator p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [aux_poly_expand p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [aux_poly_term, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (total_degree_finset_prod_bound_witt_vector_valuation_filtration_3 _ _ (fun v => b v * (B * degree_weight_witt_verschiebung_filtration p v))
      (fun v _ c' => total_degree_pow_bound_witt_vector_valuation_filtration_3 (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * degree_weight_witt_verschiebung_filtration p v) = B * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b := by
          rw [weight_expand_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)

private lemma aux_poly_weight_bound (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m)
    (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin n) K) n m) (hη : ∀ v, mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (degree_weight_witt_verschiebung_filtration p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ N) :
    mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) N (auxiliary_weighted_sum_operator p K D w Δ η q) := by
  unfold auxiliary_weighted_sum_operator
  refine mv_polynomial_weight_bounded.G_sum fun b hb => ?_
  refine ((mv_polynomial_weight_bounded.C 0 _).mul (mv_polynomial_weight_bounded.prod_2 fun v _ => weight_pow_mul (hη v) (b v))).mono ?_
  rw [zero_add, ← weight_expand_sum]
  exact hwt b hb

private lemma row_weight_expand {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (weight_exponent p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [weight_exponent, hi']]
  simp [weight_exponent]

private lemma row_weight_le_total_weight {p n M : ℕ} (b : Fin n × Fin M →₀ ℕ) :
    ∑ i, Finsupp.weight (weight_exponent p i) b ≤ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b := by
  classical
  simp only [row_weight_expand]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [degree_weight_witt_verschiebung_filtration, smul_eq_mul]
  calc b (i, j) * p ^ ((j : ℕ) + 1) = b (i, j) * (1 * p ^ ((j : ℕ) + 1)) := by ring
    _ ≤ b (i, j) * (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

section section_label

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma valuation_le_monotone {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private lemma valuation_ge_monotone {γ γ' : ℝ} (h : γ' ≤ γ) {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_superlevel_iff.2 fun a ha => h.trans (mem_closed_superlevel_iff.1 hQ a ha)

private lemma constant_support_trivial {r : K} {a : spanning_communicator_condition dep} (ha : a ∈ (C r : computable_with_exp_bound K dep).support) :
    a = 0 := by
  classical
  rw [support_C] at ha
  split_ifs at ha <;> simp_all

private lemma constant_norm_zero (r : K) : (C r : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 :=
  mem_closed_sublevel_iff.2 fun _ ha => by rw [constant_support_trivial ha, degree_2, map_zero]

private lemma mem_filtration_prod {α : Type} (s : Finset α) (f : α → computable_with_exp_bound K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ i) ∧ f i ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ i)) :
    ∏ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ s, γ i) ∧ ∏ i ∈ s, f i ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact ⟨constant_norm_zero 1, mem_closed_superlevel_iff.2 fun _ ha => by rw [constant_support_trivial ha, degree_2, map_zero]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨norm_set_mul (h i (by simp)).1 h1, mul_mem_valuation_set_graded_ideal_witt_constructions_3 (h i (by simp)).2 h2⟩

private lemma power_of_variable_in_ideal (v : tree_node_tree_pullback_submodule dep) (c : ℕ) :
    (X v ^ c : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c * (ω v.1.1 * adjugate_times_eval p v)) ∧
      (X v ^ c : computable_with_exp_bound K dep) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω (c * (ω v.1.1 * adjugate_times_eval p v)) := by
  classical
  have h : ∀ a ∈ (X v ^ c : computable_with_exp_bound K dep).support, degree_2 p ω a = c * (ω v.1.1 * adjugate_times_eval p v) := by
    intro a ha
    rw [X_pow_eq_monomial, support_monomial] at ha
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
    subst ha
    simp [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index]
  exact ⟨mem_closed_sublevel_iff.2 fun a ha => (h a ha).le, mem_closed_superlevel_iff.2 fun a ha => (h a ha).ge⟩

end section_label

private lemma teichmuller_digit_weight {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) (j : Fin M) :
    adjugate_times_eval p (successor_index_embedding M (a, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / (p : ℝ) ^ M := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']

private lemma teichmuller_full_weight {p : ℕ} [Fact p.Prime] {τ : Type} {M : ℕ} (a : τ) :
    adjugate_times_eval p (embed_index_gaussian_theta_transformations M a) = 1 / (p : ℝ) ^ M := by
  change (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (M + 1) = _
  rw [zero_add, pow_one, pow_succ, div_mul_cancel_right₀ (by exact_mod_cast
    (Fact.out : p.Prime).ne_zero), one_div]

private lemma product_of_digit_maps_in_weight_classes {p : ℕ} [Fact p.Prime] {K τ α : Type} [Field K] [Fintype α]
    (M : ℕ) (t : α → τ) (c : α → Fin M → ℕ) :
    (∏ a, ∏ j : Fin M, X (successor_index_embedding M (t a, j)) ^ c a j : computable_with_exp_bound K (fun _ : τ => M + 1)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) ∧
      (∏ a, ∏ j : Fin M, X (successor_index_embedding M (t a, j)) ^ c a j : computable_with_exp_bound K (fun _ : τ => M + 1)) ∈
        weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : τ => M + 1) K 1
          (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) := by
  have hγ : (((∑ a, ∑ j : Fin M, c a j * p ^ ((j : ℕ) + 1) : ℕ) : ℝ) / (p : ℝ) ^ M) =
      ∑ a, ∑ j : Fin M, (c a j : ℝ) * ((1 : τ → ℝ) (successor_index_embedding M (t a, j)).1.1 *
      adjugate_times_eval p (successor_index_embedding M (t a, j))) := by
    simp only [Pi.one_apply, one_mul, teichmuller_digit_weight]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hγ]
  exact mem_filtration_prod _ _ _ fun a _ => mem_filtration_prod _ _ _ fun j _ => power_of_variable_in_ideal _ _

private lemma rename_teichmuller_in_weight_class {p : ℕ} [Fact p.Prime] {K τ : Type} [Field K] {n : ℕ}
    (M : ℕ) (φ : Fin n → τ) (c : MvPolynomial (Fin n) K) :
    rename (fun i => embed_index_gaussian_theta_transformations M (φ i)) c ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : τ => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  rw [show rename (fun i => embed_index_gaussian_theta_transformations M (φ i)) c = ∑ a ∈ c.support,
      rename (fun i => embed_index_gaussian_theta_transformations M (φ i)) (monomial a (c.coeff a)) by
    rw [← map_sum, ← c.as_sum]]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [rename_monomial, monomial_eq]
  refine valuation_le_monotone ?_ (norm_set_mul (constant_norm_zero _) (mem_filtration_prod
    (a.mapDomain fun i => embed_index_gaussian_theta_transformations M (φ i)).support _ _ fun v _ => power_of_variable_in_ideal v _).1)
  rw [zero_add]
  change ∑ v ∈ (a.mapDomain fun i => embed_index_gaussian_theta_transformations M (φ i)).support,
      ((a.mapDomain fun i => embed_index_gaussian_theta_transformations M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * adjugate_times_eval p v) ≤ _
  have hsum : ∑ v ∈ (a.mapDomain fun i => embed_index_gaussian_theta_transformations M (φ i)).support,
      ((a.mapDomain fun i => embed_index_gaussian_theta_transformations M (φ i)) v : ℝ) * ((1 : τ → ℝ) v.1.1 * adjugate_times_eval p v) =
      (a.mapDomain fun i => embed_index_gaussian_theta_transformations M (φ i)).sum
        (fun v e => (e : ℝ) * ((1 : τ → ℝ) v.1.1 * adjugate_times_eval p v)) := rfl
  rw [hsum, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  simp only [Pi.one_apply, one_mul, teichmuller_full_weight]
  rw [Finsupp.sum, ← Finset.sum_mul, ← div_eq_mul_one_div]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have h2 := le_totalDegree ha
  rw [Finsupp.sum] at h2
  exact_mod_cast h2

private lemma arithmetic_bound_inequality_witt_vector_valuation_filtration_3 {n g l δ : ℕ} (hg : n ≤ g) (P : ℕ) :
    n * P + (n * ((l + 10 * g + 10) * P) + 2 * (g * 2 ^ l * (l + 10 * g + 10) * P) * (n * 2 ^ δ) +
      4 * (n + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10) * P)) +
      g * 2 ^ l * (l + 10 * g + 10) * P ≤
    10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) * P := by
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set A := 2 ^ δ with hA
  have hm : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hD1 : 1 ≤ D := by omega
  have a1 : n + n * D ≤ 2 * W := by
    calc n + n * D = n * (1 + D) := by ring
      _ ≤ g * (2 * D) := Nat.mul_le_mul hg (by omega)
      _ = 2 * (g * 1 * D) := by ring
      _ ≤ 2 * W := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : 2 * W * (n * A) ≤ 2 * W * ((g + 1) * (A + 1)) := Nat.mul_le_mul_left _ hB
  have a3 : 4 * (n + 1) * (A + 1) * W ≤ 4 * (g + 1) * (A + 1) * W := by gcongr
  have hB1 : 1 ≤ (g + 1) * (A + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have a_le_t_minus_invR_times_J_with_Q : W ≤ (g + 1) * (A + 1) * W := Nat.le_mul_of_pos_left _ hB1
  have inner : n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W ≤
      10 * (g + 1) * (A + 1) * W := by nlinarith
  calc n * P + (n * (D * P) + 2 * (W * P) * (n * A) + 4 * (n + 1) * (A + 1) * (W * P)) + W * P
        = (n + n * D + 2 * W * (n * A) + 4 * (n + 1) * (A + 1) * W + W) * P := by ring
    _ ≤ 10 * (g + 1) * (A + 1) * W * P := Nat.mul_le_mul_right _ inner

private lemma eval_monomial_weight_bound_witt_vector_valuation_filtration_3 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K]
    [Finite σ] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : valuation_ring_structure p ν (local_chart_data_theta_series_lie_algebra K (M + 1) (σ ⊕ ν)))
    (f : MvPolynomial (Fin n) K →+* local_chart_data_theta_series_lie_algebra K (M + 1) (σ ⊕ ν))
    (hf : ∀ c, f c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ ⊕ ν => M + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ M))
    (g : Fin n × Fin M → local_chart_data_theta_series_lie_algebra K (M + 1) (σ ⊕ ν))
    (hgν : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1))
    (h_succ_embedding : ∀ s (j : Fin M), g (e (.inl s), j) = X (successor_index_embedding M (.inl s, j)))
    (L V k : ℕ) (b : Fin n × Fin M →₀ ℕ) (c : MvPolynomial (Fin n) K)
    (hL : ∀ i, L * p ^ M ≤ Finsupp.weight (weight_exponent p i) b)
    (hV : ∑ i, Finsupp.weight (weight_exponent p i) b ≤ V * p ^ M) (h_k_upper : V ≤ k)
    (h_pair_elim : c.totalDegree + V * p ^ M ≤ k * p ^ M) :
    eval₂ f g (monomial b c) ∈ perturbed_point p K (M + 1) ((card ν * L : ℕ) : ℝ) k R *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ ⊕ ν => M + 1) K 1 k := by
  classical
  have := Fintype.ofFinite σ
  have hP : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  have hsplit : ∑ i, Finsupp.weight (weight_exponent p i) b =
      ∑ s : σ, Finsupp.weight (weight_exponent p (e (.inl s))) b +
        ∑ k' : ν, Finsupp.weight (weight_exponent p (e (.inr k'))) b := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have h_sum_eq_8 : ∑ s : σ, ∑ j : Fin M, b (e (.inl s), j) * p ^ ((j : ℕ) + 1) =
      ∑ s : σ, Finsupp.weight (weight_exponent p (e (.inl s))) b := by simp only [row_weight_expand]
  have h_sum_eq_11 : ∑ k' : ν, ∑ j : Fin M, b (e (.inr k'), j) * p ^ ((j : ℕ) + 1) =
      ∑ k' : ν, Finsupp.weight (weight_exponent p (e (.inr k'))) b := by simp only [row_weight_expand]
  have weight_sum_bound : card ν * L * p ^ M ≤ ∑ k' : ν, Finsupp.weight (weight_exponent p (e (.inr k'))) b := by
    calc card ν * L * p ^ M = ∑ card_sum_eq : ν, L * p ^ M := by simp [Finset.card_univ]; ring
      _ ≤ _ := Finset.sum_le_sum fun k' _ => hL _
  obtain ⟨h_digit_map, digit_map⟩ := product_of_digit_maps_in_weight_classes (p := p) (K := K) (τ := ν) M (fun k' => k')
    (fun k' j => b (e (.inr k'), j))
  obtain ⟨h_sigma_le, -⟩ := product_of_digit_maps_in_weight_classes (p := p) (K := K) (τ := σ ⊕ ν) M Sum.inl
    (fun s j => b (e (.inl s), j))
  rw [h_sum_eq_11] at h_digit_map digit_map
  rw [h_sum_eq_8] at h_sigma_le
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
    ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)), Fintype.prod_sum_type]
  simp only [hgν, h_succ_embedding]
  have aeval_homogeneous_scaling_independence_valuation : ∏ k' : ν, ∏ j : Fin M, ((R k').coeff ((j : ℕ) + 1)) ^ b (e (.inr k'), j) =
      ev K (fun _ : ν => M + 1) R
        (∏ k' : ν, ∏ j : Fin M, X (successor_index_embedding M (k', j)) ^ b (e (.inr k'), j)) := by
    simp only [map_prod, map_pow, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev_X_eq]
    rfl
  rw [aeval_homogeneous_scaling_independence_valuation, show ∀ x y z : local_chart_data_theta_series_lie_algebra K (M + 1) (σ ⊕ ν), x * (y * z) = z * (x * y) from
    fun x y z => by ring]
  refine Submodule.mul_mem_mul ⟨_, Submodule.mem_inf.2 ⟨valuation_ge_monotone ?_ digit_map, valuation_le_monotone ?_ h_digit_map⟩,
    rfl⟩ (valuation_le_monotone ?_ (norm_set_mul (hf c) h_sigma_le))
  · rw [le_div_iff₀ hP]
    exact_mod_cast weight_sum_bound
  · rw [div_le_iff₀ hP]
    exact_mod_cast (show _ ≤ k * p ^ M by
      have := Nat.mul_le_mul_right (p ^ M) h_k_upper
      omega)
  · rw [← add_div, div_le_iff₀ hP]
    exact_mod_cast (show c.totalDegree + _ ≤ k * p ^ M by omega)

theorem main_witt_vector_approximation (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K]
    [Fintype σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ)
    (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
    (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      poly_ring_galois_valuation_descent (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : valuation_ring_structure p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
      (witt_eval_hom_witt_vector_polynomial_idioms p K x (Matrix.of fun i j => pderiv j (witt_vector_variable_substitution e ρ i)).det).coeff 0 ^
          (2 * degree_weight_witt_verschiebung_filtration p v) * (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (witt_eval_hom_witt_vector_polynomial_idioms p K x (witt_vector_variable_substitution e ρ v'.1)).coeff (v'.2 + 1)) (η v))
    (h_weight_bounded : ∀ v, mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (degree_weight_witt_verschiebung_filtration p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * degree_weight_witt_verschiebung_filtration p v)
    (hg : card (σ ⊕ ν) ≤ g) (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ)
    (q : poly_ring_galois_valuation_descent (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l))
    (hq : ∀ b, q.coeff b ∈ support_restricted_submodule_number_field_approximation_and_witt_vectors p K (card (σ ⊕ ν)) (2 ^ l))
    (hw : mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q)
    (h_homogeneous_in_set : ∀ b, (∃ i, Finsupp.weight (weight_exponent p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
      (auxiliary_weighted_sum_operator p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
        (witt_jacobian_determinant_constant_coeff (p := p) (witt_vector_variable_substitution e ρ)) η q).coeff b = 0) :
    polynomial_membership_product_condition p (2 ^ l) ρ (card ν * (l - y - 4))
      (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)))
      (frobenius_lift_polynomial p K e (2 ^ l) (l + 10 * g + 10) q) := by
  classical
  set U := entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : valuation_ring_structure p (Fin (card (σ ⊕ ν))) (local_chart_data_theta_series_lie_algebra K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (witt_eval_hom_witt_vector_polynomial_idioms p K x (Matrix.of fun i j => pderiv j (witt_vector_variable_substitution e ρ i)).det).coeff 0 =
      (witt_eval_hom_witt_vector_polynomial_idioms p K U (det_ratio_def ρ)).coeff 0 := by
    rw [jacobian_determinant_equals_resultant, aeval_rename_commute_witt_vector_valuation_filtration_3, hxe]
  have h_aeval_witt_jacobian : aeval (fun l => (x l).coeff 0) (witt_jacobian_determinant_constant_coeff (p := p) (witt_vector_variable_substitution e ρ)) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K x (Matrix.of fun i j => pderiv j (witt_vector_variable_substitution e ρ i)).det).coeff 0 :=
    constant_coeff_aeval_commute x _
  have hlift : (witt_eval_hom_witt_vector_polynomial_idioms p K U (det_ratio_def ρ)).coeff 0 ^
        (2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)) *
        frobenius_lift_polynomial p K e (2 ^ l) (l + 10 * g + 10) q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (witt_eval_hom_witt_vector_polynomial_idioms p K x (witt_vector_variable_substitution e ρ v'.1)).coeff (v'.2 + 1))
        (auxiliary_weighted_sum_operator p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
          (witt_jacobian_determinant_constant_coeff (p := p) (witt_vector_variable_substitution e ρ)) η q) := by
    generalize g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l = w at hw ⊢
    generalize l + 10 * g + 10 = D
    rw [eval_witt_polynomial_expansion _ _ _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [h_aeval_witt_jacobian]; exact hη _ x v) hw, h_aeval_witt_jacobian, hΔ]
    refine congrArg (fun t => _ * t) ?_
    unfold frobenius_lift_polynomial
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_aeval_eq_15 : (aeval fun i => (X (embed_index_gaussian_theta_transformations (2 ^ l) (e.symm i)) :
        local_chart_data_theta_series_lie_algebra K (2 ^ l + 1) (σ ⊕ ν))) = rename fun i => embed_index_gaussian_theta_transformations (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp
    simp only [hx, hU, coeff_zero_of_ev_poly, coeff_succ_of_ev_poly, h_aeval_eq_15]
  set R := auxiliary_weighted_sum_operator p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l)
    (witt_jacobian_determinant_constant_coeff (p := p) (witt_vector_variable_substitution e ρ)) η q with hR
  have hf : ∀ i, (witt_vector_variable_substitution e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold witt_vector_variable_substitution
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have left_kernel_of_one_minus_eps : (witt_jacobian_determinant_constant_coeff (p := p) (witt_vector_variable_substitution e ρ)).totalDegree ≤
      card (σ ⊕ ν) * 2 ^ δ := by
    unfold witt_jacobian_determinant_constant_coeff
    refine (map_totalDegree_le_gaussian_theta_transformations_3 _ _).trans (det_totalDegree_bound _ _ fun i j => ?_)
    exact (total_degree_pderiv_le _ _).trans (hf i)
  have hq_bound : ∀ b, (q.coeff b).totalDegree ≤ card (σ ⊕ ν) * p ^ 2 ^ l := by
    intro b
    have hmem := (mem_restrictSupport_iff K).1 (hq b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => p ^ 2 ^ l) fun i _ => hmem ha i).trans (by simp)
  have h_choose_r : mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) R :=
    aux_poly_weight_bound p K _ _ _ _ η q (fun v => (h_weight_bounded v).1) (fun b hb => hw b hb)
  have hfl : ∀ c : MvPolynomial (Fin (card (σ ⊕ ν))) K,
      (aeval fun l => (x l).coeff 0).toRingHom c ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ ⊕ ν => 2 ^ l + 1) K 1 ((c.totalDegree : ℝ) / (p : ℝ) ^ 2 ^ l) := by
    intro c
    have h_aeval_eq_15 : (aeval fun i => (x i).coeff 0 :
        MvPolynomial (Fin (card (σ ⊕ ν))) K →ₐ[K] local_chart_data_theta_series_lie_algebra K (2 ^ l + 1) (σ ⊕ ν)) =
        rename fun i => embed_index_gaussian_theta_transformations (2 ^ l) (e.symm i) :=
      algHom_ext fun i => by simp [hx, hU, coeff_zero_of_ev_poly]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h_aeval_eq_15]
    exact rename_teichmuller_in_weight_class (2 ^ l) e.symm c
  have hk : 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) := by
    have h1 : 1 ≤ (g + 1) * (2 ^ δ + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 2 * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        10 * ((g + 1) * (2 ^ δ + 1)) * (g * 2 ^ l * (l + 10 * g + 10)) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = _ := by ring
  refine ⟨2 * (g * 2 ^ l * (l + 10 * g + 10)), hk, ?_⟩
  rw [show 2 * (g * 2 ^ l * (l + 10 * g + 10)) * p ^ 2 ^ l =
    2 * (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) by ring, hlift]
  rw [show R = ∑ b ∈ R.support, monomial b (R.coeff b) from R.as_sum, eval₂_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  have cubic_diophantine_bound_for_helper_fn : ¬ ∃ i, Finsupp.weight (weight_exponent p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
    fun h => (mem_support_iff.1 hb) (h_homogeneous_in_set b h)
  simp only [not_exists, not_lt] at cubic_diophantine_bound_for_helper_fn
  have h1 := aux_poly_coeff_totalDegree_bound p K (l + 10 * g + 10)
    (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) (card (σ ⊕ ν) * p ^ 2 ^ l)
    (card (σ ⊕ ν) * 2 ^ δ) (4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1)) _ η q hq_bound left_kernel_of_one_minus_eps
    (fun v c => (h_weight_bounded v).2 c) (fun b hb => hw b hb) b
  have h2 := arithmetic_bound_inequality_witt_vector_valuation_filtration_3 (n := card (σ ⊕ ν)) (g := g) (l := l) (δ := δ) hg (p ^ 2 ^ l)
  refine eval_monomial_weight_bound_witt_vector_valuation_filtration_3 e (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K U (ρ i)) _ hfl _ (fun k j => ?_)
    (fun s j => ?_) (l - y - 4) (g * 2 ^ l * (l + 10 * g + 10)) _ b (R.coeff b) (fun i => ?_)
    ((row_weight_le_total_weight b).trans (h_choose_r b hb)) (Nat.le_mul_of_pos_left _ ?_)
    ((Nat.add_le_add_right h1 _).trans h2)
  · simp only [hx]
    rw [show witt_vector_variable_substitution e ρ (e (.inr k)) = rename e (ρ k) by simp [witt_vector_variable_substitution],
      aeval_rename_commute_witt_vector_valuation_filtration_3, hxe]
  · simp only [hx]
    rw [show witt_vector_variable_substitution e ρ (e (.inl s)) = X (e (.inl s)) by simp [witt_vector_variable_substitution]]
    simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_X, Equiv.symm_apply_apply]
    exact coeff_succ_of_ev_poly (2 ^ l) (Sum.inl s) j
  · rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (cubic_diophantine_bound_for_helper_fn i)
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by positivity)

end bounded_height_framework_2.witt_vector_valuation_filtration
