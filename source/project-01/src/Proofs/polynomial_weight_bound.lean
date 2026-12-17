module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.V.four_distinct_indices

open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def all_monomials_weight_at_least (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma zero_satisfies_weight_bound (n : ℕ) : all_monomials_weight_at_least wt n (0 : MvPolynomial σ S) := by
  simp [all_monomials_weight_at_least]

private lemma weight_bound_add_number_field_approximation_and_witt_vectors {n : ℕ} {P Q : MvPolynomial σ S} (hP : all_monomials_weight_at_least wt n P)
    (hQ : all_monomials_weight_at_least wt n Q) : all_monomials_weight_at_least wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma weight_bound_monotone_number_field_approximation_and_witt_vectors {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : all_monomials_weight_at_least wt n' P) : all_monomials_weight_at_least wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma weight_bound_mul_number_field_approximation_and_witt_vectors {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : all_monomials_weight_at_least wt n P)
    (hQ : all_monomials_weight_at_least wt n' Q) : all_monomials_weight_at_least wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma weight_bound_finset_sum_number_field_approximation_and_witt_vectors {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, all_monomials_weight_at_least wt n (f i)) : all_monomials_weight_at_least wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_satisfies_weight_bound wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weight_bound_add_number_field_approximation_and_witt_vectors wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma weighted_homogeneous_implies_weight_bound {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : all_monomials_weight_at_least wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma weight_bound_implies_low_component_zero {n : ℕ} {P : MvPolynomial σ S} (h : all_monomials_weight_at_least wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra kernel_nonzero
      have := h d (mem_support_iff.2 kernel_nonzero)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def approx_pair_approximation_spec_factorization (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ all_monomials_weight_at_least wt (n + 1) (P - Q)

private lemma approx_pair_approximation_spec_factorization.gen_set_at_j {n : ℕ} {P Q : MvPolynomial σ S} (h : approx_pair_approximation_spec_factorization wt n P Q) :
    all_monomials_weight_at_least wt n P := by
  have := weight_bound_add_number_field_approximation_and_witt_vectors wt (weighted_homogeneous_implies_weight_bound wt h.1) (weight_bound_monotone_number_field_approximation_and_witt_vectors wt n.le_succ h.2)
  simpa using this

private lemma approx_pair_approximation_spec_factorization.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : approx_pair_approximation_spec_factorization wt n P Q)
    (h' : approx_pair_approximation_spec_factorization wt n' P' Q') : approx_pair_approximation_spec_factorization wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine weight_bound_add_number_field_approximation_and_witt_vectors wt ?_ ?_
  · exact weight_bound_monotone_number_field_approximation_and_witt_vectors wt (by omega) (weight_bound_mul_number_field_approximation_and_witt_vectors wt h.2 (h'.gen_set_at_j wt))
  · exact weight_bound_monotone_number_field_approximation_and_witt_vectors wt (by omega) (weight_bound_mul_number_field_approximation_and_witt_vectors wt (weighted_homogeneous_implies_weight_bound wt h.1) h'.2)

private lemma approx_pair_approximation_spec_factorization.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : approx_pair_approximation_spec_factorization wt n P Q) (k : ℕ) :
    approx_pair_approximation_spec_factorization wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact zero_satisfies_weight_bound wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (conditional_weight_sq : τ → ℕ)

private lemma approx_pair_monomial (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, approx_pair_approximation_spec_factorization conditional_weight_sq (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    approx_pair_approximation_spec_factorization conditional_weight_sq (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C conditional_weight_sq c, by rw [sub_self]; exact zero_satisfies_weight_bound conditional_weight_sq _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow conditional_weight_sq k).mul conditional_weight_sq ih

private lemma approx_pair_monomial_component (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, approx_pair_approximation_spec_factorization conditional_weight_sq (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    all_monomials_weight_at_least conditional_weight_sq n (f (monomial a c)) ∧ weightedHomogeneousComponent conditional_weight_sq n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := approx_pair_monomial wt conditional_weight_sq f g hX a c
  refine ⟨weight_bound_monotone_number_field_approximation_and_witt_vectors conditional_weight_sq ha (hc.gen_set_at_j conditional_weight_sq), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, weight_bound_implies_low_component_zero conditional_weight_sq hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact weight_bound_implies_low_component_zero conditional_weight_sq (weight_bound_monotone_number_field_approximation_and_witt_vectors conditional_weight_sq h (hc.gen_set_at_j conditional_weight_sq))

private lemma approx_pair_weighted_homogeneous (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, approx_pair_approximation_spec_factorization conditional_weight_sq (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : all_monomials_weight_at_least wt n P) :
    all_monomials_weight_at_least conditional_weight_sq n (f P) ∧
      weightedHomogeneousComponent conditional_weight_sq n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨weight_bound_finset_sum_number_field_approximation_and_witt_vectors conditional_weight_sq _ _ fun a ha => (approx_pair_monomial_component wt conditional_weight_sq f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (approx_pair_monomial_component wt conditional_weight_sq f g hX a _ (hP a ha)).2⟩

end Weight

private lemma witt_vector_add_coeff_congr {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma witt_vector_map_coeff_identity {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : valuation_ring_structure p ι S) (x' : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1))
    (φ : computable_with_exp_bound S (fun _ : ι => m + 1) →+* computable_with_exp_bound S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (maps_to_approx : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + teichm_ller_lift p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine witt_vector_add_coeff_congr (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact maps_to_approx ⟨(l, i), hi⟩

theorem wit_shift_jacobian_transfer_result : wit_shift_jacobian_transfer := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ h_linear_map
  let φ : computable_with_exp_bound S (fun _ : ι => m + 1) →ₐ[S] computable_with_exp_bound S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have aeval_homogeneous_scaling_independence_valuation : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, ev_map_commute]
    unfold ev
    congr 2
    funext v
    exact (witt_vector_map_coeff_identity x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1),
      approx_pair_approximation_spec_factorization (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => witt_p_weight p m v.1.2) (witt_p_weight p m v.1.2)
        (φ (X v)) (linear_map_preserves_reduction p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [linear_map_preserves_reduction, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => witt_p_weight p m v.1.2)
          _).C_mul _
    · change good_bound_structure_ackermann_iterate_bounds_3 p m (witt_p_weight p m v.1.2 + 1) (φ (X v) - linear_map_preserves_reduction p m J (X v))
      simpa [φ, aeval_X] using h_linear_map v
  rw [aeval_homogeneous_scaling_independence_valuation]
  exact approx_pair_weighted_homogeneous (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => witt_p_weight p m v.1.2) _ φ (linear_map_preserves_reduction p m J)
    hX hQ

end bounded_height_framework_2.V.four_distinct_indices
