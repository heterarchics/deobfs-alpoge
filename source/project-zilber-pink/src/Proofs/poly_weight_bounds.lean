module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)

private def morphism_structure (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w

private def weight_below_after_subtracting_monomial (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  morphism_structure ω (Finsupp.weight ω e) (P - monomial e γ)

private lemma sum_preserves_weight_bound {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, morphism_structure ω w (f i)) : morphism_structure ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he

private lemma monomial_support_weight_inequality {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]

private lemma support_of_c_mul_X {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)

private lemma weight_below_after_subtracting_monomial.exp_decay_monotone_bound {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : weight_below_after_subtracting_monomial ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact monomial_support_weight_inequality ω h

private lemma weight_bound_mul_right [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : morphism_structure ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : morphism_structure ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)

private lemma weight_bound_mul_left [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : morphism_structure ω w' Q) :
    morphism_structure ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)

private lemma weight_below_after_subtracting_monomial.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : weight_below_after_subtracting_monomial ω γ e P) (hQ : weight_below_after_subtracting_monomial ω δ f Q) : weight_below_after_subtracting_monomial ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold weight_below_after_subtracting_monomial
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact weight_bound_mul_right ω hP (fun _ h' => hQ.exp_decay_monotone_bound ω h') d h
  · exact weight_bound_mul_left ω (fun _ h' => monomial_support_weight_inequality ω h') hQ d h

private lemma leading_term_one : weight_below_after_subtracting_monomial ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he

private lemma leading_term_finset_prod [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, weight_below_after_subtracting_monomial ω (γ i) (e i) (P i)) :
    weight_below_after_subtracting_monomial ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using leading_term_one ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma weight_below_after_subtracting_monomial.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : weight_below_after_subtracting_monomial ω γ e P)
    (k : ℕ) : weight_below_after_subtracting_monomial ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using leading_term_one ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP

private lemma leading_term_alg_hom_monomial [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, weight_below_after_subtracting_monomial ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    weight_below_after_subtracting_monomial ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := leading_term_finset_prod ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this

private lemma weight_below_after_subtracting_monomial.von_mangoldt_ideal_factorization [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : weight_below_after_subtracting_monomial ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra kernel_nonzero
    exact absurd (hP e (mem_support_iff.2 kernel_nonzero)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0

end Weighted

private def weight_fn (p n m : ℕ) (v : tree_node_tree_pullback_submodule fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0

private lemma weight_function_weight_eq (p n m : ℕ) (I : spanning_communicator_condition fun _ : Fin n => m + 1) :
    Finsupp.weight (weight_fn p n m) I = toLex (iterated_power_tower_bounded_height_finiteness p I) := by
  rw [← toLex_ofLex (Finsupp.weight (weight_fn p n m) I)]
  congr 1
  funext l
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (weight_fn p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, weight_fn]

private lemma prod_weight_identity (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : spanning_communicator_condition fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ iterated_power_tower_bounded_height_finiteness p I i := by
  classical
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem block_matrix_determinant_condition_holds : triangular_matrix_determinant_coefficient_number_field_approximation_and_witt_vectors := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (weight_fn p n m) (Finsupp.single w 1) = weight_fn p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, weight_below_after_subtracting_monomial (weight_fn p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (linear_combination_of_evaluations p m a (X v)) := by
    intro v
    have hsplit : linear_combination_of_evaluations p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [linear_combination_of_evaluations, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold weight_below_after_subtracting_monomial
    rw [hsplit, hw]
    refine sum_preserves_weight_bound _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [support_of_c_mul_X he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [weight_fn, hi.ne', (hi.trans hgt).ne'],
        by simp [weight_fn, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (weight_fn p n m) d ≤ Finsupp.weight (weight_fn p n m) I := by
    intro d hd
    rw [weight_function_weight_eq, weight_function_weight_eq]
    exact hI d hd
  have hC : ∀ b, linear_combination_of_evaluations p m a (C b) = C b := fun b => by simp [linear_combination_of_evaluations]
  have log_height_bound_2 : ∀ d ∈ P.support, (linear_combination_of_evaluations p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (leading_term_alg_hom_monomial _ (linear_combination_of_evaluations p m a) _ hX d).von_mangoldt_ideal_factorization _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl log_height_bound_2, Finset.sum_ite_eq', prod_weight_identity]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]

end bounded_height_framework.V.four_distinct_indices
