import Proofs.witt_vector_approximation
import Proofs.witt_vector_frobenius_lift
import Proofs.weight_predicate_ideal_properties
import Proofs.witt_vector_jacobian

section

noncomputable section

namespace bounded_height_framework.V.four_distinct_indices

open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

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

private def approx_pair_def (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ all_monomials_weight_at_least wt (n + 1) (P - Q)

private lemma approx_pair_def.gen_set_at_j {n : ℕ} {P Q : MvPolynomial σ S} (h : approx_pair_def wt n P Q) :
    all_monomials_weight_at_least wt n P := by
  have := weight_bound_add_number_field_approximation_and_witt_vectors wt (weighted_homogeneous_implies_weight_bound wt h.1) (weight_bound_monotone_number_field_approximation_and_witt_vectors wt n.le_succ h.2)
  simpa using this

private lemma approx_pair_def.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : approx_pair_def wt n P Q)
    (h' : approx_pair_def wt n' P' Q') : approx_pair_def wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine weight_bound_add_number_field_approximation_and_witt_vectors wt ?_ ?_
  · exact weight_bound_monotone_number_field_approximation_and_witt_vectors wt (by omega) (weight_bound_mul_number_field_approximation_and_witt_vectors wt h.2 (h'.gen_set_at_j wt))
  · exact weight_bound_monotone_number_field_approximation_and_witt_vectors wt (by omega) (weight_bound_mul_number_field_approximation_and_witt_vectors wt (weighted_homogeneous_implies_weight_bound wt h.1) h'.2)

private lemma approx_pair_def.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : approx_pair_def wt n P Q) (k : ℕ) :
    approx_pair_def wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact zero_satisfies_weight_bound wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (conditional_weight_sq : τ → ℕ)

private lemma approx_pair_monomial (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, approx_pair_def conditional_weight_sq (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    approx_pair_def conditional_weight_sq (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C conditional_weight_sq c, by rw [sub_self]; exact zero_satisfies_weight_bound conditional_weight_sq _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow conditional_weight_sq k).mul conditional_weight_sq ih

private lemma approx_pair_monomial_component (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, approx_pair_def conditional_weight_sq (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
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
    (hX : ∀ v, approx_pair_def conditional_weight_sq (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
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
    (x : tree_lift_data p ι S) (x' : tree_lift_data p ι (computable_with_exp_bound S fun _ : κ => m + 1))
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

theorem wit_shift_jacobian_transfer_result : shift_compatibility_number_field_approximation_and_witt_vectors := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ h_linear_map_2
  let φ : computable_with_exp_bound S (fun _ : ι => m + 1) →ₐ[S] computable_with_exp_bound S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, ev_map_commute]
    unfold ev
    congr 2
    funext v
    exact (witt_vector_map_coeff_identity x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1),
      approx_pair_def (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => witt_p_weight p m v.1.2) (witt_p_weight p m v.1.2)
        (φ (X v)) (linear_2 p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [linear_2, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => witt_p_weight p m v.1.2)
          _).C_mul _
    · change weighted_homogeneous_support_condition p m (witt_p_weight p m v.1.2 + 1) (φ (X v) - linear_2 p m J (X v))
      simpa [φ, aeval_X] using h_linear_map_2 v
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  exact approx_pair_weighted_homogeneous (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => witt_p_weight p m v.1.2) _ φ (linear_2 p m J)
    hX hQ

end bounded_height_framework.V.four_distinct_indices

end

end

section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section interval_difference_bound
variable {F Ω V : Type}

private def mv_polynomial_map_linear_number_field_approximation_and_witt_vectors [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

private theorem mv_polynomial_map_linear_coeff_number_field_approximation_and_witt_vectors [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mv_polynomial_map_linear_number_field_approximation_and_witt_vectors l q).coeff n = l (q.coeff n) :=
  rfl

private theorem mv_polynomial_map_linear_mul_compat_number_field_approximation_and_witt_vectors [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mv_polynomial_map_linear_number_field_approximation_and_witt_vectors l (c * map (algebraMap F Ω) g) = mv_polynomial_map_linear_number_field_approximation_and_witt_vectors l c * g := by
  classical
  ext n
  rw [mv_polynomial_map_linear_coeff_number_field_approximation_and_witt_vectors, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, mv_polynomial_map_linear_coeff_number_field_approximation_and_witt_vectors, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

open Classical in
private theorem mv_polynomial_field_let_opaque [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mv_polynomial_map_linear_number_field_approximation_and_witt_vectors (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, mv_polynomial_map_linear_coeff_number_field_approximation_and_witt_vectors, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]

open Classical in
private theorem ideal_membership_descent_number_field_approximation_and_witt_vectors [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mv_polynomial_map_linear_number_field_approximation_and_witt_vectors (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [mv_polynomial_field_let_opaque (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mv_polynomial_map_linear_number_field_approximation_and_witt_vectors (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← mv_polynomial_map_linear_mul_compat_number_field_approximation_and_witt_vectors, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, mv_polynomial_map_linear_mul_compat_number_field_approximation_and_witt_vectors]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))

end interval_difference_bound

section denominator_clearing_with_place_control
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]

omit [IsDomain R] [IsFractionRing R F] in
private theorem scalar_mul_coefficient_integrality (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have ext_implies_cohomological_dimension_growth_bound : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ ext_implies_cohomological_dimension_growth_bound
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr

open Classical in
private theorem ideal_membership_descent_localization (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    scalar_mul_coefficient_integrality (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have corollary_Q : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr corollary_Q) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))

end denominator_clearing_with_place_control

open Classical in
private theorem ideal_membership_descent_injective {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have is_unit_preserved_under_ring_map : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have h_sum_elim_eq : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext is_unit_preserved_under_ring_map
  rw [is_unit_preserved_under_ring_map, h_sum_elim_eq] at hmem
  obtain ⟨q, hq, h_prod_mem⟩ := ideal_membership_descent_number_field_approximation_and_witt_vectors
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, h_in_subfield_gen⟩ := ideal_membership_descent_localization S f₀ q a hq h_prod_mem
  exact ⟨t, by rwa [hcomp] at ht, h_in_subfield_gen⟩

section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)

private def fin_functor_inclusion (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) (h : v.1.1 ∈ T) : tree_node_tree_pullback_submodule fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩

private def fin_functor_projection (w : tree_node_tree_pullback_submodule fun _ : T => m + 1) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩

private def algebra_map_alpha_to_triple [DecidableEq ι] :
    MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (fin_functor_inclusion T v h)) else X v

private def eval_rename_ring_hom :
    MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : T => m + 1) K) →+*
      MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) K :=
  eval₂Hom (rename (fin_functor_projection T)).toRingHom X

private theorem eval_rename_ring_hom_left_inv [DecidableEq ι] (q : MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) K) :
    eval_rename_ring_hom T (algebra_map_alpha_to_triple T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [algebra_map_alpha_to_triple, eval_rename_ring_hom, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [algebra_map_alpha_to_triple, eval_rename_ring_hom, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [algebra_map_alpha_to_triple, eval_rename_ring_hom, h]

end Variables

private theorem ev_coeff_at_X {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : tree_lift_data p ι S) (v : tree_node_tree_pullback_submodule d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem eval_map_rename_commute {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : tree_lift_data p ι Ω)
    (q : MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) K) :
    witt_aeval_substitution T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (algebra_map_alpha_to_triple T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [witt_aeval_substitution, algebra_map_alpha_to_triple, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [witt_aeval_substitution, witt_eval_coeff, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        algebra_map_alpha_to_triple, fin_functor_inclusion, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (ev_coeff_at_X K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [witt_aeval_substitution, algebra_map_alpha_to_triple, h]

private theorem eval_nested_polynomial_commute {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : tree_lift_data p ι Ω)
    (u : MvPolynomial (tree_node_tree_pullback_submodule fun _ : ι => m + 1) (MvPolynomial (tree_node_tree_pullback_submodule fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (eval_rename_ring_hom T u) =
      eval (witt_eval_coeff x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (fin_functor_projection T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, ev_coeff_at_X]
      rfl
    simp only [eval_rename_ring_hom, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [eval_rename_ring_hom, ev, witt_eval_coeff]

theorem ideal_membership_transfer_instance : ideal_membership_transfer_number_field_approximation_and_witt_vectors := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, h_in_subfield_gen⟩ := ideal_membership_descent_injective
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (algebra_map_alpha_to_triple T '' G) (algebra_map_alpha_to_triple T f) s
    (witt_eval_coeff x) hs (by
      have h_sum_elim_eq : ⇑(witt_aeval_substitution T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (algebra_map_alpha_to_triple T q) :=
        funext (eval_map_rename_commute T x)
      rw [h_sum_elim_eq] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨eval_rename_ring_hom T t, ?_, ?_⟩
  · rw [eval_nested_polynomial_commute]
    exact ht
  · have h := Ideal.mem_map_of_mem (eval_rename_ring_hom T) h_in_subfield_gen
    rw [Ideal.map_span, Set.image_image] at h
    simp only [eval_rename_ring_hom_left_inv, Set.image_id'] at h
    rwa [map_mul, eval_rename_ring_hom_left_inv] at h

end bounded_height_framework.V.four_distinct_indices

end

end

section

namespace bounded_height_framework.V.four_distinct_indices

theorem wit_partial_lifting_implies_jacobian_solvability : implication_to_number_field_approximation_and_witt_vectors_3 :=
  main_implication_chain_holds_number_field_approximation_and_witt_vectors derivative_power_identity_witt_vectors ideal_membership_transfer_instance

end bounded_height_framework.V.four_distinct_indices

end
