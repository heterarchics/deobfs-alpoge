module
public import Proofs.vanishing_lift_ideals
import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

private theorem monotone_in_degree_ball_containment_algebraic_dependence {σ : Type} {b b' : ℕ} {p : MvPolynomial σ ℤ} (h : b ≤ b') (hp : main_estimates_and_descent b p) :
    main_estimates_and_descent b' p :=
  (bounded_poly_closure_properties_holds σ σ b b' p p).1 h hp

private theorem weighted_homogeneous_component_support_subset_simultaneous_vanishing_lift {σ : Type} (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ ℤ) :
    (weightedHomogeneousComponent w m p).support ⊆ p.support := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
  rw [mem_support_iff]
  split_ifs at hd
  · exact hd
  · exact absurd rfl hd

private theorem degree_bound_weighted_homogeneous_component {σ : Type} (w : σ → ℕ) (m : ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : main_estimates_and_descent b p) : main_estimates_and_descent b (weightedHomogeneousComponent w m p) := by
  classical
  refine ⟨(totalDegree_le_of_support_subset (weighted_homogeneous_component_support_subset_simultaneous_vanishing_lift w m p)).trans hp.1, le_trans ?_ hp.2⟩
  refine (Finset.sum_le_sum fun d _ => ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun d => (p.coeff d).natAbs) (weighted_homogeneous_component_support_subset_simultaneous_vanishing_lift w m p))
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem exp_decay_monotone_bound {σ : Type} {w : σ → ℕ} {c : ℕ} (hw : ∀ i, w i ≤ c) {p : MvPolynomial σ ℤ}
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : Finsupp.weight w d ≤ c * p.totalDegree := by
  rw [Finsupp.weight_apply]
  calc (d.sum fun i e => e • w i) ≤ d.sum fun _ e => c * e := by
        simp only [Finsupp.sum]
        exact Finset.sum_le_sum fun i _ => by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_right _ (hw i)
    _ = c * d.sum fun _ e => e := by simp only [Finsupp.sum, Finset.mul_sum]
    _ ≤ c * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

private theorem ideal_membership_via_weighted_components {σ : Type} (w : σ → ℕ) {K : ℕ} {p : MvPolynomial σ ℤ}
    (hK : ∀ d ∈ p.support, Finsupp.weight w d ≤ K) {S : Set (MvPolynomial σ ℤ)}
    (hS : ∀ k ≤ K, weightedHomogeneousComponent w k p ∈ Ideal.span S) : p ∈ Ideal.span S := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k p) ⊆
      ((Finset.range (K + 1) : Finset ℕ) : Set ℕ) := fun k hk => by
    by_contra homomorphism_lift_via_surjection
    refine hk (weightedHomogeneousComponent_eq_zero' k p fun d hd hdk => homomorphism_lift_via_surjection ?_)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdk ▸ hK d hd)))
  have hp := finsum_weightedHomogeneousComponent w p
  rw [finsum_eq_sum_of_support_subset _ hsub] at hp
  rw [← hp]
  exact Ideal.sum_mem _ fun k hk => hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem eval2_inr_bound {P : structure_weighted_generators g M} {s : ℕ} (y : P.η)
    {q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ)} (hq : bounded_univariate_poly_of_mv s q) :
    main_estimates_and_descent (3 * s + 1) (q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.witt_polynomial_data_index_type ℤ)) := by
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have log_height_bound_2 : ∀ k ∈ Finset.range (q.natDegree + 1),
      main_estimates_and_descent (s + s) (rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.witt_polynomial_data_index_type ℤ) ^ k) := by
    intro k hk
    have hk' : k ≤ s := by have := Finset.mem_range.mp hk; have := hq.1; omega
    have hc : main_estimates_and_descent s (rename Sum.inl (q.coeff k) : MvPolynomial P.witt_polynomial_data_index_type ℤ) :=
      (bounded_poly_closure_properties_holds (derivation_rank_kernel_structure g M) P.witt_polynomial_data_index_type s s (q.coeff k) (q.coeff k)).2.2.2.2.2.2.2.2.2.1 (hq.2 k) Sum.inl
    have hX : main_estimates_and_descent 1 (X (Sum.inr y) : MvPolynomial P.witt_polynomial_data_index_type ℤ) :=
      (bounded_poly_closure_properties_holds P.witt_polynomial_data_index_type P.witt_polynomial_data_index_type 1 1 0 0).2.2.1 (Sum.inr y)
    have four_k_eq : main_estimates_and_descent s ((X (Sum.inr y) : MvPolynomial P.witt_polynomial_data_index_type ℤ) ^ k) :=
      monotone_in_degree_ball_containment_algebraic_dependence (by omega) ((bounded_poly_closure_properties_holds P.witt_polynomial_data_index_type P.witt_polynomial_data_index_type 1 1 (X (Sum.inr y)) 0).2.2.2.2.2.2.2.1 hX k)
    exact (bounded_poly_closure_properties_holds P.witt_polynomial_data_index_type P.witt_polynomial_data_index_type s s _ _).2.2.2.2.2.2.1 hc four_k_eq
  have hsum := ((bounded_poly_closure_properties_holds P.witt_polynomial_data_index_type ℕ (s + s) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (q.natDegree + 1))
    (fun k => rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.witt_polynomial_data_index_type ℤ) ^ k) log_height_bound_2).1
  refine monotone_in_degree_ball_containment_algebraic_dependence ?_ hsum
  rw [Finset.card_range]
  have := hq.1
  omega

theorem main_existence_theorem_simultaneous_vanishing_lift_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {P : structure_weighted_generators g M}
    {s : ℕ} (hP : problem_structure P s) :
    ∃ f : Fin (G^[2] s) → MvPolynomial P.witt_polynomial_data_index_type ℤ,
      (∀ j, f j ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ main_estimates_and_descent (G^[2] s) (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.action_2 e) ∧
      (∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ a : ℕ, (G^[2] s)! ^ a • F ∈ Ideal.span (Set.range f)) ∧
      ∀ y, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q.Monic ∧ bounded_univariate_poly_of_mv (G^[2] s) q ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.witt_polynomial_data_index_type ℤ) ∈ Ideal.span (Set.range f) := by
  classical
  have hx : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have pfaffian_as_determinant_of_submatrix : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsx : 3 * s + 2 ≤ G s := by nlinarith
  have h_g_def : G s ≤ G^[2] s := by
    have h1 : G s + 2 ≤ (G s + 2) ^ (G s + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G s)
    show G s ≤ G (G s)
    omega
  obtain ⟨τ, _, yb, hyb, weighted_monomial_function⟩ := hP.sized
  let w : P.witt_polynomial_data_index_type → complex_extension_type g := fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)
  have hcard : Fintype.card P.η ≤ s := by
    have h2 := weighted_monomial_function.2.1
    rw [Fintype.card_sum, Fintype.card_sum] at h2
    omega
  have gauge_approximation : (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ yb hyb).good_tuple_structure_truncated_gauge_approximation s w := by
    refine ⟨weighted_monomial_function.1, le_trans ?_ weighted_monomial_function.2.1, fun l => weighted_monomial_function.2.2 (Sum.inl l)⟩
    rw [Fintype.card_sum (α := P.witt_polynomial_data_index_type)]
    exact Nat.le_add_right _ _
  let ring_hom_def_simultaneous_vanishing_lift : fraction_ring_of_integral_domain g →+* complex_extension_type g := fraction_ring_lift_to_target g
  have key : ∀ F : MvPolynomial P.witt_polynomial_data_index_type ℤ, aeval w F = ring_hom_def_simultaneous_vanishing_lift (aeval P.eval_map_cyclotomic_quotient_ring_construction F) := fun F => by
    rw [aeval_def, aeval_def, eval₂_comp_left ring_hom_def_simultaneous_vanishing_lift]
    congr 1
    exact RingHom.ext_int _ _
  have hmem : ∀ F, F ∈ kernel_eval_hom (K := (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ yb hyb).K) w ↔ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := fun F => by
    rw [RingHom.mem_ker, structure_weighted_generators.homogeneous_vanishing_ideal_matrix_quadratic_forms, RingHom.mem_ker]
    change aeval w F = 0 ↔ _
    rw [key]
    exact map_eq_zero_iff ring_hom_def_simultaneous_vanishing_lift (fraction_ring_lift_to_target g).injective
  obtain ⟨f₀, hf₀, h_t_mem_invariant⟩ := hT.2.2.1 (alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ yb hyb) s P.witt_polynomial_data_index_type w gauge_approximation
  choose q hqm hqb h_prod_mem using hP.integral
  let base : Fin (G s) ⊕ P.η → MvPolynomial P.witt_polynomial_data_index_type ℤ :=
    Sum.elim f₀ fun y => (q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))
  have h_base_in_ideal : ∀ b, base b ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
    rintro (j | y)
    · exact (hmem _).1 (hf₀ j).1
    · exact h_prod_mem y
  have hbase : ∀ b, main_estimates_and_descent (G s) (base b) := by
    rintro (j | y)
    · exact (hf₀ j).2
    · exact monotone_in_degree_ball_containment_algebraic_dependence (by omega) (eval2_inr_bound y (hqb y))
  have hw : ∀ i, P.action_2 i ≤ s + 1 := by
    rintro (a | y)
    · show 1 ≤ s + 1
      omega
    · exact (hP.weight y).trans (Nat.le_succ s)
  let ι := (Fin (G s) ⊕ P.η) × Fin ((s + 1) * G s + 1)
  let comp : ι → MvPolynomial P.witt_polynomial_data_index_type ℤ := fun i => weightedHomogeneousComponent P.action_2 (i.2 : ℕ) (base i.1)
  have triple_sum_card_le : Fintype.card ι ≤ G^[2] s := by
    have hc : Fintype.card ι = (G s + Fintype.card P.η) * ((s + 1) * G s + 1) := by
      simp [ι, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [hc]
    set x := G s
    have h1 : x + Fintype.card P.η ≤ (x + 2) ^ 2 := by nlinarith
    have h2 : (s + 1) * x + 1 ≤ (x + 2) ^ 2 := by nlinarith
    have h3 : (x + 2) ^ 2 * (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hG.2 x
    show _ ≤ G x
    exact (Nat.mul_le_mul h1 h2).trans (h3.trans h4)
  let e := Fintype.equivFin ι
  let f : Fin (G^[2] s) → MvPolynomial P.witt_polynomial_data_index_type ℤ := fun j =>
    if h : (j : ℕ) < Fintype.card ι then comp (e.symm ⟨j, h⟩) else 0
  have hf_comp : ∀ i, comp i ∈ Set.range f := fun i => by
    refine ⟨⟨e i, (e i).2.trans_le triple_sum_card_le⟩, ?_⟩
    show (if h : ((e i : ℕ)) < Fintype.card ι then comp (e.symm ⟨e i, h⟩) else 0) = comp i
    rw [dite_eq_left (e i).2]
    simp
  have h_base_in_span : ∀ b, base b ∈ Ideal.span (Set.range f) := fun b =>
    ideal_membership_via_weighted_components P.action_2 (K := (s + 1) * G s)
      (fun d hd => (exp_decay_monotone_bound hw hd).trans (Nat.mul_le_mul_left _ (hbase b).1))
      fun k hk => Ideal.subset_span (hf_comp (b, ⟨k, Nat.lt_succ_of_le hk⟩))
  refine ⟨f, fun j => ?_, fun F hF => ?_, fun y => ?_⟩
  · by_cases h : (j : ℕ) < Fintype.card ι
    · have h_filter_cond : f j = comp (e.symm ⟨j, h⟩) := dite_eq_left h
      rw [h_filter_cond]
      exact ⟨P.weighted_component_preserves_ideal (h_base_in_ideal _) _,
        degree_bound_weighted_homogeneous_component _ _ (monotone_in_degree_ball_containment_algebraic_dependence h_g_def (hbase _)),
        ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩⟩
    · have h_filter_cond : f j = 0 := dite_eq_right h
      rw [h_filter_cond]
      exact ⟨zero_mem _, (bounded_poly_closure_properties_holds P.witt_polynomial_data_index_type P.witt_polynomial_data_index_type (G^[2] s) 0 0 0).2.1,
        ⟨0, isWeightedHomogeneous_zero _ _ _⟩⟩
  · obtain ⟨a, ha⟩ := h_t_mem_invariant F ((hmem F).2 hF)
    obtain ⟨c, hc⟩ : (G s)! ∣ (G^[2] s)! := Nat.factorial_dvd_factorial h_g_def
    have hle : Ideal.span (Set.range f₀) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun j => h_base_in_span (Sum.inl j))
    refine ⟨a, ?_⟩
    rw [hc, mul_pow, mul_comm ((G s)! ^ a), mul_smul]
    exact nsmul_mem (hle ha) _
  · exact ⟨q y, hqm y, ⟨(hqb y).1.trans (by omega), fun k => monotone_in_degree_ball_containment_algebraic_dependence (by omega) ((hqb y).2 k)⟩,
      h_base_in_span (Sum.inr y)⟩

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
