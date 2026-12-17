import Proofs.tower_bound_arithmetic
import Proofs.chamber_height_bounds

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial NumberField Module entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.One (lead hermite_bound_exists triangular_coefficient_exists degree_factorial_bound)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

namespace witt_vector_degree_monotone

theorem height_le_mono {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : main_estimates_and_descent g Q) (hg : g ≤ g') :
    main_estimates_and_descent g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem lattice_bound_monotone {σ : Type} {r : ℕ} {𝓛 : system_data σ r} {g g' : ℕ} (h : 𝓛.size_parameter_class g) (hg : g ≤ g') :
    𝓛.size_parameter_class g' :=
  ⟨h.1.trans hg, fun i => height_le_mono (h.2.1 i) hg, fun i => height_le_mono (h.2.2 i) hg⟩

theorem arrangement_degree_monotone {γ ι ζ φ μ κ : Type} {𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.size_parameter_class g)
    (hg : g ≤ g') :
    𝒜.size_parameter_class g' :=
  ⟨height_le_mono h.1 hg, fun j f i => height_le_mono (h.2.1 j f i) hg, fun j f =>
      height_le_mono (h.2.2.1 j f) hg,
    fun i => height_le_mono (h.2.2.2 i) hg⟩

variable {s r : ℕ} {φ R : Type} [CommRing R] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {z : elimination_variables s r φ R}

theorem predicate_degree_monotone {W T θ g g' : ℕ} (h : P.parameter_constraints_structure_lattice_approximation_construction W T θ g) (hg : g ≤ g') : P.parameter_constraints_structure_lattice_approximation_construction W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j =>
      ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩

theorem predicate_monotone_in_property_witt_vector_degree_monotone_2 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.large_parameters_hypotheses z q) : P.large_parameters_hypotheses z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩

omit [CommRing R] in
theorem predicate_quantifier_weakening {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.predicate_q_holds_on_all_constructions z q) :
    P.predicate_q_holds_on_all_constructions z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a =>
      ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩

theorem beta_coefficient_nonzero {F : Type} [Field F] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {z : elimination_variables s r φ F} {D W T e t : ℕ}
    (hz : P.tendsto_cubic_bound z D W T e t) (hu : P.large_parameters_hypotheses z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) :
        z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm

theorem card_bound_quadratic {s r K : ℕ} (hK : s + r ≤ K) : card (index_type_for_evaluation s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [index_type_for_evaluation, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith

theorem dimension_bound_inequality {K s r l D W len h_cont_diff_2 homogeneous_dynamical_system pi_form_sum Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3)
    (h_bound_38 : h_cont_diff_2 ≤ (homogeneous_dynamical_system + 1) * (s + r + 2) ^ 3)
    (h_dim_bound_2 : homogeneous_dynamical_system ≤ (W + 2) ^ (4 * K)) (h_sym : pi_form_sum + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + h_cont_diff_2 + r * (s + 1) + (s + 1 + 1) * (homogeneous_dynamical_system + 1) * (pi_form_sum + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : h_cont_diff_2 ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := h_bound_38.trans (by gcongr)
  have matrix_divisibility_implies_subspace_preservation : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have four_element_fin_vector : (s + 1 + 1) * (homogeneous_dynamical_system + 1) * (pi_form_sum + 1) ≤
      (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h_sym
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith

theorem subst_total_degree_leq_witt_vector_degree_monotone {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) =
      C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX

theorem map_subst_eq_subst_comp {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ)
      (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k)))
          (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this

theorem map_commutes_with_polynomial_family {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']
    (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (jacobian_matrix_outside_set ρ).map f = jacobian_matrix_outside_set fun i => (ρ i).map f := by
  unfold jacobian_matrix_outside_set
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

theorem witt_coefficient_monotonicity (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a : WittVector p S}
    (h : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a)
    (hc : c ≤ c') : coeff_bound_witt_vector_valuation_filtration_2 p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤
      (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)

private theorem integer_witt_vector_satisfies_condition (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (c : ℕ) (m : ℤ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w c (m : WittVector p S) :=
  witt_coefficient_monotonicity hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)

private theorem witt_vector_map_divisibility_base (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (a : WittVector p K) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1

private theorem witt_vector_approximation_mul (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a b : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a)
    (hb : coeff_bound_witt_vector_valuation_filtration_2 p K n w c' b) : coeff_bound_witt_vector_valuation_filtration_2 p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

private theorem witt_vector_approximation_finset_sum (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, coeff_bound_witt_vector_valuation_filtration_2 p K n w c (f i)) : coeff_bound_witt_vector_valuation_filtration_2 p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (coeff_bound_witt_vector_valuation_filtration_2 p K n w c)
      (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using integer_witt_vector_satisfies_condition hL (w := w) c 0) h

private theorem witt_vector_approximation_pow (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a : WittVector p S}
    (ha : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) (m : ℕ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using integer_witt_vector_satisfies_condition hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact witt_vector_approximation_mul hL ih ha

private theorem predicate_product (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, coeff_bound_witt_vector_valuation_filtration_2 p K n w (c i) (f i)) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using integer_witt_vector_satisfies_condition hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_vector_approximation_mul hL (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Span

theorem witt_vector_multivariate_polynomial_bound (hL : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K)
        (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    coeff_bound_witt_vector_valuation_filtration_2 p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * eval_split_vars_hom (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have h_homogeneous : ∀ v : γ ⊕ ι, coeff_bound_witt_vector_valuation_filtration_2 p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact witt_coefficient_monotonicity hL (witt_vector_map_divisibility_base hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : coeff_bound_witt_vector_valuation_filtration_2 p K n w (A.totalDegree : ℝ)
      (eval_split_vars_hom (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold eval_split_vars_hom
    rw [coe_eval₂Hom, eval₂_eq]
    refine witt_vector_approximation_finset_sum hL _ _ fun d hd => ?_
    refine witt_coefficient_monotonicity hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (witt_vector_approximation_mul hL (integer_witt_vector_satisfies_condition hL _ _)
          (predicate_product hL _ _ _ fun i _ => witt_vector_approximation_pow hL (h_homogeneous i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact witt_vector_approximation_mul hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA

theorem approximation_degree_monotone_witt_vector_degree_monotone_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : witt_mv_polynomial K (m + 1) (σ ⊕ ν)}
    (h : auxiliary_coefficient_divisibility_condition p m ρ θ k Q) (hk : k ≤ k') : auxiliary_coefficient_divisibility_condition p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (k : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩

end witt_vector_degree_monotone

open witt_vector_degree_monotone witt_vector_degree_monotone.parameter_constraints_structure_lattice_approximation_construction in
theorem witt_vector_module_instance_witt_vector_valuation_filtration_3 : witt_vector_degree_monotone := by
  intro sl_condition h_left_kernel_3 theta_span_submodule h_intro_31 h_piecewise intro_context h_swap_param h_intro_39 F _ _ K k L s r 𝓛 c x V A J hk algebra_map_mem hs hr hK
      h_size_param h_extra_6 left_kernel_of_one_minus_eps h_approx_bound_12
  by_contra hno
  obtain ⟨y_coord, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * y_coord := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + y_coord) + 1 := ⟨_, rfl⟩
  obtain ⟨fin_suffix, h_y_exists_4⟩ : ∃ n, n = K * (K * (10 * K + 15 + y_coord) + y_coord + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, opaque_theorem_in_namespace_Y, h_d_in_adjoin, h_kernel_bound_2, hKW, hθ, factorial_degree_bound, hB, h_lattice_bound⟩ :=
      lattice_invariant_bounds hk algebra_map_mem hs hr hK hyA hl hD hW hT h_y_exists_4
  obtain ⟨seq_E2_toM, integer_primitive⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨type_g, measurable_g⟩ : ∃ n, n = step_three (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, term_slmghy⟩ : ∃ n, n = step_three 0 2 seq_E2_toM := ⟨_, rfl⟩
  have h_affine_map_bound : type_g ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
      measurable_g ▸ (h_left_kernel_3 _).2.1 _ _
  have g2_bound : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
      term_slmghy ▸ integer_primitive ▸ (h_left_kernel_3 _).2.1 _ _
  obtain ⟨variable_inl, h_g_le_x⟩ : ∃ n, n = s + r + D + W + T + type_g + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L :=
      ⟨_, rfl⟩
  obtain ⟨gap_expression, g_plus_two_le_error⟩ : ∃ n, n = (variable_inl + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l :=
      ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) :=
          ⟨_, rfl⟩
  obtain ⟨monomial_basis_function, squared_polynomial_bound⟩ : ∃ n, n = (gap_expression + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, m_sum_le_y⟩ := dense_subring_structure_construction hk algebra_map_mem hs hr hK hyA hl hD hW h_affine_map_bound g2_bound (hT ▸ h_g_le_x) g_plus_two_le_error hY squared_polynomial_bound
  have hXC : variable_inl + 2 ≤ gap_expression := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (variable_inl + 2); rw [g_plus_two_le_error]; omega
  have hCF : gap_expression + 2 ≤ monomial_basis_function := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (gap_expression + 2); rw [squared_polynomial_bound]; omega
  have h_monomial_bound : monomial_basis_function + 2 ≤ 2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have g2_le_inl : G2 ≤ variable_inl := by rw [h_g_le_x]; omega
  have log_l_bound : 2 ^ 2 ^ L ≤ variable_inl := by rw [h_g_le_x]; omega
  have h_ht_nonneg : ∀ y : F, 0 ≤ ht y := fun y =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_log_height_sum : 0 ≤ conductor_sum c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => h_ht_nonneg _)
  have hfe : 1 ≤ height_offset F := (sl_condition F).1 ▸ ((sl_condition F).2 1).1
  have h_height_bound_le : height_offset F ≤ height_bound_function_number_field_height_approximation (2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s) F :=
    (sl_condition F).1 ▸ ((sl_condition F).2 1).2.2 _ Nat.one_le_two_pow
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (by have := ((sl_condition F).2 (2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s)).1; positivity) left_kernel_of_one_minus_eps

  have pow_pow_pos : 0 < 2 ^ 2 ^ L := by positivity
  have h_pow_pos : 0 < 2 ^ l := by positivity
  have time_height_bound : ((step_three 0 2 seq_E2_toM : ℕ) : ℝ) * (conductor_sum c + height_offset F) ≤ J := by
    refine le_trans ?_ left_kernel_of_one_minus_eps
    rw [← term_slmghy]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, h_witness⟩ := h_piecewise (2 ^ l) D
  obtain ⟨φ, hφ, P, h_lift_exists_2, h_root_intro, h_covering_property⟩ :=
      h_swap_param F K k s r D W T (r * (l - y_coord - 4)) fin_suffix seq_E2_toM 𝓛 c x V A J hk hs hK h_d_in_adjoin
    h_kernel_bound_2 hKW hθ factorial_degree_bound (integer_primitive ▸ Nat.le_add_right _ _)
                     (lattice_bound_monotone h_size_param (integer_primitive ▸ Nat.le_add_left _ _)) h_extra_6 time_height_bound h_approx_bound_12 hno
  rw [← term_slmghy] at h_root_intro
  obtain ⟨z₀, a₀, b₀, hzx, h_witt, h_tau_2, h_order, hrel, hinf, hfin, horder⟩ := h_covering_property e
  replace he : e ≤ type_g := by rw [measurable_g]; exact he
  obtain ⟨ι, hι, 𝒜, triple_sum_card_le, h𝒜, obtain_result_2, h_final_bound⟩ := intro_context s r D W T (r * (l - y_coord - 4)) e G2 variable_inl φ P 𝓛
    (predicate_degree_monotone h_root_intro g2_le_inl) (lattice_bound_monotone h_size_param log_l_bound) (by rw [h_g_le_x]; omega)
  obtain ⟨len, hlen, flat_case_split, weighted_monomial_function, h_split_result_2⟩ := h_witness s r W T (r * (l - y_coord - 4)) (2 ^ l) G2 gap_expression φ P
    (predicate_degree_monotone h_root_intro (by omega)) h_d_in_adjoin hB (by
      beta_reduce; rw [← measurable_g]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (variable_inl + 2); omega)

  have h_total_degree_bound_4 : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r),
      (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (subst_total_degree_leq_witt_vector_degree_monotone c' _).trans (h_size_param.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], monomial_basis_function < p → ∀ c', 𝒜.witt_vector_condition_witt_vector_construction p (2 ^ l + 1) monomial_basis_function len flat_case_split c' := by
    intro p _ hp c' S _ _ valid_pair_predicate E
    dsimp only
    intro hE
    have h_map_algebra : gap_expression < p := by omega
    obtain ⟨z, h_z_property, obtain_2, h_z_prop, obtain_fourth_component, h_witness_20, norm_lt_rho⟩ :=
      obtain_result_2 (WittVector p S) (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)
          (c' g)) valid_pair_predicate E hE
    obtain ⟨Q, hQa, h_q_exists_4, hq_exists⟩ := h_intro_31 p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin s) (Fin r)
        (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l y_coord (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => h_total_degree_bound_4 c' i)
          (by omega) le_rfl opaque_theorem_in_namespace_Y h_lattice_bound
    rw [Fintype.card_fin, ← hW] at hQa h_q_exists_4
    rw [← hD] at hQa
    have h_poly_ideal : T - 1 = l + K * (10 * K + 15 + y_coord) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (variable_inl + 2) ^ 20 ∧
        a = E * eval_split_vars_hom (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' g)) valid_pair_predicate A) →
        coeff_bound_witt_vector_valuation_filtration_2 p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (2 ^ l + 1) (fun o : Option ι => o.elim E valid_pair_predicate) (gap_expression : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact witt_coefficient_monotonicity theta_span_submodule (witt_vector_multivariate_polynomial_bound theta_span_submodule p _ _ c' valid_pair_predicate E A') (by omega)
    have h_witt_eval_idiom : witt_vector_eval_hom p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z.x (jacobian_matrix_outside_set fun i => subst c' (𝓛.ρ i)) =
        eval z.x (jacobian_matrix_outside_set fun i => subst
            (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [witt_vector_eval_hom, coe_eval₂Hom, eval₂_eq_eval_map, map_commutes_with_polynomial_family, map_subst_eq_subst_comp]
    have hc := h_split_result_2 p h_map_algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E valid_pair_predicate) (fun i => (h_total_degree_bound_4 c' i).trans (by omega)) hQa
      (approximation_degree_monotone_witt_vector_degree_monotone_3 h_q_exists_4 (by omega)) (by rw [h_poly_ideal]; exact hq_exists) h_z_property
      (predicate_monotone_in_property_witt_vector_degree_monotone_2 (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) obtain_2)
      (by obtain ⟨h1, a', h2, h3⟩ := h_z_prop; rw [h_witt_eval_idiom]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (predicate_quantifier_weakening hq obtain_fourth_component) monomial_basis_function (by omega)
    have e1 : kernel_eval_map (fun i => (subst c' (𝓛.ρ i)).map
        (WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S))) z =
        fun i => eval_split_vars_hom (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' g)) valid_pair_predicate
            (𝒜.ρ i) := by
      funext i; simp only [map_subst_eq_subst_comp]; exact norm_lt_rho i
    have one_le_exp_beta := fun j f => (h_witness_20 j f).1
    have h_norm_sq_2 : ∀ j f, P.indicator_map z j f = fun i =>
        E * eval_split_vars_hom (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c' g)) valid_pair_predicate
            (𝒜.z j f i) :=
      fun j f => funext (h_witness_20 j f).2
    rw [e1] at hc
    simp only [one_le_exp_beta, h_norm_sq_2] at hc
    simpa only [add_tsub_cancel_right] using hc

  rw [← term_slmghy] at h_witt h_order
  obtain ⟨t, helper_prop_in_P, hD0, h_bound_g2_j, h_final_bound_3⟩ := h_final_bound F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) h_witt h_tau_2
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using h_extra_6.h_det_ne_zero_3) h_order
  have h_sum_bound_17 : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (index_type_for_evaluation s r) + 1) ≤ Y := by
    have := dimension_bound_inequality hK hY hlen triple_sum_card_le h_lift_exists_2 (card_bound_quadratic (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have h_option_equiv_eq : (G2 : ℝ) ≤ monomial_basis_function := by exact_mod_cast (by omega : G2 ≤ monomial_basis_function)
  refine h_intro_39 𝓛.γ ι (index_type_for_evaluation s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜
      (2 ^ l + 1) len Y monomial_basis_function flat_case_split
    (Nat.succ_pos _) h_sum_bound_17 (by omega) (by have := h_size_param.1; omega)
        (arrangement_degree_monotone h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i =>
        (helper_prop_in_P i).trans (mul_le_mul_of_nonneg_right h_option_equiv_eq j_squared_eq_neg_one)) hD0 ?_
    (fun i => (h_final_bound_3 i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((monomial_basis_function : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((sl_condition F).2 _).2.2 _ m_sum_le_y
    refine le_trans ?_ left_kernel_of_one_minus_eps
    have h3 : 0 ≤ conductor_sum c + height_bound_function_number_field_height_approximation ((Y + 2) ^ 10 ^ 20) F :=
        add_nonneg h_log_height_sum (by linarith [((sl_condition F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (h_bound_g2_j j f).1
    rw [h, zero_div] at this
    exact beta_coefficient_nonzero h_witt h_tau_2 j f this.symm
  · intro j w i; rw [(h_bound_g2_j j _).2 i]; exact hinf j w i
  · intro j w i; rw [(h_bound_g2_j j _).2 i]; exact hfin j w i
  · intro i _
    have h_sum_elim_eq : (fun f => eval_split_vars_hom c t (𝒜.β (flat_case_split i) f) / eval_split_vars_hom c t 𝒜.D) = z₀.β (flat_case_split i) :=
        funext fun f => (h_bound_g2_j _ f).1
    rw [h_sum_elim_eq]
    exact horder (flat_case_split i) fun j' h => weighted_monomial_function i j' h

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V.four_distinct_indices

private lemma nat_lt_double_exp (m : ℕ) : m < 2 ^ 2 ^ m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private lemma exp_bound_inequality_witt_vector_valuation_filtration_3 (g d b X : ℕ) (hg : g ≤ (d + b + 2) ^ X) (hb : d + 2 ≤ b)
    (hX : 1 ≤ X) : g + 2 ≤ (4 * b) ^ X := by
  have h1 : (d + b + 2) ^ X ≤ (2 * b) ^ X := Nat.pow_le_pow_left (by omega) X
  have h2 : 2 ≤ (2 * b) ^ X :=
    calc 2 ≤ (2 * b) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 * b) ^ X := Nat.pow_le_pow_right (by omega) hX
  have h3 : 2 ≤ 2 ^ X :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have h4 : (4 * b) ^ X = 2 ^ X * (2 * b) ^ X := by rw [← mul_pow]; ring_nf
  rw [h4]
  nlinarith

private lemma truncated_lemma (m d k : ℕ) (hm : 1 ≤ m) :
    (2 ^ m + 2) * ((d + 11) ^ k * (d + 3)) ≤ 2 ^ (m + (k + 2) * (d + 11)) := by
  have e1 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]; omega
  have e2 : (d + 11) ^ k ≤ 2 ^ (k * (d + 11)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul' 2 k (d + 11)).symm
  have eval_rename_sum_inr_eq_aeval_map : d + 3 ≤ 2 ^ (d + 11) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n := d + 11)).le
  calc (2 ^ m + 2) * ((d + 11) ^ k * (d + 3))
      ≤ 2 ^ (m + 1) * (2 ^ (k * (d + 11)) * 2 ^ (d + 11)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 eval_rename_sum_inr_eq_aeval_map)
    _ = 2 ^ (m + 1 + k * (d + 11) + (d + 11)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (m + (k + 2) * (d + 11)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma tower_bound_witt_vector_valuation_filtration_3 (hF : good_function_property_number_field_approximation_and_witt_vectors) (d L : ℕ) :
    tower_level_definition d L ≤ (d + 2 ^ 2 ^ (L + 8 * (d + 3)) + 2) ^ ((d + 11) ^ 1458) := by
  have h := (hF d).2.1 (9 ^ 3) (2 ^ 2 ^ (L + 8 * (d + 3)))
  rw [show 2 * 9 ^ 3 = 1458 by norm_num] at h
  exact h

theorem growth_hierarchy_implies_tower_bound : implies_witt_vector_valuation_filtration_3_4 := by
  intro hF d L
  have hB : d + 2 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    le_trans (by omega) (nat_lt_double_exp (L + 8 * (d + 3))).le
  have hX : ∀ k, 1 ≤ (d + 11) ^ k := fun k => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := exp_bound_inequality_witt_vector_valuation_filtration_3 _ _ _ _ (tower_bound_witt_vector_valuation_filtration_3 hF d L) hB (hX 1458)
  have h4 : 4 * 2 ^ 2 ^ (L + 8 * (d + 3)) = 2 ^ (2 ^ (L + 8 * (d + 3)) + 2) := by
    rw [pow_add]; ring
  have sieve_nonzero_cond : L + 8 * (d + 3) + (1458 + 2) * (d + 11) = L + step_increment_witt_vector_valuation_filtration_3 d := by
    simp only [step_increment_witt_vector_valuation_filtration_3]; omega
  calc (tower_level_definition d L + 2) ^ (d + 3)
      ≤ ((4 * 2 ^ 2 ^ (L + 8 * (d + 3))) ^ ((d + 11) ^ 1458)) ^ (d + 3) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ (L + 8 * (d + 3)) + 2) * ((d + 11) ^ 1458 * (d + 3))) := by
        rw [h4, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3) + (1458 + 2) * (d + 11)) :=
        Nat.pow_le_pow_right (by norm_num) (truncated_lemma _ d 1458 (by omega))
    _ = 2 ^ 2 ^ (L + step_increment_witt_vector_valuation_filtration_3 d) := by rw [sieve_nonzero_cond]

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.field_jacobian_criterion_main
open diophantine_approximation_height_bounds (ht)

namespace height_power_bounds

private theorem ht_nonneg_height_degree_bounds_3 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem vector_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ conductor_sum c := by
  unfold conductor_sum
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c j)]

private theorem power_bound_inequality_height_power_bounds_3 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem tower_level_double_exponential_bound (h_pos_zero_two : tower_self_le_proposition) (d L : ℕ) : 2 ^ 2 ^ L ≤ tower_level_definition d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (h_pos_zero_two d _)

end height_power_bounds

open height_power_bounds in
theorem power_bound_module_instance : height_power_bounds := by
  intro _ hnext h_equiv h_pos_zero_two h_log_house_bound_2 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize h_jacobian_nonvanishing hL
      h_extra_11 h_height_error_eq
  have hrel : height_bound_exists_diophantine_approximation_framework_2 (tower_level_definition d L) (tower_level_definition d L * conductor_sum c)
      (charpoly_coeff_vector k d x₀ ∘ 𝓛.e) :=
    h_equiv k F d n L x₀ 𝓛 c hd h0 h1 hsize h_jacobian_nonvanishing (by omega) hL h_extra_11 h_height_error_eq
  obtain ⟨witness_and_props, c', hsz', hst', hs', h_approx_bound_12⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (tower_level_double_exponential_bound h_pos_zero_two d L) hsize) h_jacobian_nonvanishing hrel
  refine ⟨witness_and_props, c', by omega, hmono _ _ witness_and_props _ _ (h_log_house_bound_2 d L) hsz', hst', ?_⟩
  exact h_approx_bound_12.trans (power_bound_inequality_height_power_bounds_3 _ d (vector_height_nonneg c))

end bounded_height_framework.witt_vector_valuation_filtration

end
