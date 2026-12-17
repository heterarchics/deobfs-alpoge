import Proofs.witt_vector_valuation_level
import Proofs.weighted_filtration_homogeneous

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem finrank_restrict_support_eq_ncard_diophantine_approximation_bounds_3 {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

def witt_shift_embedding (n : ℕ) (u : tree_node_tree_pullback_submodule (fun _ : Unit => n)) : tree_node_tree_pullback_submodule (const_dep_two n) := ⟨(0, u.1.2), u.2⟩

theorem witt_shift_embedding_injective (n : ℕ) : Function.Injective (witt_shift_embedding n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : tree_node_tree_pullback_submodule (const_dep_two n) => v.1.2) h
  subst this
  rfl

theorem coeff_of_witt_polynomial_liouville_witt_cardinality {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    (u : tree_node_tree_pullback_submodule (fun _ : Unit => n)) :
    (teichm_ller_lift p (const_dep_two n) K 0).coeff u.1.2 = X (witt_shift_embedding n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : computable_with_exp_bound K (const_dep_two n)) else 0) = _
  exact dif_pos u.2

theorem monomial_in_filtered_set {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : grid_index_type (const_dep_two n)) (ha : t ≤ field_extension_degree p fin_two_indicator a) :
    monomial a (1 : K) ∈ ideal_from_witt_vector_evaluation p K (const_dep_two n) n (teichm_ller_lift p (const_dep_two n) K 0) t := by
  classical
  set b : grid_index_type (fun _ : Unit => n) :=
    Finsupp.comapDomain (witt_shift_embedding n) a (fun _ _ _ _ h => witt_shift_embedding_injective n h) with b_def_3
  set m : grid_index_type (const_dep_two n) := Finsupp.mapDomain (witt_shift_embedding n) b with h_m_def
  have hm : ∀ u, m (witt_shift_embedding n u) = a (witt_shift_embedding n u) := fun u => by
    rw [h_m_def]
    have h1 : Finsupp.mapDomain (witt_shift_embedding n) b (witt_shift_embedding n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (witt_shift_embedding_injective n) b u
    rw [h1, b_def_3]
    rfl
  have hrange : ∀ v : tree_node_tree_pullback_submodule (const_dep_two n), v.1.1 = 0 → ∃ u, witt_shift_embedding n u = v := fun v boolean_component_weight =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext boolean_component_weight.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases boolean_component_weight : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v boolean_component_weight
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (witt_shift_embedding n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact boolean_component_weight rfl)
      rw [h_m_def, h0]
      exact Nat.zero_le _
  have pairing_multilinear_eq : field_extension_degree p fin_two_indicator m = field_extension_degree p 1 b := by
    rw [h_m_def]
    simp only [field_extension_degree, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i : tree_node_tree_pullback_submodule (const_dep_two n)) (c : ℕ) => c • (fin_two_indicator i.1.1 * monomial_weight p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [fin_two_indicator, witt_shift_embedding, monomial_weight, const_dep_two])
  have h_pairing_vanishes : field_extension_degree p fin_two_indicator (a - m) = 0 := by
    simp only [field_extension_degree, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases boolean_component_weight : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v boolean_component_weight
      simp [hm u]
    · simp [fin_two_indicator, boolean_component_weight]
  have hb : t ≤ field_extension_degree p 1 b := by
    have bound_add_diophantine_approximation_bounds_7 : field_extension_degree p fin_two_indicator ((a - m) + m) = field_extension_degree p fin_two_indicator (a - m) + field_extension_degree p fin_two_indicator m := by
      simp only [field_extension_degree, map_add]
    rw [tsub_add_cancel_of_le hle] at bound_add_diophantine_approximation_bounds_7
    linarith
  have hgen : monomial m (1 : K) ∈ ideal_from_witt_vector_evaluation p K (const_dep_two n) n (teichm_ller_lift p (const_dep_two n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, h_m_def, monomial_eq, C_1,
        one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (coeff_of_witt_polynomial_liouville_witt_cardinality u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h

theorem support_bounded_implies_in_filtered_set {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : computable_with_exp_bound K (const_dep_two n)) (hQ : ∀ a ∈ Q.support, t ≤ field_extension_degree p fin_two_indicator a) :
    Q ∈ ideal_from_witt_vector_evaluation p K (const_dep_two n) n (teichm_ller_lift p (const_dep_two n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
      (monomial_in_filtered_set (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

theorem pigeonhole_witt_vector_existence {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → computable_with_exp_bound K (const_dep_two n) →ₐ[K] computable_with_exp_bound K (const_dep_two n)) (l : Fin d → WittVector p (computable_with_exp_bound K (const_dep_two n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (total_coeff_degree : ∀ i (Q : computable_with_exp_bound K (const_dep_two n)), Q ∈ weight_eq_submodule p (const_dep_two n) K 1 e → σ i Q ∈ weight_eq_submodule p (const_dep_two n) K 1 e)
    (house_pow_le_pow_house : ∀ i (Q : computable_with_exp_bound K (const_dep_two n)), Q ∈ ideal_from_witt_vector_evaluation p K (const_dep_two n) n (teichm_ller_lift p (const_dep_two n) K 0) ν →
      σ i Q ∈ ideal_from_witt_vector_evaluation p K (const_dep_two n) n (l i) ν)
    (h : d * (valuation_level_set_liouville_witt_cardinality p n e ν).ncard < (valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard) :
    ∃ Q : computable_with_exp_bound K (const_dep_two n), Q ≠ 0 ∧ Q ∈ weight_eq_submodule p (const_dep_two n) K 1 e ∧ ∀ i, Q ∈ ideal_from_witt_vector_evaluation p K (const_dep_two n) n
        (l i) ν := by
  classical
  have hfin : (valuation_level_set_diophantine_approximation_bounds_3 p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(valuation_level_set_diophantine_approximation_bounds_3 p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(weight_eq_submodule p (const_dep_two n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (valuation_level_set_diophantine_approximation_bounds_3 p n e))
  have hWr : Module.finrank K ↥(weight_eq_submodule p (const_dep_two n) K 1 e) = (valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard :=
    finrank_restrict_support_eq_ncard_diophantine_approximation_bounds_3 (valuation_level_set_diophantine_approximation_bounds_3 p n e)
  have hcard : (valuation_level_set_diophantine_approximation_bounds_3 p n e \ valuation_level_set_liouville_witt_cardinality p n e ν).ncard + (valuation_level_set_liouville_witt_cardinality p n e ν).ncard =
      (valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have h_mul_in_ideal : restrictSupport K (valuation_level_set_diophantine_approximation_bounds_3 p n e \ valuation_level_set_liouville_witt_cardinality p n e ν) ≤ weight_eq_submodule p (const_dep_two n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (grid_index_type (const_dep_two n))) ⊆ valuation_level_set_diophantine_approximation_bounds_3 p n e \ valuation_level_set_liouville_witt_cardinality p n e ν := hQ
    exact (show (↑Q.support : Set (grid_index_type (const_dep_two n))) ⊆ valuation_level_set_diophantine_approximation_bounds_3 p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (computable_with_exp_bound K (const_dep_two n)) := fun i =>
    (restrictSupport K (valuation_level_set_diophantine_approximation_bounds_3 p n e \ valuation_level_set_liouville_witt_cardinality p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ weight_eq_submodule p (const_dep_two n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact total_coeff_degree i Q (h_mul_in_ideal hQ)
  have u_r_nonneg : ∀ i, Module.finrank K ↥(U i) = (valuation_level_set_diophantine_approximation_bounds_3 p n e \ valuation_level_set_liouville_witt_cardinality p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (finrank_restrict_support_eq_ncard_diophantine_approximation_bounds_3 _)
  have q_in_ideal_eval : ∀ i, ∀ Q ∈ U i, Q ∈ ideal_from_witt_vector_evaluation p K (const_dep_two n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine house_pow_le_pow_house i Q (support_bounded_implies_in_filtered_set Q fun a ha => ?_)
    have hs : (↑Q.support : Set (grid_index_type (const_dep_two n))) ⊆ valuation_level_set_diophantine_approximation_bounds_3 p n e \ valuation_level_set_liouville_witt_cardinality p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(weight_eq_submodule p (const_dep_two n) K 1 e) ≤
      Module.finrank K ↥(weight_eq_submodule p (const_dep_two n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card *
          (valuation_level_set_liouville_witt_cardinality p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : weight_eq_submodule p (const_dep_two n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = weight_eq_submodule p (const_dep_two n) K 1 e :=
        by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : weight_eq_submodule p (const_dep_two n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
        (weight_eq_submodule p (const_dep_two n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(weight_eq_submodule p (const_dep_two n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (weight_eq_submodule p (const_dep_two n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((weight_eq_submodule p (const_dep_two n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(weight_eq_submodule p (const_dep_two n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := u_r_nonneg i
    generalize s.card * (valuation_level_set_liouville_witt_cardinality p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have kernel_nonzero : (weight_eq_submodule p (const_dep_two n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (valuation_level_set_liouville_witt_cardinality p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, h_log_height_nonneg_2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, h_log_height_nonneg_2, hQ.1, fun i => q_in_ideal_eval i Q (hQ.2 i)⟩

theorem uniform_pigeonhole_witt_vector (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (valuation_level_set_liouville_witt_cardinality p n e ν).ncard < (valuation_level_set_diophantine_approximation_bounds_3 p n e).ncard) :
        witt_vector_existence_property n d e ν := by
  intro p _ α β hprim
  choose σ hinj total_coeff_degree house_pow_le_pow_house using fun i => witt_frobenius_extension_property_theorem p n (α i) (β i) (hprim i)
  exact pigeonhole_witt_vector_existence σ (fun i => witt_vector_pair_product p n (α i) (β i)) hinj
      (fun i Q hQ => total_coeff_degree i e Q hQ)
    (fun i Q hQ => house_pow_le_pow_house i ν Q hQ) (h p)

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
