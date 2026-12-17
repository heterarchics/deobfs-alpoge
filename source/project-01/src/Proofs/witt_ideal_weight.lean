import Proofs.witt_vector_truncation_ideal

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)

section section_start_2_2
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]

private def witt_p_weight (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : spanning_communicator_condition dep) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) a

private def witt_algebra_eval_map (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    computable_with_exp_bound K dep →ₐ[K] Polynomial (computable_with_exp_bound K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)

private def alg_indep_generators (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    valuation_ring_structure p ν (computable_with_exp_bound K fun _ : ν ⊕ ν => m + 1) :=
  fun i => teichm_ller_lift p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + teichm_ller_lift p (fun _ : ν ⊕ ν => m + 1) K (.inr i)

private def variable_split_equiv (m : ℕ) (K σ ν : Type) [Field K] :
    (computable_with_exp_bound K fun _ : ν ⊕ ν => m + 1) →ₐ[K] computable_with_exp_bound (computable_with_exp_bound K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩

omit [Fact p.Prime] in
private theorem times_p_eq_weight [Fact p.Prime] {κ : Type} (a : spanning_communicator_condition fun _ : κ => m + 1) :
    degree_2 p 1 a * (p : ℝ) ^ m = witt_p_weight p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [degree_2, Finsupp.weight_apply, witt_p_weight, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have ratio_le_sum_cross : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [adjugate_times_eval, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp

private theorem support_weight_bounds {κ : Type} {t k : ℕ} {M : computable_with_exp_bound K fun _ : κ => m + 1}
    (hM : M ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) K 1 k)
    {a : spanning_communicator_condition fun _ : κ => m + 1} (ha : a ∈ M.support) :
    t * p ^ m ≤ witt_p_weight p _ a ∧ witt_p_weight p _ a ≤ k * p ^ m := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h1 : (t : ℝ) ≤ degree_2 p 1 a := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).1) ha
  have h2 : degree_2 p 1 a ≤ k := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).2) ha
  have e := times_p_eq_weight (p := p) a
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [e] at this
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [e] at this
    exact_mod_cast this

private theorem monomial_in_ideal_intersection {κ : Type} {k : ℕ} {a : spanning_communicator_condition fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ witt_p_weight p _ a) (h2 : witt_p_weight p _ a ≤ k * p ^ m) :
    monomial a c ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := times_p_eq_weight (p := p) a
  have h_coeff_eq_13 : (1 : ℝ) * (p : ℝ) ^ m ≤ degree_2 p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : degree_2 p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h_coeff_eq_13 hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos

omit [Fact p.Prime] in
private theorem eval_map_monomial {κ : Type} {dep : κ → ℕ} (b : spanning_communicator_condition dep) (c : K) :
    witt_algebra_eval_map p K dep (monomial b c) =
      Polynomial.monomial (witt_p_weight p dep b) (monomial b c) := by
  classical
  rw [witt_algebra_eval_map, aeval_monomial, monomial_eq, witt_p_weight, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem eval_map_coeff_extract {κ : Type} {dep : κ → ℕ} (P : computable_with_exp_bound K dep) (e : ℕ)
    (a : spanning_communicator_condition dep) :
    ((witt_algebra_eval_map p K dep P).coeff e).coeff a = if witt_p_weight p dep a = e then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [eval_map_monomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : witt_p_weight p dep b = e <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem teichmuller_map_identity_witt_vector_valuation_filtration_3 {κ : Type} (dep : κ → ℕ) (l : κ) :
    WittVector.map (witt_algebra_eval_map p K dep).toRingHom (teichm_ller_lift p dep K l) =
      WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (teichm_ller_lift p dep K l) := by
  ext n
  rw [valuation_weight_filtration.teichmuller_times_witt_coeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, witt_algebra_eval_map]
    erw [aeval_X]
  · simp

private theorem coeff_weighted_homogeneity_of_sum {κ : Type} (dep : κ → ℕ) (l l' : κ) (j : ℕ) :
    IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2)
      ((teichm_ller_lift p dep K l + teichm_ller_lift p dep K l').coeff j) (p ^ j) := by
  intro b hb
  have key : witt_algebra_eval_map p K dep ((teichm_ller_lift p dep K l + teichm_ller_lift p dep K l').coeff j) =
      Polynomial.monomial (p ^ j) ((teichm_ller_lift p dep K l + teichm_ller_lift p dep K l').coeff j) := by
    have h := WittVector.map_coeff (witt_algebra_eval_map p K dep).toRingHom (teichm_ller_lift p dep K l + teichm_ller_lift p dep K l') j
    rw [map_add, teichmuller_map_identity_witt_vector_valuation_filtration_3, teichmuller_map_identity_witt_vector_valuation_filtration_3, ← mul_add, ← map_add,
      valuation_weight_filtration.teichmuller_times_witt_coeff, WittVector.map_coeff] at h
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact h.symm
  have h := eval_map_coeff_extract (p := p) ((teichm_ller_lift p dep K l + teichm_ller_lift p dep K l').coeff j)
    (witt_p_weight p dep b) b
  rw [key, Polynomial.coeff_monomial, if_pos rfl] at h
  by_contra kernel_nonzero
  rw [if_neg fun h' => kernel_nonzero (h'.symm)] at h
  exact hb (by simpa using h.symm)

private theorem ev_monomial_weighted_homogeneity {ν : Type} (a : spanning_communicator_condition fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (alg_indep_generators p m K ν) (monomial a c)) (witt_p_weight p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, witt_p_weight, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (coeff_weighted_homogeneity_of_sum _ _ _ _).pow _

private theorem ev_support_weight_match {ν : Type} {M : local_chart_data_theta_series_lie_algebra K (m + 1) ν}
    {b : spanning_communicator_condition fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (alg_indep_generators p m K ν) M).support) :
    ∃ a ∈ M.support, witt_p_weight p _ b = witt_p_weight p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, ev_monomial_weighted_homogeneity a _ kernel_nonzero⟩

private theorem frobenius_decomposition_monomial_one {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : spanning_communicator_condition fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1) (a : spanning_communicator_condition fun _ : ν => m + 1),
      variable_split_equiv m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      witt_p_weight p _ b = witt_p_weight p _ a + ∑ i, iterated_power_tower_bounded_height_finiteness p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [witt_p_weight, iterated_power_tower_bounded_height_finiteness]⟩ ?_
  rintro ⟨⟨i | i, j⟩, ratio_le_sum_cross⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), ratio_le_sum_cross⟩ n + a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, variable_split_equiv]
      erw [aeval_X]
      dsimp only
      rw [← map_pow, C_mul_monomial]
      erw [← monomial_single_add]
    · simp only [witt_p_weight, map_add] at hw ⊢
      rw [hw]
      erw [Finsupp.weight_single, Finsupp.weight_single]
      simp only [smul_eq_mul]
      ring
  · refine ⟨Finsupp.single ⟨(.inr i, j), ratio_le_sum_cross⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, variable_split_equiv]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [witt_p_weight, iterated_power_tower_bounded_height_finiteness, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : tree_node_tree_pullback_submodule (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), ratio_le_sum_cross⟩ n) =
          if i = i' then n * p ^ j else 0 := by
        intro i'
        erw [Finsupp.weight_single]
        by_cases h' : i = i'
        · subst h'; simp
        · simp [h']
      erw [Finsupp.weight_single, Finset.sum_congr rfl fun i' _ => hs i', Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      simp only [smul_eq_mul]
      ring

private theorem frobenius_decomposition_monomial {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : spanning_communicator_condition fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1) (a : spanning_communicator_condition fun _ : ν => m + 1),
      variable_split_equiv m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      witt_p_weight p _ b = witt_p_weight p _ a + ∑ i, iterated_power_tower_bounded_height_finiteness p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := frobenius_decomposition_monomial_one (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : computable_with_exp_bound K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem frobenius_coeff_bounded_witt_vector_valuation_filtration_3 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : local_chart_data_theta_series_lie_algebra K (m + 1) ν}
    (hM : M ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 k)
    (I : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, iterated_power_tower_bounded_height_finiteness p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (variable_split_equiv m K σ ν (ev K _ (alg_indep_generators p m K ν) M)).coeff I ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (alg_indep_generators p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := frobenius_decomposition_monomial (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with complex_structure_sq
  · subst complex_structure_sq
    obtain ⟨a', ha', hwa⟩ := ev_support_weight_match (p := p) hb
    obtain ⟨h1, h2⟩ := support_weight_bounds hM ha'
    have e1 : witt_p_weight p _ a + ∑ i, iterated_power_tower_bounded_height_finiteness p I' (Sum.inr i) = witt_p_weight p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, iterated_power_tower_bounded_height_finiteness p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact monomial_in_ideal_intersection _ (by omega) (by omega)
  · exact Submodule.zero_mem _

private theorem witt_vector_add_coeff_congr {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have h_bound_109 : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, h_bound_109])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

end section_start_2_2

theorem witt_vector_ring_instance : coefficient_membership_from_multiplicity := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (computable_with_exp_bound K fun _ : ν ⊕ ν => m + 1) →ₐ[K] computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (variable_split_equiv m K σ ν) with hχ
  have h_sum_elim_eq : ∀ v : tree_node_tree_pullback_submodule fun _ : ν => m + 1,
      χ ((alg_indep_generators p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((alg_indep_generators p m K ν i).coeff j) =
      (WittVector.map C (r i) + teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((alg_indep_generators p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (alg_indep_generators p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, alg_indep_generators, map_add]
    refine witt_vector_add_coeff_congr j (fun j' h_coeff_congr => ?_) (fun j' h_coeff_congr => ?_)
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff, WittVector.map_coeff]
      simp only [teichm_ller_lift, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, variable_split_equiv]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply, map_C, ev]
      erw [aeval_X]
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff]
      simp only [teichm_ller_lift, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, variable_split_equiv]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply]
      erw [map_X]
  have key : ev K (fun _ : ν => m + 1)
      (fun i => WittVector.map C (r i) + teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M =
      χ (ev K (fun _ : ν => m + 1) (alg_indep_generators p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext h_sum_elim_eq]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (frobenius_coeff_bounded_witt_vector_valuation_filtration_3 hM I hI)

end bounded_height_framework_2.witt_vector_valuation_filtration
