import Proofs.witt_vector_truncation_valuation
import Proofs.iterated_map_product_bound
import Proofs.chamber_height_bounds

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

section section_start_2_2
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]

private def witt_p_weight (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : grid_index_type dep) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) a

private def witt_algebra_eval_map (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    computable_with_exp_bound K dep →ₐ[K] Polynomial (computable_with_exp_bound K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)

private def eval_map_with_constants (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    tree_lift_data p ν (computable_with_exp_bound K fun _ : ν ⊕ ν => m + 1) :=
  fun i => teichm_ller_lift p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + teichm_ller_lift p (fun _ : ν ⊕ ν => m + 1) K (.inr i)

private def variable_split_equiv (m : ℕ) (K σ ν : Type) [Field K] :
    (computable_with_exp_bound K fun _ : ν ⊕ ν => m + 1) →ₐ[K] computable_with_exp_bound (computable_with_exp_bound K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩

omit [Fact p.Prime] in
private theorem times_p_eq_weight [Fact p.Prime] {κ : Type} (a : grid_index_type fun _ : κ => m + 1) :
    degree_2 p 1 a * (p : ℝ) ^ m = witt_p_weight p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [degree_2, Finsupp.weight_apply, witt_p_weight, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have boolean_component_weight : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [monomial_weight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp

private theorem support_weight_bounds {κ : Type} {t k : ℕ} {M : computable_with_exp_bound K fun _ : κ => m + 1}
    (hM : M ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) K 1 k)
    {a : grid_index_type fun _ : κ => m + 1} (ha : a ∈ M.support) :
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

private theorem monomial_in_ideal_intersection {κ : Type} {k : ℕ} {a : grid_index_type fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ witt_p_weight p _ a) (h2 : witt_p_weight p _ a ≤ k * p ^ m) :
    monomial a c ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := times_p_eq_weight (p := p) a
  have h_coeff_eq_4 : (1 : ℝ) * (p : ℝ) ^ m ≤ degree_2 p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : degree_2 p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h_coeff_eq_4 hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos

omit [Fact p.Prime] in
private theorem eval_map_monomial {κ : Type} {dep : κ → ℕ} (b : grid_index_type dep) (c : K) :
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
private theorem coeff_extraction_formula_witt_vector_valuation_filtration_3 {κ : Type} {dep : κ → ℕ} (P : computable_with_exp_bound K dep) (e : ℕ)
    (a : grid_index_type dep) :
    ((witt_algebra_eval_map p K dep P).coeff e).coeff a = if witt_p_weight p dep a =
        e then P.coeff a else 0 := by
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
  have h := coeff_extraction_formula_witt_vector_valuation_filtration_3 (p := p) ((teichm_ller_lift p dep K l + teichm_ller_lift p dep K l').coeff j)
    (witt_p_weight p dep b) b
  rw [key, Polynomial.coeff_monomial, if_pos rfl] at h
  by_contra kernel_nonzero
  rw [if_neg fun h' => kernel_nonzero (h'.symm)] at h
  exact hb (by simpa using h.symm)

private theorem ev_monomial_weighted_homogeneity {ν : Type} (a : grid_index_type fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (eval_map_with_constants p m K ν) (monomial a c)) (witt_p_weight p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, witt_p_weight, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (coeff_weighted_homogeneity_of_sum _ _ _ _).pow _

private theorem ev_support_weight_match {ν : Type} {M : witt_mv_polynomial K (m + 1) ν}
    {b : grid_index_type fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (eval_map_with_constants p m K ν) M).support) :
    ∃ a ∈ M.support, witt_p_weight p _ b = witt_p_weight p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, ev_monomial_weighted_homogeneity a _ kernel_nonzero⟩

private theorem frobenius_decomposition_monomial_one {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : grid_index_type fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : grid_index_type fun _ : σ ⊕ ν => m + 1) (a : grid_index_type fun _ : ν => m + 1),
      variable_split_equiv m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      witt_p_weight p _ b = witt_p_weight p _ a + ∑ i, level_weight p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [witt_p_weight, level_weight]⟩ ?_
  rintro ⟨⟨i | i, j⟩, boolean_component_weight⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), boolean_component_weight⟩ n + a, ?_, ?_⟩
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
  · refine ⟨Finsupp.single ⟨(.inr i, j), boolean_component_weight⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, variable_split_equiv]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [witt_p_weight, level_weight, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : tree_node_tree_pullback_submodule (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), boolean_component_weight⟩ n) =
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
    (b : grid_index_type fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : grid_index_type fun _ : σ ⊕ ν => m + 1) (a : grid_index_type fun _ : ν => m + 1),
      variable_split_equiv m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      witt_p_weight p _ b = witt_p_weight p _ a + ∑ i, level_weight p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := frobenius_decomposition_monomial_one (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : computable_with_exp_bound K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem frobenius_coeff_bounded_witt_vector_valuation_filtration_3 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : witt_mv_polynomial K (m + 1) ν}
    (hM : M ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 k)
    (I : grid_index_type fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, level_weight p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (variable_split_equiv m K σ ν (ev K _ (eval_map_with_constants p m K ν) M)).coeff I ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (eval_map_with_constants p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := frobenius_decomposition_monomial (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with complex_structure_sq
  · subst complex_structure_sq
    obtain ⟨a', ha', hwa⟩ := ev_support_weight_match (p := p) hb
    obtain ⟨h1, h2⟩ := support_weight_bounds hM ha'
    have e1 : witt_p_weight p _ a + ∑ i, level_weight p I' (Sum.inr i) = witt_p_weight p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, level_weight p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact monomial_in_ideal_intersection _ (by omega) (by omega)
  · exact Submodule.zero_mem _

private theorem witt_vector_add_coeff_congr {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have h_bound_34 : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, h_bound_34])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

end section_start_2_2

theorem coefficient_membership_from_multiplicity_holds : coefficient_membership_from_multiplicity := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (computable_with_exp_bound K fun _ : ν ⊕ ν => m + 1) →ₐ[K] computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (variable_split_equiv m K σ ν) with hχ
  have h_sum_elim_eq : ∀ v : tree_node_tree_pullback_submodule fun _ : ν => m + 1,
      χ ((eval_map_with_constants p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff
            v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((eval_map_with_constants p m K ν i).coeff j) =
      (WittVector.map C (r i) + teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((eval_map_with_constants p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (eval_map_with_constants p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, eval_map_with_constants, map_add]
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
      χ (ev K (fun _ : ν => m + 1) (eval_map_with_constants p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext h_sum_elim_eq]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (frobenius_coeff_bounded_witt_vector_valuation_filtration_3 hM I hI)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace witt_filtration_norm_bounds

private lemma submodule_product_monotone_witt_filtration_norm_bounds_3 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma norm_submultiplicative_witt_filtration_norm_bounds (hS : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    witt_vector_weight_submodule p K n w a * witt_vector_weight_submodule p K n w b ≤ witt_vector_weight_submodule p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma norm_submodule_bound (hS : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * witt_vector_weight_submodule p K n w a * witt_vector_weight_submodule p K n w b ≤ A * witt_vector_weight_submodule p K n w c := by
  rw [mul_assoc]
  exact submodule_product_monotone_witt_filtration_norm_bounds_3 le_rfl ((norm_submultiplicative_witt_filtration_norm_bounds hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma norm_sup_removes_scalar (hS : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * witt_vector_weight_submodule p K n w a ⊔ R ≤ (A ⊔ R) * witt_vector_weight_submodule p K n w a := by
  refine sup_le (submodule_product_monotone_witt_filtration_norm_bounds_3 le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx)
      ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma predicate_monotone_real_bound (hS : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : coeff_bound_witt_vector_valuation_filtration_2 p K n w c a) (hc : c ≤ c') : coeff_bound_witt_vector_valuation_filtration_2 p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma pow10_pow5_bound {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤
    a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma pow5_product_bound {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a)
    (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := pow10_pow5_bound ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end witt_filtration_norm_bounds

open witt_filtration_norm_bounds in
theorem main_theorem_holds_3 : witt_filtration_norm_bounds := by
  intro hS hU hW hTop hCS h_finite_dim p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc
      hΓ hk h_last_component_2
    hj₁ h_covering
  set R := rank_submodule p m k ρ z
  set J := witt_vector_weight_submodule p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have h_coset_prop : ∀ I' : grid_index_type fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, level_weight p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (edge_point p m z.x (P.scaled_matrix_column_entry z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := h_finite_dim p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (h_covering (j + 1) (by omega) (by omega)) I' hI' hn
      exact submodule_product_monotone_witt_filtration_norm_bounds_3 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have h_j_eq_s : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [h_j_eq_s, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk h_last_component_2 hI' hn
      have hcs : P.scaled_matrix_column_entry z (j : ℕ) = P.scaled_matrix_column_entry z s := by rw [h_j_eq_s]
      rw [hcs]
      have h' := submodule_product_monotone_witt_filtration_norm_bounds_3 (norm_sup_removes_scalar hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine norm_submodule_bound hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ level_weight p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, level_weight p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.finite_field_main_approximation.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (g : ℝ) (P.param_matrix z j l a) := by
      intro l a
      unfold elimination_data_witt_vector_valuation_filtration_3.param_matrix
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact predicate_monotone_real_bound hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact predicate_monotone_real_bound hS h (by positivity)
    have hcols : ∀ l a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w ((g + g : ℕ) : ℝ) (P.scaled_matrix_column_entry z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have h_intro_var_19 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.clamped_quantized_step
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.scaled_matrix_column_entry z j) w _ I i (by omega)
          (by have := hc.size; have := hc.g_lt_p; omega) h_intro_var_19 hQ hc.directional_derivative_form_partial_derivative_coefficient_bound
      hcols h_last_component_2 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := submodule_product_monotone_witt_filtration_norm_bounds_3 (submodule_product_monotone_witt_filtration_norm_bounds_3 (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine norm_submodule_bound hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have h_d_in_adjoin := hc.degree_lt
    exact_mod_cast pow5_product_bound ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := pow10_pow5_bound ha4 hba
      refine Submodule.mem_sup_right (submodule_product_monotone_witt_filtration_norm_bounds_3 le_rfl (hmono ?_) (h_coset_prop I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have main_arith_result_3 : main_arithmetic_geometry_results p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        submodule_product_monotone_witt_filtration_norm_bounds_3 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (h_last_component_2 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk main_arith_result_3 h_coset_prop hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.indicator_map z (some j) f)).1
      have hb := pow10_pow5_bound ha4 hba
      refine sup_le_sup (submodule_product_monotone_witt_filtration_norm_bounds_3 le_rfl (hE ?_)) (norm_submodule_bound hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

namespace iterated_growth_monotone

theorem tower_monotone_in_L (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    iterated_growth_bound_witt_vector_valuation_filtration_3 d n L ≤ iterated_growth_bound_witt_vector_valuation_filtration_3 d n L' := by
  unfold iterated_growth_bound_witt_vector_valuation_filtration_3 explicit_constant_formula_witt_vector_valuation_filtration_3
  gcongr

end iterated_growth_monotone

theorem bound_on_opaque_function_main : iterated_growth_monotone := by
  intro d n s
  induction s with
  | zero => intro L; simp [max_exponent]
  | succ s ih =>
    intro L
    have hL : L + step_increment_witt_vector_valuation_filtration_3 d + s * step_increment_witt_vector_valuation_filtration_3 d = L + (s + 1) * step_increment_witt_vector_valuation_filtration_3 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (iterated_growth_monotone.tower_monotone_in_L d n (by omega))
    · simpa [hL] using ih (L + step_increment_witt_vector_valuation_filtration_3 d)

end bounded_height_framework.witt_vector_valuation_filtration
