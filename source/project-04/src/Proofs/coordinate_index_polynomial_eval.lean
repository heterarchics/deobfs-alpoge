import Proofs.weighted_degree_support

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private def zero_pair (m : ℕ) : tree_node_tree_pullback_submodule (const_fin_fun 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

private theorem unique_element_with_zero_second_component {m : ℕ} {v : tree_node_tree_pullback_submodule (const_fin_fun 1 (m + 1))} (h : v.1.2 = 0) : v = zero_pair m := by
  obtain ⟨⟨l, j⟩, fatou_component⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

private theorem aeval_single_coeff_identity {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (zero_pair m) : computable_with_exp_bound K (const_fin_fun 1 (m + 1))) g).coeff (single (zero_pair m) k) = g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg, Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    exact if_congr (Finsupp.single_injective _).eq_iff rfl rfl

private theorem p_adic_valuation_of_single (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    max_fiber_cardinality p 1 (single (zero_pair m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [max_fiber_cardinality, weight_single, monomial_weight, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [zero_pair, const_fin_fun, zero_add, pow_succ]
  field_simp

theorem support_vanishing_implies_zero_main : support_vanishing_implies_zero := by
  intro p _ K _ _ m B θ R hB hθ hR total_coeff_degree hind
  set v0 := zero_pair m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with h_def_f
  have h_mem_span_9 : Polynomial.aeval (X v0 : computable_with_exp_bound K (const_fin_fun 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : computable_with_exp_bound K (const_fin_fun 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) : computable_with_exp_bound K (const_fin_fun 1 (m + 1)) →ₐ[K] computable_with_exp_bound K (const_fin_fun 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [h_def_f] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [unique_element_with_zero_second_component hi']
      simp [v0]
  by_contra kernel_nonzero
  have hf : f ≠ 0 := fun h => kernel_nonzero (by rw [← h_mem_span_9, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have nat_degree_bound : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← h_mem_span_9, aeval_single_coeff_identity]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 total_coeff_degree) hmem
    rw [Set.mem_ofPred_eq, p_adic_valuation_of_single, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with k_def_3
  have hk : (p : ℝ) ^ m * θ < k := by rw [k_def_3, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ => ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [comap_submodule_graded_ideal_witt_constructions, Submodule.mem_comap] at hi
    have pred_trace : trace_and_rank_formula _ K (int_to_witt_vector p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : computable_with_exp_bound K (const_fin_fun 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← h_mem_span_9, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (int_to_witt_vector p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [int_to_witt_vector]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [trace_and_rank_formula, ev, aeval_X]
      change ((valuation_ring_structure.map (C : K →+* computable_with_exp_bound K (const_fin_fun 1 (m + 1))) (int_to_witt_vector p K fun _ => ((i : ℕ) : ℤ)) +
        teichm_ller_lift p (const_fin_fun 1 (m + 1)) K : valuation_ring_structure p (Fin 1) (computable_with_exp_bound K (const_fin_fun 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, valuation_ring_structure.map, WittVector.map_coeff, hc, Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, pred_trace] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have h_nonzero_conductor : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : computable_with_exp_bound K (const_fin_fun 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, aeval_single_coeff_identity]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, p_adic_valuation_of_single, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ h_nonzero_conductor).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have H_product_rule : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd H_product_rule hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have h_nonneg_product_2 : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end bounded_height_framework.weighted_degree_support
