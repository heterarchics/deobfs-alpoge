import Proofs.principal_divisor_class
import Proofs.laurent_series_valuation_3

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F)

private theorem frobenius_root_factorization (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    {a : F} (ha : P.upper_tail_sup 0 a) (s : Multiset k)
    (h : P.upper_tail_sup 1 (s.map fun r => a - algebraMap k F r).prod) :
    ∃ r ∈ s, P.upper_tail_sup 1 (a - algebraMap k F r) := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    rcases h with h | h
    · exact one_ne_zero h
    · rw [P.height_one_valuation_one hM] at h
      omega
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    by_cases hr : P.upper_tail_sup 1 (a - algebraMap k F r)
    · exact ⟨r, Multiset.mem_cons_self r s, hr⟩
    obtain ⟨r', h_witness_126, hr'⟩ := ih (by
      set Q := (s.map fun r => a - algebraMap k F r).prod
      have h0 : a - algebraMap k F r ≠ 0 := fun h0 => hr (Or.inl h0)
      have add_order_eq_n : P.to_fin_conversion (a - algebraMap k F r) = 0 := by
        have h1 : P.upper_tail_sup 0 (a - algebraMap k F r) := P.val_sub_valuation_algebraic_properties_3 hM hA ha (P.zero_algebraMap hC r)
        rw [P.iff_le_valuation h0] at h1
        have h2 : ¬ (1 ≤ P.to_fin_conversion (a - algebraMap k F r)) := fun h2 => hr (Or.inr h2)
        omega
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      rcases h with h | h
      · exact absurd h (mul_ne_zero h0 hQ)
      · rw [hM k F P _ _ h0 hQ, add_order_eq_n, zero_add] at h
        exact Or.inr h)
    exact ⟨r', Multiset.mem_cons_of_mem h_witness_126, hr'⟩

private theorem frobenius_root_in_base_field (hN : transcendental_finite_adjoin) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hR : valuation_ring_characterization_reduced_basis_valuation) {a : F} (ha : P.upper_tail_sup 0 a) : ∃ c : k, P.upper_tail_sup 1 (a - algebraMap k F c) := by
  by_cases hconst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hconst
    exact ⟨c, Or.inl (sub_self _)⟩
  push Not at hconst
  have hk : IsAlgClosed k := (inferInstance : alg_closed_char_zero_with_transcendental_ext k F).h_alg_closed
  have : FiniteDimensional k⟮a⟯ F := (hN k F a hconst).2
  obtain ⟨b, hb⟩ : ∃ b : F, b ∉ P.R := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    exact P.ne_top (eq_top_iff.mpr fun x _ => cubic_diophantine_bound_for_helper_fn x)
  have corollary_Q : b ≠ 0 := fun h => hb (h ▸ P.R.zero_mem)
  have h_third_component_7 : P.to_fin_conversion b < 0 := by
    have h1 : ¬ P.upper_tail_sup 0 b := fun h1 => hb ((hR k F P b).mpr h1)
    rw [P.iff_le_valuation corollary_Q] at h1
    omega
  set t := b⁻¹ with ht
  have height_of_finite_family_nonneg : t ≠ 0 := inv_ne_zero corollary_Q
  have h_submodule_le_one : 1 ≤ P.to_fin_conversion t := by
    rw [P.valuation_inv_negates hM corollary_Q]
    omega
  have product_valuation_bound_relation_valuation_construction : t * b = 1 := inv_mul_cancel₀ corollary_Q
  let S := Algebra.adjoin k ({a} : Set F)
  let abelian_range_decomposition : Subalgebra k F := { P.R.toSubring.toSubsemiring with algebraMap_mem' := P.h_algebra_map_mem_3 }
  have hSR : S ≤ abelian_range_decomposition := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((hR k F P a).mpr ha))
  have h_mult_bound_sum : ∀ s : S, P.upper_tail_sup 0 (s : F) := fun s => (hR k F P s).mp (hSR s.2)
  have h_is_alg : IsAlgebraic S b :=
    (IsFractionRing.isAlgebraic_iff S k⟮a⟯ F).mpr (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨p, hp0, hpb⟩ := h_is_alg
  set n := p.natDegree
  have hsum : aeval b p = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * b ^ i := by
    rw [aeval_eq_sum_range]
    rfl
  have v_le_bound_expr : (p.leadingCoeff : F) =
      -∑ i ∈ Finset.range n, (p.coeff i : F) * t ^ (n - i) := by
    have h0 : t ^ n * aeval b p = 0 := by rw [hpb, mul_zero]
    rw [hsum, Finset.mul_sum, Finset.sum_range_succ] at h0
    have log_height_bound : ∀ i ∈ Finset.range n,
        t ^ n * ((p.coeff i : F) * b ^ i) = (p.coeff i : F) * t ^ (n - i) := by
      intro i hi
      have opaque_X_property_from_group_data : i ≤ n := (Finset.mem_range.mp hi).le
      have : t ^ n = t ^ (n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel opaque_X_property_from_group_data]
      rw [this]
      calc t ^ (n - i) * t ^ i * ((p.coeff i : F) * b ^ i)
          = (p.coeff i : F) * t ^ (n - i) * (t * b) ^ i := by ring
        _ = (p.coeff i : F) * t ^ (n - i) := by rw [product_valuation_bound_relation_valuation_construction, one_pow, mul_one]
    rw [Finset.sum_congr rfl log_height_bound] at h0
    have hlast : t ^ n * ((p.coeff n : F) * b ^ n) = (p.leadingCoeff : F) := by
      calc t ^ n * ((p.coeff n : F) * b ^ n) = (p.coeff n : F) * (t * b) ^ n := by ring
        _ = (p.leadingCoeff : F) := by rw [product_valuation_bound_relation_valuation_construction, one_pow, mul_one]; rfl
    rw [hlast] at h0
    linear_combination h0
  have hlc : P.upper_tail_sup 1 (p.leadingCoeff : F) := by
    rw [v_le_bound_expr]
    refine P.val_neg_valuation_algebraic_properties_3 hM (P.valuation_sum_of_each_ge hA _ 1 _ fun i hi => ?_)
    have opaque_X_property_from_group_data : 1 ≤ n - i := by have := Finset.mem_range.mp hi; omega
    have htp : P.upper_tail_sup 1 (t ^ (n - i)) := by
      refine Or.inr ?_
      rw [P.valuation_nat_pow_scales hM height_of_finite_family_nonneg]
      have : (1 : ℤ) ≤ (n - i : ℕ) := by exact_mod_cast opaque_X_property_from_group_data
      nlinarith
    simpa using P.field_valuation_mul hM (h_mult_bound_sum (p.coeff i)) htp
  have congruence_bound_2 : (p.leadingCoeff : F) ∈ (aeval (R := k) a).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact p.leadingCoeff.2
  obtain ⟨g, hg⟩ := congruence_bound_2
  have lead_coeff_ne_zero : (p.leadingCoeff : F) ≠ 0 := by
    intro h
    exact hp0 (leadingCoeff_eq_zero.mp (Subtype.ext h))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact lead_coeff_ne_zero (by rw [← hg]; simp)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hga : aeval a g = algebraMap k F g.leadingCoeff *
      (g.roots.map fun r => a - algebraMap k F r).prod := by
    conv_lhs => rw [← hfac]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have H_product_rule : P.upper_tail_sup 1 (g.roots.map fun r => a - algebraMap k F r).prod := by
    have h1 : P.upper_tail_sup 1 (aeval a g) := by
      rw [show (aeval a g : F) = (p.leadingCoeff : F) from hg]
      exact hlc
    rw [hga] at h1
    set Q := (g.roots.map fun r => a - algebraMap k F r).prod
    by_cases hQ : Q = 0
    · exact Or.inl hQ
    rcases h1 with h1 | h1
    · exact absurd h1 (mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hg0)) hQ)
    · rw [P.valuation_algebra_map_smul hM hC (leadingCoeff_ne_zero.mpr hg0)] at h1
      exact Or.inr h1
  obtain ⟨r, -, hr⟩ := frobenius_root_factorization P hM hA hC ha _ H_product_rule
  exact ⟨r, hr⟩

theorem valuation_chain_implies_opaque_conclusion : seven_hypotheses_to_valuation_residue_approximation := by
  intro _ hN hM hA hC hR k F _ _ _ _ P a ha
  have h : ∃ c : k, P.upper_tail_sup 1 (a - algebraMap k F c) := frobenius_root_in_base_field P hN hM hA hC hR ha
  simp only [valuation_subring_data_reduced_basis_valuation.val, h, dite_true]
  exact Classical.choose_spec h

end bounded_height_framework.reduced_basis_valuation
