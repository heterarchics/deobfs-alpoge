import Proofs.witt_vector_frobenius_product

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
  entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction MvPolynomial

namespace valuation_compatibility_condition_derivation_basis_and_jacobian

theorem frobenius_commutes_with_map_frobenius_verschiebung_commute {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) :
    WittVector.map f (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map f ξ) := by
  ext k
  have hc : (WittVector.map f ξ).coeff = f ∘ ξ.coeff := funext fun j => WittVector.map_coeff _ _ _
  rw [WittVector.map_coeff, WittVector.coeff_frobenius, WittVector.coeff_frobenius, hc,
    aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem verschiebung_commutes_with_map {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) (i : ℕ) :
    WittVector.map f (frobenius_iterate p i ξ) = frobenius_iterate p i (WittVector.map f ξ) :=
  Function.Semiconj.iterate_right (fun ξ => frobenius_commutes_with_map_frobenius_verschiebung_commute f ξ) i ξ

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

theorem witt_polynomial_eval_in_submodule (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (ξ : WittVector p K) : witt_vector_product_expression c n (WittVector.map (algebraMap K S) ξ) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := ghost_is_polynomial_aeval h0 n ξ ν
  exact hg ▸ aeval_fin_bot_in_adjoin h g

theorem witt_polynomial_eval_minus_one_in_submodule (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ)
    (ξ : WittVector p K) : witt_vector_product_expression c n (WittVector.map (algebraMap K S) ξ) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := ghost_is_polynomial_aeval h0 n ξ ν
  exact hg ▸ aeval_minus_one_in_submodule_witt_vector_filtration_construction_2 h hg0

end valuation_compatibility_condition_derivation_basis_and_jacobian

open valuation_compatibility_condition_derivation_basis_and_jacobian in
theorem flat_vector_construction (h : eval_commutes_with_frobenius_lift_witt_vector_frobenius_product_2) : valuation_compatibility_condition_derivation_basis_and_jacobian := by
  intro p _ ι _ _ dep c K _ _ A _ _ F D n M ν g hb hc y
  have hp0 : (p : A) = 0 := proj_zero_on_disjoint K
  have bound_monotone_exponent : ∀ w w' : tree_node_tree_pullback_submodule dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i =>
    witt_vector_product_expression c (dep l) (WittVector.map (algebraMap K A) (frobenius_iterate p i (y l))) (ν l i) with he
  have h1 : ∏ β : tree_node_tree_pullback_submodule dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [witt_vector_filtration_construction.prod_reindex_range fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (tree_truncation_data.map (algebraMap K A) y) (main_product_construction p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p dep c A hp0 _ l i, he]
    exact congrArg (fun ξ => witt_vector_product_expression c (dep l) ξ (ν l i)) (verschiebung_commutes_with_map _ (y l) i).symm
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.graded_algebra_prod_trivial _ fun l _ => F.graded_algebra_prod_trivial _ fun i _ =>
      witt_polynomial_eval_in_submodule hc.zero (F.graded_algebra_pow_trivial (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.graded_algebra_prod_minus_one bound_monotone_exponent _ fun l _ => F.graded_algebra_prod_minus_one bound_monotone_exponent _ fun i hi => ?_
    refine witt_polynomial_eval_minus_one_in_submodule hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.graded_algebra_pow_trivial (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact bound_monotone_exponent _ _ (hs.sum_lower_bound_witt_vector_filtration_construction (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => bound_monotone_exponent w w' hw) h4 h3

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
