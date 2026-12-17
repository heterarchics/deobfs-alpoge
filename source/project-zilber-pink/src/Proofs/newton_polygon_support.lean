import Proofs.graded_support_derivations

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def mv_poly_map_composed_with_quotient (q : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n) →+* MvPolynomial (tree_node_tree_pullback_submodule (const_fin_fun r n)) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (distance_bound_for_approximants_probabilistic_independence_bounds p (const_fin_fun r n) K).toRingHom

private theorem support_membership_iff_not_in_ideal (q : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))) (F : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)) (I : spanning_communicator_condition (const_fin_fun r n)) :
    I ∈ (mv_poly_map_composed_with_quotient p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def newton_polygon_condition_weighted_degree_support (q : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))) (F : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)) : Prop :=
  ∃ I ∈ (mv_poly_map_composed_with_quotient p K q F).support, ∃ a ∈ F.support, degree_2 p 1 I ≤ degree_2 p 1 a / p

theorem main_result_83 : weight_product_support_bounds_implies_irreducible_factor_derivation := by
  intro ext p _ K _ r n q R θ hq hR total_coeff_degree hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : tree_node_tree_pullback_submodule (const_fin_fun r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * dvd_map p v
  have hw : ∀ a : spanning_communicator_condition (const_fin_fun r n), degree_2 p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n), x ≠ 0 → x ∣ R → newton_polygon_condition_weighted_degree_support p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have quotient_group_bound : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (support_membership_iff_not_in_ideal q _ 0).2 ?_, 0, ?_, by simp [degree_2]⟩
      · have hcop : distance_bound_for_approximants_probabilistic_independence_bounds p (const_fin_fun r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (distance_bound_for_approximants_probabilistic_independence_bounds p (const_fin_fun r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih bilinear_form_add_left_pointwise_product_bilinear_shift eval_homogeneous_division_equivalence
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans eval_homogeneous_division_equivalence)
      obtain ⟨a₁, ha₁, ht_result⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans eval_homogeneous_division_equivalence)
      unfold derivation_membership_criterion_weighted_degree_support at ht_result
      push Not at ht_result
      obtain ⟨I₁, hle₁, hI₁⟩ := ht_result
      rw [← support_membership_iff_not_in_ideal] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', h_ext_result⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : degree_2 p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 total_coeff_degree) ha
  have hθ : degree_2 p 1 I ≤ θ := by
    calc degree_2 p 1 I ≤ degree_2 p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (support_membership_iff_not_in_ideal q R I).1 hI (hind I hθ)

end bounded_height_framework.weighted_degree_support
