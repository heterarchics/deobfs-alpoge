import Proofs.witt_vector_filtration_6
import Proofs.witt_vector_norm
import Proofs.witt_vector_filtration_17
import Proofs.witt_vector_approximation_6
import Proofs.witt_vector_ghost_component

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.height_bound_implications.ratio_in_submodule
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize cone_lift_structure independent_pair_structure coordinate_dependence)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)
open Fintype (card)
open bounded_height_framework_2.algebraic_number_theory_minkowski

namespace implication_multi_family_bound

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem witt_vector_norm_subadditivity (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (x : η → WittVector p S) (a b : ℝ) :
    abelian_variety_data.witt_filter_submodule p K n x a * abelian_variety_data.witt_filter_submodule p K n x b ≤ abelian_variety_data.witt_filter_submodule p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem submodule_le_scaled_product (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (x : η → WittVector p S) (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * abelian_variety_data.witt_filter_submodule p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem witt_vector_approx_monotone {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    eigenform_submodule_witt_vector_valuation_filtration_3 p K n k r ≤ eigenform_submodule_witt_vector_valuation_filtration_3 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans (by exact_mod_cast h))

private theorem polynomial_bound_by_power_witt_vector_norm_submodule_containment {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end implication_multi_family_bound

open implication_multi_family_bound in
theorem main_namespace_alias_witt_vector_valuation_filtration_3 : implication_multi_family_bound := by
  intro hL option_ext_witt_vector γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g fg_implies_finite_span den cof num ρ' hn hP hg hsize hb h_one_le_rho p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (alg_closure p) S).injective p
  obtain ⟨t, analytic_functions_and_graded_rings, u, hX, h_one_le_pow_6, hu, ht, h_obtain_component_2, hus, hDs, h_graded_ring_cond, -, h_witt_vector⟩ :=
    witt_vector_specialization_congruence hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, reduce_polynomial_identity_to_S, hlast⟩ := hchain S t analytic_functions_and_graded_rings h_one_le_pow_6
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (alg_closure p) S) (c a)
  let J := abelian_variety_data.witt_filter_submodule p (alg_closure p) n y
  let witt_submodule := abelian_variety_data.witt_filter_submodule p (alg_closure p) n (fun o : Option ι => o.elim analytic_functions_and_graded_rings t) k
  let eval_submodule_witt := eigenform_submodule_witt_vector_valuation_filtration_3 p (alg_closure p) n k fun i => ring_hom_from_pq cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (alg_closure p) n _ S y
  have h_k_le_g : k ≤ g := by omega
  have h_pow_bound_4 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := polynomial_bound_by_power_witt_vector_norm_submodule_containment h_k_le_g
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans h_pow_bound_4)
  have h_linear_bound_2 : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans h_pow_bound_4)
  have hO : witt_submodule ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim analytic_functions_and_graded_rings t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [h_obtain_component_2, ht _]
    simpa using this
  have hρ : ∀ i, ring_hom_from_pq cS t (𝒜.ρ i) = witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [number_field_p_adic_transfer.reduction_step_mod_p.specialize_commutes_with_map_witt_vector_ghost_component_ball_bounds, h_one_le_rho (WittVector p S)
      (fun a => WittVector.map (algebraMap (alg_closure p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-ring_hom_from_pq cS t (𝒜.ρ i)) * hu
  have hR : eval_submodule_witt ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => eigenform_submodule_witt_vector_valuation_filtration_3 p (alg_closure p) n k r) (funext hρ)).le.trans
      ((filtration_norm_inequality hL _ _ u hus k).trans (mul_le_mul' (witt_vector_approx_monotone _ (h_k_le_g.trans h_linear_bound_2)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (alg_closure p) S, (C ⊔ eval_submodule_witt) * witt_submodule ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ eval_submodule_witt) * witt_submodule
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((submodule_le_scaled_product hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (witt_vector_norm_subadditivity hL _ _ _)
  have decay_bounds : ∀ C : Submodule (alg_closure p) S,
      (C ⊔ eval_submodule_witt) * witt_submodule * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((witt_vector_norm_subadditivity hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans h_pow_bound_4
  refine ⟨𝒞, h0, fun a ha => ⟨(reduce_polynomial_identity_to_S a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, symplectic_period_result, h_degree_bound_18, h_intro_var_76, neg_j_tau_product, hPR⟩ := main_approximation_theorem_witt_vector_valuation_filtration_3_2 option_ext_witt_vector 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' h_pow_bound_4 S x E hE hnum t analytic_functions_and_graded_rings hX h_one_le_pow_6 hDs h_witt_vector (fg_implies_finite_span a) q
      ((𝒞 a ⊔ eval_submodule_witt) * witt_submodule) fun f => (reduce_polynomial_identity_to_S a ha).2 f hq
    exact ⟨P, R, symplectic_period_result, h_degree_bound_18, h_intro_var_76, sup_le_sup_left (decay_bounds _) _ neg_j_tau_product, decay_bounds _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end bounded_height_framework_2.witt_vector_valuation_filtration
