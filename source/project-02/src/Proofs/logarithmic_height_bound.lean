module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

private theorem weight_bound_le_product (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem uniform_log_bound_for_sheaf_data (hL : main_hypotheses_bundle_main_approximation_theorem) (hW : log_bounded_on_divisor_complement) {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}
    {q s : ℕ} (𝒜 : V.extended_polynomial_valuation_conditions q s) (D : V.divisor_data) (l : V.real_valued_invariant) (f : Fin (q + 1) → V.K)
    (hl : D.bounded_height_function l) (hf : ∀ i, D.ratio_regular_on_affine (𝒜.U i) (f i)) (N : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F) (i : Fin (q + 1)),
      P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.singular_locus → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f i)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i => hW k V D l (𝒜.U i) (f i) s (𝒜.t i) hl (hf i) (𝒜.psi_eval_dense_set_cover_map i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hD hb => ?_⟩
  refine (hM i F P w hU hD hb).trans (Real.log_le_log ?_ (weight_bound_le_product hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

end bounded_height_framework.distance_completeness.height_norm_convergence_estimate
