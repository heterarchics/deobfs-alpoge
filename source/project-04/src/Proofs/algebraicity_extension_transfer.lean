import Proofs.valuation_ring_extension
import Proofs.ultraproduct_alg_closed

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.mv_poly_degree_and_algebraic_closure
open Filter MvPolynomial Set IntermediateField GT reduction_valuation_roth

section
variable {k F E μ : Type} [Field k] [CharZero k] [Field F] [Field E] [Algebra F E] [Algebra k E] [Finite μ]

theorem up (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) [Algebra k F] [IsScalarTower k F E] (w : μ → E) (h : transcendence_basis_derivation_property k (adjoin k (range w))) :
    transcendence_basis_derivation_property F (adjoin F (range w)) := by
  have le : ∀ z ∈ adjoin k (range w), z ∈ adjoin F (range w) := fun z m =>
    (adjoin_le_iff (T := (adjoin F (range w)).restrictScalars k)).2 (subset_adjoin F _) m
  let j : adjoin k (range w) →ₐ[k] adjoin F (range w) :=
    { toFun := fun z => ⟨z.1, le _ z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have top : ⊤ ≤ adjoin F (range j) := (adjoin_range_is_top_algebraic_independence_transfer_4 w).ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i =>
    mem_range_self (f := j) ⟨w i, subset_adjoin k _ ⟨i, rfl⟩⟩))
  exact sub k F _ _ j h ⟨(finite_range _).toFinset, by rw [Finite.coe_toFinset]; exact adjoin_range_is_top_algebraic_independence_transfer_4 w⟩
    ⟨fun z => isAlgebraic_algebraMap (⟨z, top trivial⟩ : adjoin F (range j))⟩

theorem up' (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (k₀ : IntermediateField k E) (h0 : ∀ z ∈ k₀, z ∈ (algebraMap F E).fieldRange) (w : μ → E)
    (h : transcendence_basis_derivation_property k₀ (adjoin k₀ (range w))) : transcendence_basis_derivation_property F (adjoin F (range w)) := by
  let φ : k₀ →+* F := (algebraMap F E).rangeRestrictFieldEquiv.symm.toRingHom.comp
    (k₀.val.toRingHom.codRestrict _ fun z => h0 _ z.2)
  letI := φ.toAlgebra
  haveI : IsScalarTower k₀ F E := .of_algebraMap_eq fun z =>
    (congrArg Subtype.val ((algebraMap F E).rangeRestrictFieldEquiv.apply_symm_apply ⟨z.1, h0 _ z.2⟩)).symm
  exact up sub w h
end

theorem algebraicity_via_ring_homomorphism_transfer (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (fg_implies_finite_span : derivation_approximation_framework.adjoin_transfer_property_derivation_approximation_framework) {k F G E σ μ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field G] [Field E]
    {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G} [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : structure_good_function π) (l_sq_le_g : structure_good_function ϖ)
    (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} [Fintype σ] [Fintype μ]
    [Algebra k F] [Algebra k E] [IsScalarTower k F E] (hk : ∀ r, algebraMap k F r = π fun _ => r) {y : σ → E}
    (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (pt : ∀ x : ℕ → σ → k,
      (∀ Q : MvPolynomial σ F, aeval y Q = 0 → aeval (fun i => π fun n => x n i) Q = 0) →
        ∀ᶠ n in hyperfilter ℕ, ∀ P : MvPolynomial σ k, aeval (ξ n) P = 0 → aeval (x n) P = 0)
    (e : μ → σ) {W : ∀ n, IntermediateField k (B n)} (hW : ∀ n, W n = adjoin k (range (ξ n ∘ e))) (g : ∀ n, transcendence_basis_derivation_property k (W n)) :
    transcendence_basis_derivation_property F (adjoin F (range (y ∘ e))) := by
  obtain ⟨S, hS⟩ := spec l l_sq_le_g ρ h hk hy pt
  obtain ⟨s, s0, hs⟩ := fg_implies_finite_span k E S σ μ (algebraMap F E ∘ Subtype.val) y e
  obtain ⟨n, c, e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ := hS s s0
  have g' := g n
  rw [hW n] at g'
  have le : adjoin k (range (algebraMap F E ∘ (Subtype.val : S → F))) ≤ (IsScalarTower.toAlgHom k F E).fieldRange :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => AlgHom.mem_fieldRange.2 ⟨i.1, rfl⟩)
  exact up' sub _ (fun z m => RingHom.mem_fieldRange.2 (AlgHom.mem_fieldRange.1 (le m))) _
    (hs c (B n) (ξ n) e1 (fun P m => e2 P m) (fun x m P p => eval_rename_sum_inr_eq_aeval_map x (fun Q q => m q) P p) g')

theorem main_result_alias_2 : derivation_approximation_framework.combined_implication_result := by
  intro sub rank_bounded_linear_decomposition fg_implies_finite_span k _ _ _ N δ d
  by_contra H
  have H' : ∀ n, ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ d ∧
      ∃ Y : Set (Fin N → k), span_relation_weighted_sum_generators.main_sieve_estimate δ Y ∧ span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation δ Y ∧ ∀ P : MvPolynomial (Fin N) k, P.totalDegree ≤ n →
        (∀ x ∈ span_relation_weighted_sum_generators.morphism_group (K : Set k) Y, eval x P = 0) → ∀ x ∈ Y, eval x P = 0 := fun n => by
    by_contra! c
    exact H ⟨n, fun t ht K hK Y hY hD => (c t ht K hK Y hY hD).imp fun P p => ⟨p.1, p.2.2, p.2.1⟩⟩
  choose t ht K hK Y hY hD hP using H'
  choose L fL false_paired_element_from_galois ξ a b W hξ ha hb hW trivial_type_class inverse_and_lift_in_subring using hD
  choose T hT hY using hY
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, l_sq_le_g, h, hk, hy, top⟩ := exists_universal_extension_with_full_adjoin k ξ
  obtain ⟨Ω, _, _, _, _, _, U, cone_set, fU, hU⟩ := exists_charzero_extension_with_fg_submodule E l ht K hK
  have index_three (n) : aeval (ξ n) (b n) ≠ 0 := fun z => trivial_type_class n ((hW n).trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [z, div_zero]; exact zero_mem _)))
  have imaginary_part_inequality (n) (o : Option (Fin δ)) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, ha n _]
  obtain ⟨η, hη⟩ := unit_graph_submodule l_sq_le_g ρ h imaginary_part_inequality hb index_three hy
  have g := algebraicity_via_ring_homomorphism_transfer sub fg_implies_finite_span l l_sq_le_g ρ h hk hη (fiber_of_p l ρ h hξ hT hY imaginary_part_inequality hb index_three none (fun _ => rfl) hη) (fun i => .inr (some i)) hW inverse_and_lift_in_subring
  have descend_2 : ∀ P ∉ witt_ideal F y, ∃ x : Fin N → F, (∀ i, x i ∈ U) ∧ witt_ideal F y ≤ witt_ideal F x ∧ P ∉ witt_ideal F x := fun P m => by
    obtain ⟨x, x1, C0prime_lower_bound, n0_cubed_le_n⟩ := generic_fiber l l_sq_le_g ρ h hξ hy (Z := fun n => span_relation_weighted_sum_generators.morphism_group (K n : Set k) (Y n)) (fun n _ p => p.1) hP P m
    exact ⟨fun i => π fun n => x n i, fun i => hU (fun n => x n i) (x1.mono fun n p => p.2 i), fun Q q => C0prime_lower_bound Q q, n0_cubed_le_n⟩
  obtain ⟨n, hn⟩ := const l l_sq_le_g ρ h (ξ := fun n i => aeval (ξ n) (a n i) / aeval (ξ n) (b n)) (fun i => hη (.inr (some i)))
    (rank_bounded_linear_decomposition Ω F E l.shift_flow_instance cone_set U fU _ y top descend_2 _ g)
  exact trivial_type_class n ((hW n).trans hn)

end derivation_approximation_framework.mv_poly_degree_and_algebraic_closure
