module
public import Proofs.field_structure_predicates
public import Proofs.convex_sum_rearrangement
public import Proofs.coordinate_map_expansion_surjective
public import Proofs.probabilistic_independence_isometry

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.gauss_sum_relation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

section section_ctx_3

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, saturation_set → Γ j}

theorem reindexing_invariance_gauss_sum_relation_bounds [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ j, Loc (Z j)) {ι' : Type}
    [Fintype ι'] (f : ι' → ι) (u : ι' → ℝ≥0) (t : ι → ℝ≥0)
    (h : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), u i = t j) :
    convex_combination_probabilistic_independence_bounds_3 W (fun i => Z (f i)) u = convex_combination_probabilistic_independence_bounds_3 W Z t := by
  classical
  obtain ⟨c⟩ := core_nonempty_probabilistic_independence_bounds_3 hK W
  obtain ⟨𝒦, cone_indep_bounds, hmem⟩ := integrals_belong_to_compact_set W c one_point_weighted_sum_probabilistic_independence_bounds hL
  rw [← core_map_preserves_weighted_sum W c (fun i => hL (f i)), ← core_map_preserves_weighted_sum W c hL]
  congr 1
  refine cone_indep_bounds.ext (additive_combinatorics_sieve.finsum_mem_cone cone_indep_bounds _ fun i => cone_indep_bounds.smul _ _ (hmem (f i)))
    (additive_combinatorics_sieve.finsum_mem_cone cone_indep_bounds _ fun j => cone_indep_bounds.smul _ _ (hmem j)) fun z hz => ?_
  rw [pairing_with_weighted_sum_expansion c.W' cone_indep_bounds (fun i => hmem (f i)) hz, pairing_with_weighted_sum_expansion c.W' cone_indep_bounds hmem hz,
    ← Finset.sum_fiberwise Finset.univ f (fun i => (u i : ℝ) * fin_sum_inclusion z (gamma_condition c.W' (Z (f i))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h j, NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

end section_ctx_3

def sum_elim_type_family (κ A B : Type) : κ ⊕ κ → Type := Sum.elim (fun _ => A) (fun _ => B)

instance sum_elim_type_family.sum_elim_type_fintype (κ A B : Type) [Fintype A] [Fintype B] : ∀ j, Fintype (sum_elim_type_family κ A B j)
  | .inl _ => ‹Fintype A›
  | .inr _ => ‹Fintype B›

def equiv_component_extraction {κ A B C : Type} (e : C ≃ A × B) : ∀ j : κ ⊕ κ, (κ → C) → sum_elim_type_family κ A B j
  | .inl α, x => (e (x α)).1
  | .inr α, x => (e (x α)).2

def subset_insert_equiv {κ A B C : Type} (e : C ≃ A × B) : (κ → C) ≃ ∀ j, sum_elim_type_family κ A B j where
  toFun x j := equiv_component_extraction e j x
  invFun y α := e.symm (y (.inl α), y (.inr α))
  left_inv x := funext fun α => by simp [equiv_component_extraction]
  right_inv y := funext fun j => by cases j <;> simp [equiv_component_extraction]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gauss_sum_main_inequality {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) {k : equiv_relabeling_as_monodromy_matrix} {fast_growth_property global_growth_estimate : partition_block}
    (hk : ∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) (local_witness : ∀ α, loc_action k (W α) = W α)
    (hBX : fast_growth_property.Is (fun o α => X (pos α) o)) (h_wronskian_vanish : global_growth_estimate.Is (fun o α => W α o))
    (h_remaining_hyp : global_growth_estimate.is_compatible_with (fun o γ => X γ o))
    (h_galois_stab : fast_growth_property.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ∃ C : (w.A.res p.1.P).M.F, module_generated_by_family w p W C ∧ convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (W α)) t ⊞₂ C = global_growth_estimate.top (w.A.res p.1.P) ∧
      p_adic_norm_formula (global_growth_estimate.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        fin_sum_inclusion (global_growth_estimate.top (w.A.res p.1.P)) C := by
  classical
  have hK : ∃ x : algebraic_closure_zmod p.1.P, x ≠ 0 ∧ x ≠ 1 := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod p.1.P))
    exact ⟨x, fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩
  obtain ⟨R, _, e, he⟩ := coord_map_quotient.coord_map_finite_decomposition (w.ext_galois_basis 1) p.1.ι (N := ω) hG.dvd
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) :=
    Finite.of_injective (fun y => e.symm (y, (e 0).2)) fun y y' h => by simpa using h
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set Z : ∀ j : κ ⊕ κ, saturation_set → sum_elim_type_family κ (𝓞 L ⧸ RingHom.ker p.1.ι) R j :=
    fun j o => equiv_component_extraction e j (fun α => W α o) with z_def_3
  have h_unique : proper_analytic_action_data (fun o α => W α o) := independent_family_measure.pairwise_indep_proj_right hG.proper_analytic_action_13
  have h_mem_z_2 : proper_analytic_action_data (fun o j => Z j o) := independent_family_measure.equiv_preserves_valid_config h_unique (subset_insert_equiv e)
  obtain ⟨h_comap_ker, h_char_eval⟩ := indep_pi_iff.1 h_mem_z_2
  have hL : ∀ j, Loc (Z j) := fun j => (h_comap_ker j).1
  set M := w.A.res p.1.P
  have htop : global_growth_estimate.top M = convex_combination_probabilistic_independence_bounds_3 M Z 1 := by
    have h1 : global_growth_estimate.top M = gamma_condition M (fun o α => W α o) := by
      unfold partition_block.top gamma_condition
      rw [h_wronskian_vanish]
    rw [h1, scale_one_gives_second M h_char_eval hL]
    refine W_eq_of_mutual_equiv (fun o o' h => ?_) (fun o o' h => ?_)
    · exact (subset_insert_equiv e).injective h
    · exact congrArg (subset_insert_equiv e) h
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ α o, compose_projection_inclusion p (W α) o = RingHom.kerLift p.1.ι (Z (.inl α) o) := by
    intro α o
    simp [compose_projection_inclusion, Z, equiv_component_extraction, he, RingHom.kerLift_mk]
  have hA : convex_combination_probabilistic_independence_bounds_3 M (fun α => compose_projection_inclusion p (W α)) t = convex_combination_probabilistic_independence_bounds_3 M Z (Sum.elim t 0) := by
    have h1 : convex_combination_probabilistic_independence_bounds_3 M (fun α => compose_projection_inclusion p (W α)) t = convex_combination_probabilistic_independence_bounds_3 M (fun α => Z (.inl α)) t := by
      unfold convex_combination_probabilistic_independence_bounds_3
      congr 1
      funext α
      congr 1
      refine W_eq_of_mutual_equiv (fun o o' h => ?_) (fun o o' h => ?_)
      · beta_reduce at h ⊢
        rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, h]
      · beta_reduce at h ⊢
        exact RingHom.kerLift_injective _ (by rw [← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, ← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, h])
    rw [h1]
    refine reindexing_invariance_gauss_sum_relation_bounds M hK h_char_eval hL Sum.inl t _ fun j => ?_
    cases j with
    | inl β => simp [Finset.filter_eq']
    | inr β => simp
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α => 1 - t α) 1 with hs
  have hsum : Sum.elim t 0 + s = 1 := by
    funext j
    cases j with
    | inl β => simp [hs, add_tsub_cancel_of_le (ht β)]
    | inr β => simp [hs]
  set matrix_property_3 := Fintype.equivFin (κ ⊕ κ)
  refine ⟨convex_combination_probabilistic_independence_bounds_3 M Z s, ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (κ ⊕ κ), fun i => sum_elim_type_family κ (𝓞 L ⧸ RingHom.ker p.1.ι) R (matrix_property_3.symm i),
      fun i x => equiv_component_extraction e (matrix_property_3.symm i) x, fun i => s (matrix_property_3.symm i), ?_⟩
    show convex_combination_probabilistic_independence_bounds_3 M Z s = convex_combination_probabilistic_independence_bounds_3 M (fun i => Z (matrix_property_3.symm i)) (fun i => s (matrix_property_3.symm i))
    refine (reindexing_invariance_gauss_sum_relation_bounds M hK h_char_eval hL matrix_property_3.symm _ s fun j => ?_).symm
    have hf : Finset.univ.filter (fun i => matrix_property_3.symm i = j) = {matrix_property_3 j} := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hf, Finset.sum_singleton, Equiv.symm_apply_apply]
  · rw [hA, htop, ← pair_quantity_additive M hK h_char_eval hL, hsum]
  · rw [htop, ← normed_smul_metric_space.norm_sq_eq_sq_norm, lift_pairing_formula_lift_interpolation_and_zmod_reduction M hK h_char_eval hL, lift_pairing_formula_lift_interpolation_and_zmod_reduction M hK h_char_eval hL]
    have hH : ∀ α, H (Z (.inl α)) = Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
      intro α
      rw [(h_comap_ker (.inl α)).H, Nat.card_eq_fintype_card]
      rfl
    have hc : ∀ α, ((1 - t α : ℝ≥0) : ℝ) = 1 - t α := fun α => by
      rw [NNReal.coe_sub (ht α), NNReal.coe_one]
    simp only [Fintype.sum_sum_type, Pi.one_apply, NNReal.coe_one, one_mul, hs, Sum.elim_inl, Sum.elim_inr, hc,
      hH, sub_mul, Finset.sum_sub_distrib]
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.gauss_sum_relation_bounds
