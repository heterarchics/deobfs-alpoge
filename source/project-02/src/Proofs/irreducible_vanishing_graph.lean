import Proofs.transcendence_main_implications

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial reduced_basis_valuation

namespace irreducible_polynomial_graph_extensions

def auxiliary_structure_hensel_lift_main_2 (n : ℕ) (C : two_generator_field_structure) (y : ℕ × ℕ → ℂ) : Prop :=
  (Irreducible (q_cross_term n y) ∧ (q_cross_term n y).totalDegree ≤ n) ∧ aeval C.z (q_cross_term n y) = 0

theorem poly_encoding_surjective (pl : complex_encoding_properties) {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} (h : G.totalDegree ≤ n) : ∃ y, q_cross_term n y = G :=
  ⟨_, pl.surjective_cover G n fun j => (degreeOf_le_totalDegree G j).trans h⟩

theorem exists_irreducible_vanishing (pl : complex_encoding_properties) {n : ℕ} {C : two_generator_field_structure} (h : C.filtered_ring_structure_witt_verschiebung_filtration n) : ∃ y, auxiliary_structure_hensel_lift_main_2 n C y := by
  obtain ⟨G, h0, hd, hG⟩ := h
  obtain ⟨G', hi, h_forall_k_j, hG'⟩ := pl.irreducible_of_monic_mod_maximal C G h0 hG
  have hd' : G'.totalDegree ≤ n := (totalDegree_le_of_dvd_of_isDomain h_forall_k_j h0).trans hd
  obtain ⟨y, rfl⟩ := poly_encoding_surjective pl hd'
  exact ⟨y, ⟨hi, hd'⟩, hG'⟩

theorem auxiliary_structure_hensel_lift_main_2.degree_2 {n : ℕ} {C : two_generator_field_structure} {y} (h : auxiliary_structure_hensel_lift_main_2 n C y) : C.filtered_ring_structure_witt_verschiebung_filtration n := ⟨_, h.1.1.ne_zero, h.1.2, h.2⟩

abbrev extend_graph_with_multiplicities (pl : complex_encoding_properties) (Γ : reduction_problem_data) (n : Γ.P → ℕ) : reduction_problem_data :=
  Γ.ext (fun π _ => {C : two_generator_field_structure // C.filtered_ring_structure_witt_verschiebung_filtration (n π)}) (fun _ => ℕ × ℕ) (fun π _ a y => auxiliary_structure_hensel_lift_main_2 (n π) a.1 y)
    fun _ _ a => exists_irreducible_vanishing pl a.2

def swap (pl : complex_encoding_properties) (Γ : reduction_problem_data) (n : Γ.P → ℕ) :
    Hom ((extend_graph_with_multiplicities pl Γ n).color_count fun _ => Fin 2) (extend_graph_with_multiplicities pl (Γ.color_count fun _ => Fin 2) n) :=
  ⟨fun p => p, admissible_growth.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

theorem pull_2 (dl : forcing_relation_axioms) (drop_prefix_x : definable_complex_functions_axioms) (pl : complex_encoding_properties) (Γ : reduction_problem_data) {n : Γ.P → ℕ} (pairwise_sup_bound : admissible_growth n) :
    transcendental_extension_transcendental_valuation_approximation_2 (extend_graph_with_multiplicities pl Γ n) fun _ x => x.2.1 := by
  refine ⟨⟨n, pairwise_sup_bound, fun _ x => x.2.2⟩, ?_⟩
  have E := dl.base_change_property (Γ := Γ.color_count fun _ => Fin 2) (Y := fun π _ => {C : two_generator_field_structure // C.filtered_ring_structure_witt_verschiebung_filtration (n π)})
    (W := fun _ => ℕ × ℕ) (r := fun π _ a y => auxiliary_structure_hensel_lift_main_2 (n π) a.1 y) (h := fun _ _ a => exists_irreducible_vanishing pl a.2)
    (R := fun _ x a => a.1.is_pull_family x.2) (R' := fun π x y => eval x.2 (q_cross_term (n π) y) = 0) ?_ ?_
  · exact norm_decomposition.pull E (swap pl Γ n)
  · exact drop_prefix_x.eq (pl.cutoff_function_def (Γ := (Γ.color_count fun _ => Fin 2).color_count fun _ => ℕ × ℕ) pairwise_sup_bound (dl.var _)
      ((dl.var (Γ := Γ) fun _ => Fin 2).pull (Hom.incl_extended (Γ.color_count fun _ => Fin 2) fun _ => ℕ × ℕ))) drop_prefix_x.zero
  · intro π x a y hr
    exact pl.on a.1 _ hr.1.1 hr.2 _

theorem T_r_determine_point (dl : forcing_relation_axioms) (drop_prefix_x : definable_complex_functions_axioms) (pl : complex_encoding_properties) {G : MvPolynomial (Fin 2) ℂ} (hi : Irreducible G)
    {C C' : two_generator_field_structure} (h : aeval C.z G = 0) (h' : aeval C'.z G = 0) (Γ : reduction_problem_data) (R) (hR : uniformly_definable Γ R) (π x) :
    R π x C ↔ R π x C' := by
  obtain ⟨y, hy⟩ := poly_encoding_surjective pl (le_refl G.totalDegree)
  have N : auxiliary_structure_hensel_lift_main_2 G.totalDegree C y := by unfold auxiliary_structure_hensel_lift_main_2; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h⟩
  have N' : auxiliary_structure_hensel_lift_main_2 G.totalDegree C' y := by unfold auxiliary_structure_hensel_lift_main_2; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h'⟩
  obtain ⟨c, -, hc⟩ := hR (extend_graph_with_multiplicities pl Γ fun _ => G.totalDegree) (Hom.incl_extended_general Γ _ _ _ _) _
    (pull_2 dl drop_prefix_x pl Γ (.const G.totalDegree))
  obtain ⟨R', -, hR'⟩ := hc π
  obtain ⟨residual_vector, h0⟩ := Γ.ex π x
  exact (hR' ⟨x, ⟨C, N.degree_2⟩⟩ (Sum.elim residual_vector y) ⟨h0, N⟩).trans (hR' ⟨x, ⟨C', N'.degree_2⟩⟩ (Sum.elim residual_vector y) ⟨h0, N'⟩).symm

end irreducible_polynomial_graph_extensions

open irreducible_polynomial_graph_extensions

theorem conjunction_of_four_props : four_prop_implication_chain_transcendence_main_implications := by
  intro dl drop_prefix_x pl
  constructor
  · intro Γ R n pairwise_sup_bound hR
    refine norm_decomposition.congr (dl.h_congr_step (Γ := Γ) (Y := fun π _ => {C : two_generator_field_structure // C.filtered_ring_structure_witt_verschiebung_filtration (n π)})
      (W := fun _ => ℕ × ℕ) (r := fun π _ a y => auxiliary_structure_hensel_lift_main_2 (n π) a.1 y) (h := fun _ _ a => exists_irreducible_vanishing pl a.2)
      (R := fun π x a => R π x a.1) ?_ ?_)
      fun π x => ⟨fun ⟨C, hC, h⟩ => ⟨⟨C, hC⟩, h⟩, fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩⟩
    · refine norm_decomposition.congr (pl.chain_tails_section (Γ := Γ.color_count fun _ => ℕ × ℕ) pairwise_sup_bound (dl.var _))
        fun π x => ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
      obtain ⟨C, hC⟩ := pl.def_X _ h.1
      exact ⟨⟨C, auxiliary_structure_hensel_lift_main_2.degree_2 ⟨h, hC⟩⟩, h, hC⟩
    · exact hR (extend_graph_with_multiplicities pl Γ n) (Hom.incl_extended_general Γ _ _ _ _) _ (pull_2 dl drop_prefix_x pl Γ pairwise_sup_bound)
  · intro G h0
    let l := (UniqueFactorizationMonoid.factors G).toList
    have hl : ∀ i : Fin l.length, Irreducible (l.get i) := fun i =>
      UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.1 (List.get_mem l i))
    choose T hT using fun i => pl.def_X _ (hl i)
    refine ⟨l.length, T, fun C hC => ?_⟩
    obtain ⟨G', hi, h_forall_k_j, hG'⟩ := pl.irreducible_of_monic_mod_maximal C G h0 hC
    obtain ⟨q, hq, ha⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h0 hi h_forall_k_j
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 hq : q ∈ l)
    obtain ⟨u, hu⟩ := ha
    exact ⟨i, T_r_determine_point dl drop_prefix_x pl (hl i) (by rw [← hu, map_mul, hG', zero_mul]) (hT i)⟩
  · intro P _ n pairwise_sup_bound
    exact ⟨extend_graph_with_multiplicities pl (.lift_to_extended_index P) n, Hom.incl_extended_general _ _ _ _ _, _, pull_2 dl drop_prefix_x pl (.lift_to_extended_index P) pairwise_sup_bound, fun π => π, admissible_growth.id',
      fun _ => rfl, fun π C₀ h => ⟨⟨PUnit.unit, ⟨C₀, h⟩⟩, rfl⟩⟩

end bounded_height_framework.algebraic_independence_bounding
