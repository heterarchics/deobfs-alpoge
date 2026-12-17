import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace valuation_linear_independence

variable {L K : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K]

theorem frame_K_nonzero (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) {a b : K} (ha : a ≠ 0) (hb : P.upper_tail_sup (P.to_fin_conversion a + 1) b) :
    a + b ≠ 0 := by
  intro h
  have hb' : b = -a := eq_neg_of_add_eq_zero_right h
  rcases hb with corollary_Q | hb1
  · rw [corollary_Q] at hb'
    exact ha (neg_eq_zero.1 hb'.symm)
  · rw [hb', P.valuation_neg_symmetry hC.valuation_log_index_multiplicative_height_valuation_decompositio] at hb1
    omega

theorem algebraic_independent_cons (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) {ι : Type} (v : ι → K) (frame_derivative_formula : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => P.to_fin_conversion (v i)) : LinearIndependent L v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have kernel_nonzero : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, exists_orthogonal_nilpotent_element⟩ := (s.filter fun j => g j ≠ 0).exists_min_image (fun j => P.to_fin_conversion (v j)) kernel_nonzero
  have h1 : ∑ j ∈ s.filter (fun j => g j ≠ 0), g j • v j = ∑ j ∈ s, g j • v j :=
    Finset.sum_filter_of_ne fun x _ hx h0 => hx (by rw [h0, zero_smul])
  have hmem := Finset.mem_filter.1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have ha : g i0 • v i0 ≠ 0 := smul_ne_zero hmem.2 (frame_derivative_formula i0)
  have h_base_change_neg : P.to_fin_conversion (g i0 • v i0) = P.to_fin_conversion (v i0) := by
    rw [Algebra.smul_def]
    exact P.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base hmem.2 _
  have h_prod_bound : P.upper_tail_sup (P.to_fin_conversion (g i0 • v i0) + 1) (∑ j ∈ (s.filter fun j => g j ≠ 0).erase i0, g j • v j) := by
    apply P.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    have h_gj_eq_zero := (Finset.mem_filter.1 hjs).2
    right
    rw [h_base_change_neg, Algebra.smul_def, P.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base h_gj_eq_zero]
    have h2 := exists_orthogonal_nilpotent_element j hjs
    have h3 : P.to_fin_conversion (v j) ≠ P.to_fin_conversion (v i0) := fun h => hji (hinj h)
    omega
  exact frame_K_nonzero hC P ha h_prod_bound ((Finset.add_sum_erase _ (fun j => g j • v j) kernel_preservation_bounded_height_polynomials_and_eigenform_exi).trans (h1.trans hg))

theorem index_indicator (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) (W : Submodule L K) [Module.Finite L W] :
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.to_fin_conversion q = j := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set ℤ, S = {j | ∃ q ∈ W, q ≠ 0 ∧ P.to_fin_conversion q = j} := ⟨_, rfl⟩
  have h_mem_filter_5 : ∀ j, j ∈ S ↔ ∃ q ∈ W, q ≠ 0 ∧ P.to_fin_conversion q = j := by intro j; rw [hS]; rfl
  have approx_z_exists : ∀ j ∈ S, ∃ q, q ∈ W ∧ q ≠ 0 ∧ P.to_fin_conversion q = j := fun j hj => by
    obtain ⟨q, hq, h0, ho⟩ := (h_mem_filter_5 j).1 hj
    exact ⟨q, hq, h0, ho⟩
  choose! pick hpW hp0 hpo using approx_z_exists
  have hli : ∀ T : Finset ℤ, (↑T ⊆ S) → T.card ≤ finrank L W := by
    intro T hT
    have hind : LinearIndependent L (fun j : T => (⟨pick j, hpW j (hT j.2)⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      apply algebraic_independent_cons hC P
      · intro j
        exact hp0 j (hT j.2)
      · intro a b h
        change P.to_fin_conversion (pick a) = P.to_fin_conversion (pick b) at h
        rw [hpo a (hT a.2), hpo b (hT b.2)] at h
        exact Subtype.ext h
    have := hind.fintype_card_le_finrank
    simpa using this
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, h_continuous_4⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank L W + 1)
    have := hli T hT
    omega
  have h_degree_bound_11 : ∀ j, j ∈ hfin.toFinset ↔ j ∈ S := fun j => hfin.mem_toFinset
  have h_deformation : ∀ n : ℕ, ∀ w ∈ W, (hfin.toFinset.filter (fun j => P.to_fin_conversion w ≤ j)).card ≤ n →
      w ∈ Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    intro n
    induction n with
    | zero =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      · exfalso
        have hm : P.to_fin_conversion w ∈ hfin.toFinset.filter (fun j => P.to_fin_conversion w ≤ j) :=
          Finset.mem_filter.2 ⟨(h_degree_bound_11 _).2 ((h_mem_filter_5 _).2 ⟨w, hw, hw0, rfl⟩), le_refl _⟩
        have := Finset.card_pos.2 ⟨_, hm⟩
        omega
    | succ n ih =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      have h_mem_filter_10 : P.to_fin_conversion w ∈ S := (h_mem_filter_5 _).2 ⟨w, hw, hw0, rfl⟩
      have hb := hpW _ h_mem_filter_10
      have corollary_Q := hp0 _ h_mem_filter_10
      have hbo := hpo _ h_mem_filter_10
      have hmem : P.val (w / pick (P.to_fin_conversion w)) • pick (P.to_fin_conversion w) ∈
          Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
          (Finset.mem_image_of_mem pick ((h_degree_bound_11 _).2 h_mem_filter_10))))
      have hw' : w - P.val (w / pick (P.to_fin_conversion w)) • pick (P.to_fin_conversion w) ∈ W := W.sub_mem hw (W.smul_mem _ hb)
      have zero_character_bounded_denominator : P.to_fin_conversion (w / pick (P.to_fin_conversion w)) = 0 := by
        rw [P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hw0 corollary_Q, hbo, sub_self]
      have hx := P.val_residue_exists hC.val_residue_approx (Or.inr zero_character_bounded_denominator.ge : P.upper_tail_sup 0 (w / pick (P.to_fin_conversion w)))
      have fiber_product_construction : w - P.val (w / pick (P.to_fin_conversion w)) • pick (P.to_fin_conversion w) =
          pick (P.to_fin_conversion w) * (w / pick (P.to_fin_conversion w) - algebraMap L K (P.val (w / pick (P.to_fin_conversion w)))) := by
        rw [Algebra.smul_def]
        field_simp
        try ring
      have independent_on_Z : P.upper_tail_sup (P.to_fin_conversion w + 1) (w - P.val (w / pick (P.to_fin_conversion w)) • pick (P.to_fin_conversion w)) := by
        rw [fiber_product_construction]
        exact P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (Or.inr (le_of_eq hbo.symm)) hx
      by_cases h0 : w - P.val (w / pick (P.to_fin_conversion w)) • pick (P.to_fin_conversion w) = 0
      · rw [sub_eq_zero.1 h0]; exact hmem
      have hlt : P.to_fin_conversion w < P.to_fin_conversion (w - P.val (w / pick (P.to_fin_conversion w)) • pick (P.to_fin_conversion w)) := by
        rcases independent_on_Z with h | h
        · exact absurd h h0
        · omega
      have hsub : hfin.toFinset.filter (fun i => P.to_fin_conversion (w - P.val (w / pick (P.to_fin_conversion w)) • pick (P.to_fin_conversion w)) ≤ i)
          ⊂ hfin.toFinset.filter (fun i => P.to_fin_conversion w ≤ i) := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨P.to_fin_conversion w, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
        · exact Finset.mem_filter.2 ⟨(h_degree_bound_11 _).2 h_mem_filter_10, le_refl _⟩
        · rw [Finset.mem_filter]
          omega
      have hcard := Finset.card_lt_card hsub
      have h2 := ih _ hw' (by omega)
      have h3 : w = (w - P.val (w / pick (P.to_fin_conversion w)) • pick (P.to_fin_conversion w)) +
          P.val (w / pick (P.to_fin_conversion w)) • pick (P.to_fin_conversion w) := by abel
      rw [h3]
      exact Submodule.add_mem _ h2 hmem
  have heq : W = Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    apply le_antisymm
    · intro w hw
      exact h_deformation _ w hw le_rfl
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hpW j ((h_degree_bound_11 j).1 hj)
  refine ⟨hfin.toFinset, le_antisymm (hli _ (by simp)) ?_, fun j => by rw [h_degree_bound_11, h_mem_filter_5]⟩
  calc finrank L W = finrank L (Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K)) := by
        rw [← heq]
    _ ≤ (hfin.toFinset.image pick).card := finrank_span_finset_le_card _
    _ ≤ hfin.toFinset.card := Finset.card_image_le

end valuation_linear_independence

theorem main_result_from_lattice_reduction : valuation_rank_from_lattice_axioms := by
  intro hC L K _ _ _ _ P
  exact ⟨fun ι v frame_derivative_formula hinj => valuation_linear_independence.algebraic_independent_cons hC P v frame_derivative_formula hinj, fun W _ => valuation_linear_independence.index_indicator hC P W⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
