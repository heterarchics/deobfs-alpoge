import Proofs.empty_module_5
import Proofs.frame_valuation_partial_fractions

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open reduced_basis_valuation frame_valuation_partial_fractions
open scoped Classical

theorem valuation_subring_property_valuation_main_theorems : val_prop_6 := by
  intro hC hO
  unfold frame_residue_sum_formula property_transfer_to_separable
  intro k K _ _ _ _ X s b hb η hη
  obtain ⟨pred_trace, -, -, hfin, add_order_eq_n⟩ := hO k K X s b hb
  let F : k → Finset (valuation_subring_data_reduced_basis_valuation k K) := fun c => (hfin c).toFinset
  have hmem : ∀ c P, P ∈ F c ↔ P ∈ fiber_of_p X c := fun c P => (hfin c).mem_toFinset
  have hrs : ∀ c (f : K), (∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), X.residue_map_abbrev y f) =
      ∑ P ∈ F c, X.residue_map_abbrev P f := fun c f => finsum_mem_eq_finite_toFinset_sum (fun y => X.residue_map_abbrev y f) (hfin c)
  have h_zmod_reduction : ∀ i, int_to_zmod_reduction X (b i) η = ∑ P ∈ F (b i), X.residue_map_abbrev P η := fun i => hrs (b i) η
  have hdisj : ∀ i j, i ≠ j → Disjoint (F (b i)) (F (b j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hi hj
    rw [hmem] at hi hj
    exact hij (hb.inj ((((add_order_eq_n P).2 _ hi).2.1).symm.trans ((add_order_eq_n P).2 _ hj).2.1))
  let U : Finset (valuation_subring_data_reduced_basis_valuation k K) := Finset.univ.biUnion fun i => F (b i)
  have hU : ∀ f : K, ∑ P ∈ U, X.residue_map_abbrev P f = ∑ i, ∑ P ∈ F (b i), X.residue_map_abbrev P f :=
    fun f => Finset.sum_biUnion fun i _ j _ hij => hdisj i j hij
  have h_not_in_lead : ∀ P, P ∉ U → ∀ i, P ∉ fiber_of_p X (b i) := fun P hP i hi =>
    hP (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hmem _ _).mpr hi⟩)
  refine ⟨?_, ?_⟩
  · have h0 := valuation_sum_zero hC X η U fun P hP => valuation_vanishes_outside_poles X b hC hO hb hη P (h_not_in_lead P hP)
    rw [hU] at h0
    rw [Finset.sum_congr rfl fun i _ => h_zmod_reduction i]
    exact h0
  · intro c hc
    have hcF : ∀ i, Disjoint (F c) (F (b i)) := by
      intro i
      rw [Finset.disjoint_left]
      intro P h1 h2
      rw [hmem] at h1 h2
      exact hc ⟨i, (((add_order_eq_n P).2 _ h2).2.1).symm.trans ((add_order_eq_n P).2 _ h1).2.1⟩
    have hdU : Disjoint (F c) U := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i _ => hcF i
    have h0 := valuation_sum_zero hC X (η / (X.x - algebraMap k K c)) (F c ∪ U) fun P hP => by
      rw [Finset.mem_union, not_or] at hP
      exact valuation_vanishes_outside_poles_shifted X b hC hO hb hη c P (fun h => hP.1 ((hmem _ _).mpr h)) (h_not_in_lead P hP.2)
    rw [Finset.sum_union hdU, hU] at h0
    have h1 : ∑ P ∈ F c, X.residue_map_abbrev P (η / (X.x - algebraMap k K c)) = ∑ P ∈ F c, P.val η :=
      Finset.sum_congr rfl fun P hP => partial_fraction_eval_at_nonroot X b hC hO hb hη c hc P ((hmem _ _).mp hP)
    have h2 : ∀ i, ∑ P ∈ F (b i), X.residue_map_abbrev P (η / (X.x - algebraMap k K c)) =
        int_to_zmod_reduction X (b i) η / (b i - c) := by
      intro i
      rw [h_zmod_reduction i, Finset.sum_div]
      exact Finset.sum_congr rfl fun P hP =>
        partial_fraction_eval_at_root X b hC hO hb hη c i (fun h => hc ⟨i, h.symm⟩) P ((hmem _ _).mp hP)
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i] at h0
    have frame_derivative_formula : (∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), y.val η) =
        ∑ P ∈ F c, P.val η := finsum_mem_eq_finite_toFinset_sum (fun y : valuation_subring_data_reduced_basis_valuation k K => y.val η) (hfin c)
    have hneg : ∀ i, int_to_zmod_reduction X (b i) η / (c - b i) = -(int_to_zmod_reduction X (b i) η / (b i - c)) := fun i => by
      rw [← neg_sub, div_neg]
    rw [frame_derivative_formula, Finset.sum_congr rfl fun i _ => hneg i, Finset.sum_neg_distrib]
    linear_combination h0

end bounded_height_framework.scheme_height_bounds.Val
