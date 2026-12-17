import Proofs.lattice_basis_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module Matrix
open scoped Classical

namespace subgroup_index_valuation_bound

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem unit_vector_valuation_bound {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ range_of_embedding M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem index_nonzero_subgroup {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (kernel_nonzero : ((integral_vectors_add_subgroup F n).addSubgroupOf G).index ≠ 0) :
    ((integral_vectors_add_subgroup F n).addSubgroupOf G').index ≠ 0 :=
  fun h => kernel_nonzero (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem index_lower_bound_subgroup_index_valuation_bound (h_fiber_bound_2 : finite_place_valuation_properties) (hfin : subgroup_chain_property)
    (sieve_exists : index_lower_bound_from_place_witt_vector_valuation_filtration_3_2) (h_finite_place_bounds : index_multiplicativity) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : admissibility_condition_witt_vector_valuation_filtration_3 M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ range_of_embedding M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = range_of_embedding M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = bounded_set_for_places M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((integral_vectors_add_subgroup F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', kernel_nonzero⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((integral_vectors_add_subgroup F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (index_nonzero_subgroup hle' kernel_nonzero)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ g3_exists
    obtain ⟨G₁, hG₁⟩ := (h_fiber_bound_2 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (h_fiber_bound_2 F ι n M Φ {w}).2
    have h₁ := ih (fun v ratio_le_sum_cross => ho v (Finset.mem_insert_of_mem ratio_le_sum_cross)) G₁ hG₁
    have h₂ := sieve_exists F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (unit_vector_valuation_bound hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', kernel_nonzero⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG g3_exists
    have h₃ := h_finite_place_bounds F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => unit_vector_valuation_bound hunit v) hG₁ hG₂
      g3_exists (index_nonzero_subgroup hle' kernel_nonzero)
    have h₃' : (((integral_vectors_add_subgroup F n).addSubgroupOf G₁).index : ℝ) *
        ((integral_vectors_add_subgroup F n).addSubgroupOf G₂).index ≤ ((integral_vectors_add_subgroup F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end subgroup_index_valuation_bound

open subgroup_index_valuation_bound in
theorem lattice_bound_derivation_witt_vector_valuation_filtration_3_3 : subgroup_index_valuation_bound := by
  intro hden h_fiber_bound_2 hfin sieve_exists h_finite_place_bounds hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := h_fiber_bound_2 F ι n M Φ T
  obtain ⟨N, hN, h_is_integral_21⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', kernel_nonzero⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, h_det_bound, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => h_is_integral_21 a (hG ▸ ha) k)
  refine ⟨L, hdisc, h_det_bound, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := index_lower_bound_subgroup_index_valuation_bound h_fiber_bound_2 hfin sieve_exists h_finite_place_bounds hst hunit G hG o T ho G' hG'
    have hmono : (((integral_vectors_add_subgroup F n).addSubgroupOf G').index : ℝ) ≤
        ((integral_vectors_add_subgroup F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' kernel_nonzero
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end bounded_height_framework_2.witt_vector_valuation_filtration
