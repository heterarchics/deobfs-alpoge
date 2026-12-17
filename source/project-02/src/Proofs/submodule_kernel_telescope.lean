import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace main_theorem_30

def G {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y'] [Module Ω Y']
    (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y') (S : Set ι) : Submodule Ω Y :=
  U ⊓ ⨅ j ∈ S, LinearMap.ker (p j)

section
variable {Ω Y Y' ι : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] {U : Submodule Ω Y} {p : ι → Y →ₗ[Ω] Y'}

theorem mem_G_iff_submodule_kernel_intersection_telescope {S : Set ι} {φ : Y} : φ ∈ G U p S ↔ φ ∈ U ∧ ∀ j ∈ S, p j φ = 0 := by
  simp [G, Submodule.mem_iInf]

theorem G_empty_eq_U : G U p ∅ = U := by
  ext φ; simp [mem_G_iff_submodule_kernel_intersection_telescope]

theorem G_univ_eq_bot (h : ∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) : G U p Set.univ = ⊥ := by
  ext φ
  simp only [mem_G_iff_submodule_kernel_intersection_telescope, Set.mem_univ, true_implies, Submodule.mem_bot]
  exact ⟨fun h' => h φ h'.1 h'.2, fun h' => by subst h'; simp⟩

theorem G_succ_inter_ker [LinearOrder ι] (i : ι) :
    G U p {j | i < j} ⊓ LinearMap.ker (p i) = G U p {j | i ≤ j} := by
  ext φ
  simp only [Submodule.mem_inf, mem_G_iff_submodule_kernel_intersection_telescope, Set.mem_setOf_eq, LinearMap.mem_ker]
  constructor
  · rintro ⟨⟨hU, h⟩, hi⟩
    exact ⟨hU, fun j hj => (lt_or_eq_of_le hj).elim (h j) fun e => e ▸ hi⟩
  · rintro ⟨hU, h⟩
    exact ⟨⟨hU, fun j hj => h j hj.le⟩, h i le_rfl⟩

theorem rank_nullity_submodule_kernel_intersection_telescope (W : Submodule Ω Y) [FiniteDimensional Ω W] (f : Y →ₗ[Ω] Y') :
    finrank Ω (W.map f) + finrank Ω (W ⊓ LinearMap.ker f : Submodule Ω Y) = finrank Ω W := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

end

theorem telescope {ι M : Type} [Fintype ι] [LinearOrder ι] [AddCommGroup M] (f : Set ι → M) :
    ∑ i, (f {j | i < j} - f {j | i ≤ j}) = f ∅ - f Set.univ := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  let e : Fin n ≃o ι := Fintype.orderIsoFinOfCardEq ι hn
  let g : ℕ → M := fun k => f {j | k ≤ ((e.symm j : Fin n) : ℕ)}
  have h1 : ∀ i,
      {j | i < j} = {j | ((e.symm i : Fin n) : ℕ) + 1 ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, Nat.add_one_le_iff, ← Fin.lt_iff_val_lt_val, e.symm.lt_iff_lt]
  have h2 : ∀ i,
      {j | i ≤ j} = {j | ((e.symm i : Fin n) : ℕ) ≤ ((e.symm j : Fin n) : ℕ)} := by
    intro i; ext j
    simp only [Set.mem_setOf_eq, ← Fin.le_iff_val_le_val, e.symm.le_iff_le]
  have h3 : {j : ι | n ≤ ((e.symm j : Fin n) : ℕ)} = ∅ := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (e.symm j).isLt
  have h4 : {j : ι | 0 ≤ ((e.symm j : Fin n) : ℕ)} = Set.univ := by
    ext j; simp
  calc ∑ i, (f {j | i < j} - f {j | i ≤ j})
      = ∑ i, (g (((e.symm i : Fin n) : ℕ) + 1) - g ((e.symm i : Fin n) : ℕ)) :=
        Finset.sum_congr rfl fun i _ => by rw [h1, h2]
    _ = ∑ k : Fin n, (g ((k : ℕ) + 1) - g k) :=
        Fintype.sum_equiv e.symm.toEquiv _ _ fun _ => rfl
    _ = ∑ k ∈ Finset.range n, (g (k + 1) - g k) :=
        Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n
    _ = g n - g 0 := Finset.sum_range_sub g n
    _ = f ∅ - f Set.univ := by simp only [g, h3, h4]

theorem norm_bot_eq_zero {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] (hI : integral_axioms (step_mean (L := L) (t := t))) (ν : ring_hom_data L t → Y → ℝ≥0) :
    volume_of_submodule ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  have h : ∀ b : ring_hom_data L t, neg_log (atom_2 Ω (ν b) (lift_to_extended_index (⊥ : Submodule Ω Y))) = 0 := by
    intro b
    simp [atom_2, Finset.univ_eq_empty, valuation_one_eq_zero_reduced_basis_valuation]
  show step_mean (fun b => neg_log (atom_2 Ω (ν b) (lift_to_extended_index (⊥ : Submodule Ω Y)))) = 0
  simp_rw [h]
  exact hI.zero_2

theorem finite_dim_of_norm {L Ω Y : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y]
    [Module Ω Y] {ν : ring_hom_data L t → Y → ℝ≥0} {W : Submodule Ω Y} (h : admissible_norm ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

end main_theorem_30

theorem main_theorem_30 : base_implies_flag_decomposition := by
  intro hB L Ω _ _ _ t ht Y Y' ι _ _ _ _ _ _ ν U p hU hinj
  have hD := hB.2.degree L Ω t ht Y Y' Y'
  have hI := (hB.2.mean L Ω t ht).integral_axioms_2
  let F : ι → Submodule Ω Y := fun i => main_theorem_30.G U p {j | i < j}
  have hF : ∀ i, admissible_norm ν (F i) := fun i => hD.sub ν U _ hU inf_le_left
  have h_exists_f_3 : ∀ i, FiniteDimensional Ω (F i) := fun i => main_theorem_30.finite_dim_of_norm (hF i)
  have pairwise_disjoint_2 : FiniteDimensional Ω U := main_theorem_30.finite_dim_of_norm hU
  refine ⟨fun i b => derivation_quotient_rule_derivation_quotient_extension (ν b) (p i) (F i), fun i => (F i).map (p i), ?_, ?_,
    fun i => ⟨(hD.derivation_quotient_well_defined_derivation_quotient_extension ν (p i) (F i) (hF i)).1, ?_, ?_⟩⟩
  · have key : ∀ i, (finrank Ω ((F i).map (p i)) : ℤ) =
        (finrank Ω (main_theorem_30.G U p {j | i < j}) : ℤ) -
          finrank Ω (main_theorem_30.G U p {j | i ≤ j}) := by
      intro i
      have := main_theorem_30.rank_nullity_submodule_kernel_intersection_telescope (F i) (p i)
      rw [main_theorem_30.G_succ_inter_ker] at this
      change (finrank Ω ((F i).map (p i)) : ℤ) = (finrank Ω (F i) : ℤ) - _
      omega
    have hs : ∑ i, ((finrank Ω (main_theorem_30.G U p {j | i < j}) : ℤ) -
        finrank Ω (main_theorem_30.G U p {j | i ≤ j})) =
        (finrank Ω (main_theorem_30.G U p ∅) : ℤ) - finrank Ω (main_theorem_30.G U p Set.univ) :=
      main_theorem_30.telescope (fun S => (finrank Ω (main_theorem_30.G U p S) : ℤ))
    rw [main_theorem_30.G_empty_eq_U, main_theorem_30.G_univ_eq_bot hinj, finrank_bot, Nat.cast_zero, sub_zero,
      ← Finset.sum_congr rfl fun i _ => key i] at hs
    exact_mod_cast hs.symm
  · have key : ∀ i, volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) (p i) (F i)) ((F i).map (p i)) =
        volume_of_submodule ν (main_theorem_30.G U p {j | i < j}) - volume_of_submodule ν (main_theorem_30.G U p {j | i ≤ j}) := by
      intro i
      rw [(hD.derivation_quotient_well_defined_derivation_quotient_extension ν (p i) (F i) (hF i)).2, main_theorem_30.G_succ_inter_ker]
    have hs := main_theorem_30.telescope (fun S => volume_of_submodule ν (main_theorem_30.G U p S))
    simp only [← key, main_theorem_30.G_empty_eq_U, main_theorem_30.G_univ_eq_bot hinj, main_theorem_30.norm_bot_eq_zero hI, sub_zero] at hs
    exact hs.symm
  · intro φ hφ frame_derivative_formula
    have gal_embeddings_transitivity : φ ∈ F i := main_theorem_30.mem_G_iff_submodule_kernel_intersection_telescope.mpr ⟨hφ, frame_derivative_formula⟩
    exact ⟨Submodule.mem_map_of_mem gal_embeddings_transitivity, fun b => seminorm_map_le_original (p i) gal_embeddings_transitivity⟩
  · intro b a ha
    obtain ⟨v, frame_derivative_formula, hva, heq⟩ :=
      ((hB.2.norm Ω Y Y' b.1).valuation_preserved_2 (ν b) (p i) (F i) ((hF i).1 b)).2 a ha
    obtain ⟨hvU, cons_le_sum_pairs⟩ := main_theorem_30.mem_G_iff_submodule_kernel_intersection_telescope.mp frame_derivative_formula
    exact ⟨v, hvU, cons_le_sum_pairs, hva, heq⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
