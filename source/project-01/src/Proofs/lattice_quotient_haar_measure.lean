import Mathlib.Algebra.Module.ZLattice.Covolume

open scoped NNReal ENNReal nonZeroDivisors Classical
open MeasureTheory
open scoped Pointwise

namespace bounded_height_framework_2.algebraic_number_theory_minkowski

section section_start_2

variable {E : Type*} [NormedAddCommGroup E] {L L' : Submodule ℤ E}

private abbrev submodule_intersection_addsubgroup (L L' : Submodule ℤ E) : AddSubgroup L :=
  AddSubgroup.comap L.subtype.toAddMonoidHom L'.toAddSubgroup

private noncomputable def quotient_prod_equiv_submodule (h : L' ≤ L) : (L ⧸ submodule_intersection_addsubgroup L L') × L' ≃ L :=
  Equiv.ofBijective (fun p => p.1.out + ⟨p.2, h p.2.2⟩) (by
    constructor
    · rintro ⟨q₁, m₁⟩ ⟨q₂, m₂⟩ heq
      have hq : q₁ = q₂ := by
        have key : ∀ (q : L ⧸ submodule_intersection_addsubgroup L L') (m : L'),
            (QuotientAddGroup.mk (q.out + ⟨m, h m.2⟩) : L ⧸ submodule_intersection_addsubgroup L L') = q := by
          intro q m
          rw [← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq]
          simp
        rw [← key q₁ m₁, ← key q₂ m₂]
        exact congrArg _ heq
      subst hq
      have := add_left_cancel heq
      have hm : (m₁ : E) = m₂ := congrArg (fun x : L => (x : E)) this
      exact Prod.ext rfl (Subtype.ext hm)
    · intro l
      refine ⟨(QuotientAddGroup.mk l, ⟨((-(QuotientAddGroup.mk l : L ⧸ submodule_intersection_addsubgroup L L').out + l : L) : E), ?_⟩), ?_⟩
      · have := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (QuotientAddGroup.mk l : L ⧸ submodule_intersection_addsubgroup L L'))
        simpa using this
      · apply Subtype.ext
        simp)

private theorem quotient_prod_equiv_coeq (h : L' ≤ L) (p : (L ⧸ submodule_intersection_addsubgroup L L') × L') :
    ((quotient_prod_equiv_submodule h p : L) : E) = ((p.1.out : L) : E) + p.2 := rfl

private theorem haar_measure_fundamental_domain_coset_sum [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology L'] [IsZLattice ℝ L'] (h : L' ≤ L) {F G : Set E} (hF : IsAddFundamentalDomain L F μ)
    (hG : IsAddFundamentalDomain L' G μ) {A : Set E} (hA : ∀ l : L, l +ᵥ A = A) :
    μ (A ∩ G) = ∑' _q : L ⧸ submodule_intersection_addsubgroup L L', μ (A ∩ F) := by
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  have : VAddInvariantMeasure L' E μ := (inferInstance : VAddInvariantMeasure L'.toAddSubgroup E μ)
  rw [hF.measure_eq_tsum]
  have h1 : ∀ l : L, (l +ᵥ (A ∩ G)) ∩ F = (A ∩ F) ∩ (l +ᵥ G) := by
    intro l
    rw [Set.vadd_set_inter, hA l]
    ext x; simp only [Set.mem_inter_iff]; tauto
  simp_rw [h1]
  rw [← (quotient_prod_equiv_submodule h).tsum_eq, ENNReal.tsum_prod']
  congr 1
  funext q
  rw [(hG.vadd_of_comm ((q.out : L) : E)).measure_eq_tsum' (A ∩ F)]
  congr 1
  funext m
  congr 2
  ext x
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def, vadd_eq_add, quotient_prod_equiv_coeq]
  rw [show -(((q.out : L) : E) + m) + x = -((q.out : L) : E) + (-(m : E) + x) by abel]

end section_start_2

theorem haar_measure_lattice_translation_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {L L' : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L'] [IsZLattice ℝ L']
    (h : L' ≤ L) {F G : Set E} (hF : IsAddFundamentalDomain L F μ) (hG : IsAddFundamentalDomain L' G μ)
    (T : Set E) :
    μ ({y | ∃ l ∈ L, y + l ∈ T} ∩ G) * μ F ≤ μ T * μ G := by
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  set P : Set E := {y | ∃ l ∈ L, y + l ∈ T} with h_p_def_4
  have hP : ∀ l : L, l +ᵥ P = P := by
    intro l
    ext y
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, h_p_def_4, Set.mem_ofPred_eq, Submodule.vadd_def, vadd_eq_add]
    constructor
    · rintro ⟨m, hm, h_applied_15⟩
      exact ⟨-(l : E) + m, L.add_mem (L.neg_mem l.2) hm, by convert h_applied_15 using 1; abel⟩
    · rintro ⟨m, hm, h_applied_15⟩
      exact ⟨(l : E) + m, L.add_mem l.2 hm, by convert h_applied_15 using 1; abel⟩
  have hU : ∀ l : L, l +ᵥ (Set.univ : Set E) = Set.univ := fun l => Set.vadd_set_univ
  have h_intro_var_70 : μ (P ∩ F) ≤ μ T := by
    rw [hF.measure_eq_tsum T]
    calc μ (P ∩ F) ≤ μ (⋃ l : L, (l +ᵥ T) ∩ F) := by
          apply measure_mono
          rintro y ⟨⟨m, hm, h_applied_15⟩, primitive_recursive_primitive_recursive_approximation_3⟩
          refine Set.mem_iUnion.mpr ⟨-⟨m, hm⟩, ?_, primitive_recursive_primitive_recursive_approximation_3⟩
          rw [Set.mem_vadd_set_iff_neg_vadd_mem]
          simpa [Submodule.vadd_def, add_comm] using h_applied_15
      _ ≤ ∑' l : L, μ ((l +ᵥ T) ∩ F) := measure_iUnion_le _
  calc μ (P ∩ G) * μ F = ∑' _q : L ⧸ submodule_intersection_addsubgroup L L', μ (P ∩ F) * μ F := by
        rw [haar_measure_fundamental_domain_coset_sum h hF hG hP, ENNReal.tsum_mul_right]
    _ ≤ ∑' _q : L ⧸ submodule_intersection_addsubgroup L L', μ T * μ F := by gcongr
    _ = μ T * μ G := by
        rw [← Set.univ_inter G, haar_measure_fundamental_domain_coset_sum h hF hG hU, ENNReal.tsum_mul_left]
        simp

end bounded_height_framework_2.algebraic_number_theory_minkowski
