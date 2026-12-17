import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace main_result_46

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y]

def bounded_hull (S : Finset Y) : (S → Ω) →ₗ[Ω] Y := Fintype.linearCombination Ω fun x : S => (x : Y)

def index_shift_fn (b : Valuation Ω ℝ≥0) (S : Finset Y) (z : S → Ω) : ℝ≥0 := Finset.univ.sup fun j => b (z j)

def ext (S : Finset Y) (v : S → Ω) (y : Y) : Ω := if h : y ∈ S then v ⟨y, h⟩ else 0

omit [AddCommGroup Y] [Module Ω Y] in
theorem ext_of_mem (S : Finset Y) (v : S → Ω) {s : Y} (hs : s ∈ S) : ext S v s = v ⟨s, hs⟩ := by
  simp [ext, hs]

theorem sum_ext (S : Finset Y) (v : S → Ω) : ∑ s ∈ S, ext S v s • s = bounded_hull S v := by
  rw [bounded_hull, Fintype.linearCombination_apply, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun x _ => by rw [ext_of_mem S v x.2]

omit [AddCommGroup Y] [Module Ω Y] in
theorem valuation_coefficient_upper_bound (b : Valuation Ω ℝ≥0) (S : Finset Y) (v : S → Ω) (j : S) : b (v j) ≤ index_shift_fn b S v :=
  Finset.le_sup (f := fun j => b (v j)) (Finset.mem_univ j)

theorem map_is_span (S : Finset Y) : (⊤ : Submodule Ω (S → Ω)).map (bounded_hull S) = .span Ω (S : Set Y) := by
  rw [Submodule.map_top, bounded_hull, Fintype.range_linearCombination]
  congr 1
  ext y
  simp

theorem le (b : Valuation Ω ℝ≥0) (S : Finset Y) (c : Y → Ω) (r : ℝ≥0) (h : ∀ s ∈ S, b (c s) ≤ r) :
    norm_closure b (S : Set Y) (∑ s ∈ S, c s • s) ≤ r := by
  refine csInf_le (OrderBot.bddBelow _) ⟨S.card, fun i => c (S.equivFin.symm i),
    fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
    fun i => h _ (S.equivFin.symm i).2, ?_⟩
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp S.equivFin.symm]

theorem eq (b : Valuation Ω ℝ≥0) (S : Finset Y) (φ : Y) (v : S → Ω) (frame_derivative_formula : bounded_hull S v = φ)
    (hq : index_shift_fn b S v = derivation_quotient_rule_derivation_quotient_extension (index_shift_fn b S) (bounded_hull S) ⊤ φ) :
    norm_closure b (S : Set Y) φ = derivation_quotient_rule_derivation_quotient_extension (index_shift_fn b S) (bounded_hull S) ⊤ φ := by
  apply le_antisymm
  · rw [← hq, ← frame_derivative_formula, ← sum_ext]
    exact le b S _ _ fun s hs => by rw [ext_of_mem S v hs]; exact valuation_coefficient_upper_bound b S v _
  · refine le_csInf ⟨index_shift_fn b S v, S.card, fun i => v (S.equivFin.symm i),
      fun i => (S.equivFin.symm i : Y), fun i => (S.equivFin.symm i).2,
      fun i => valuation_coefficient_upper_bound b S v _, ?_⟩ ?_
    · rw [← frame_derivative_formula, bounded_hull, Fintype.linearCombination_apply, ← Equiv.sum_comp S.equivFin.symm]
    · rintro s ⟨n, c, q, q_in_set, hc, hs⟩
      let g : Fin n → S := fun i => ⟨q i, q_in_set i⟩
      let w : S → Ω := fun x => ∑ i with g i = x, c i
      have hw : bounded_hull S w = φ := by
        rw [hs, bounded_hull, Fintype.linearCombination_apply, ← Finset.sum_fiberwise Finset.univ g]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← (Finset.mem_filter.1 hi).2]
      have hmem : index_shift_fn b S w ∈ {s | ∃ v ∈ (⊤ : Submodule Ω (S → Ω)), bounded_hull S v = φ ∧ index_shift_fn b S v = s} :=
        ⟨w, Submodule.mem_top, hw, rfl⟩
      refine (csInf_le (OrderBot.bddBelow _) hmem).trans ?_
      exact Finset.sup_le fun x _ => b.map_sum_le fun i _ => hc i

end main_result_46

theorem main_result_46 : order_prop_single := by
  intro hB hD L Ω _ _ _ t ht Y _ _ S
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ j : S, has_nat_size (fun _ : ring_hom_data L t => (1 : ℝ≥0)) := fun _ =>
    ⟨fun b => ⟨1, one_ne_zero, map_one b.1⟩, by
      convert (zero_satisfies_reduced_basis_valuation : finite_dg_structure (0 : ring_hom_data L t → ℝ)) using 1
      funext b
      simp [neg_log]⟩
  have hA := (hD L Ω t ht S (fun _ _ => 1) log_height_upper_bound_height_bounds_and_monotonicity).1
  have hd : ∀ b : ring_hom_data L t, const_map_witt_vector_valuation_filtration_2 (fun (_ : S) _ => (1 : ℝ≥0)) b = main_result_46.index_shift_fn b.1 S := by
    intro b
    funext z
    simp [const_map_witt_vector_valuation_filtration_2, main_result_46.index_shift_fn]
  have hA' : admissible_norm (fun b : ring_hom_data L t => main_result_46.index_shift_fn b.1 S) ⊤ := hA.congr fun b z _ => by rw [hd]
  have v_le_bound_expr : ∀ b : ring_hom_data L t, ∀ φ ∈ Submodule.span Ω (S : Set Y),
      norm_closure b.1 (S : Set Y) φ = derivation_quotient_rule_derivation_quotient_extension (main_result_46.index_shift_fn b.1 S) (main_result_46.bounded_hull S) ⊤ φ ∧
      ∃ v : S → Ω, main_result_46.bounded_hull S v = φ ∧
        main_result_46.index_shift_fn b.1 S v = derivation_quotient_rule_derivation_quotient_extension (main_result_46.index_shift_fn b.1 S) (main_result_46.bounded_hull S) ⊤ φ := by
    intro b φ hφ
    rw [← main_result_46.map_is_span] at hφ
    obtain ⟨v, -, frame_derivative_formula, hq⟩ := ((hB.2.norm Ω (S → Ω) Y b.1).valuation_preserved_2 _ _ _ (hA'.1 b)).2 φ hφ
    exact ⟨main_result_46.eq b.1 S φ v frame_derivative_formula hq, v, frame_derivative_formula, hq⟩
  refine ⟨?_, fun b φ hφ r => ⟨fun h => ?_, ?_⟩⟩
  · have hQ := ((hB.2.degree L Ω t ht (S → Ω) Y Y).derivation_quotient_well_defined_derivation_quotient_extension _ (main_result_46.bounded_hull S) ⊤ hA').1
    rw [main_result_46.map_is_span] at hQ
    exact hQ.congr fun b φ hφ => ((v_le_bound_expr b φ hφ).1).symm
  · obtain ⟨heq, v, frame_derivative_formula, hq⟩ := v_le_bound_expr b φ hφ
    refine ⟨main_result_46.ext S v, fun s hs => ?_, by rw [main_result_46.sum_ext, frame_derivative_formula]⟩
    rw [main_result_46.ext_of_mem S v hs]
    exact (main_result_46.valuation_coefficient_upper_bound b.1 S v _).trans (hq.trans heq.symm ▸ h)
  · rintro ⟨c, hc, rfl⟩
    exact main_result_46.le b.1 S c r hc

end bounded_height_framework.scheme_height_bounds.integral_element_structure
