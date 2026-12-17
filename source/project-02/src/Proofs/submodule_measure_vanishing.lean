import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open Module
open scoped NNReal

namespace trivial_measure_integral_zero

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem norm_bot_eq_zero (hI : integral_axioms (step_mean (L := L) (t := t))) (ν : ring_hom_data L t → V → ℝ≥0) :
    volume_of_submodule ν (⊥ : Submodule Ω V) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
  have frame_derivative_formula : ∀ b, atom_2 Ω (ν b) (lift_to_extended_index (⊥ : Submodule Ω V)) = 1 := fun b => by
    simp only [atom_2, Finset.univ_eq_empty, Finset.prod_empty, ciInf_const]
  unfold volume_of_submodule
  simp only [frame_derivative_formula, valuation_one_eq_zero_reduced_basis_valuation]
  exact hI.zero_2

theorem integral_of_constant_function_is_zero (hI : integral_axioms (step_mean (L := L) (t := t))) :
    step_mean (fun _ : ring_hom_data L t => neg_log 1) = 0 := by
  simp only [valuation_one_eq_zero_reduced_basis_valuation]
  exact hI.zero_2

end trivial_measure_integral_zero

open trivial_measure_integral_zero in
theorem opaque_main_result_9 : prop_n_reduced_basis_valuation := by
  intro _ hM hS _ hP _ hL L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν A B hAB
  have hI := (hM L Ω t hb).integral_axioms_2
  have hA : admissible_norm ν A := hS L Ω t hb V V V ν (A ⊔ B) A hAB le_sup_left
  have hB : admissible_norm ν B := hS L Ω t hb V V V ν (A ⊔ B) B hAB le_sup_right
  obtain ⟨hW, w_integral_x⟩ := hP L Ω t hb V V V ν ν A B hA hB
  set μ : ring_hom_data L t → V × V → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2
  let f : V × V →ₗ[Ω] V := LinearMap.coprod LinearMap.id LinearMap.id
  have hf : ∀ p : V × V, f p = p.1 + p.2 := fun p => by simp [f]
  have is_unit_preserved_under_ring_map : (A.prod B).map f = A ⊔ B := by
    rw [LinearMap.map_coprod_prod, Submodule.map_id, Submodule.map_id]
  have h_valuation_prop_3 : finite_dg_structure (fun _ : ring_hom_data L t => neg_log 1) := by simp only [valuation_one_eq_zero_reduced_basis_valuation]; exact zero_satisfies_reduced_basis_valuation
  have hsum : ∀ b, ∀ v ∈ A.prod B, ν b (f v) ≤ 1 * μ b v := by
    rintro b ⟨x, y⟩ frame_derivative_formula
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp frame_derivative_formula
    obtain ⟨r, e, hs, hon⟩ := hAB.1 b
    rw [one_mul, hf]
    exact hon.c_plus_8_le_C (hs ▸ Submodule.mem_sup_left hx) (hs ▸ Submodule.mem_sup_right hy)
  have h1 := hL L Ω t hb (V × V) V V'' μ ν f (A.prod B) (fun _ => 1) hW (is_unit_preserved_under_ring_map ▸ hAB)
    (fun _ => one_pos) h_valuation_prop_3 hsum
  set K := A.prod B ⊓ LinearMap.ker f
  have hKW : admissible_norm μ K := hS L Ω t hb (V × V) V V μ (A.prod B) K hW inf_le_left
  have h_map_eq_7 : K.map (LinearMap.fst Ω V V) = A ⊓ B := by
    ext x
    constructor
    · rintro ⟨⟨x', y⟩, frame_derivative_formula, rfl⟩
      obtain ⟨frame_derivative_formula, hk⟩ := Submodule.mem_inf.mp frame_derivative_formula
      obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp frame_derivative_formula
      have hxy : x' = -y := eq_neg_of_add_eq_zero_left (by rw [LinearMap.mem_ker, hf] at hk; exact hk)
      refine Submodule.mem_inf.mpr ⟨hx, ?_⟩
      simp only [LinearMap.fst_apply]
      rw [hxy]
      exact B.neg_mem hy
    · intro hx
      obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
      refine ⟨(x, -x), Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨hxA, B.neg_mem hxB⟩, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hf, add_neg_cancel]
  have h_ker_inf_eq_bot : K ⊓ LinearMap.ker (LinearMap.fst Ω V V) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ frame_derivative_formula
    obtain ⟨frame_derivative_formula, h0⟩ := Submodule.mem_inf.mp frame_derivative_formula
    have hk := (Submodule.mem_inf.mp frame_derivative_formula).2
    rw [LinearMap.mem_ker, hf] at hk
    rw [LinearMap.mem_ker, LinearMap.fst_apply] at h0
    simp only at hk h0
    subst h0
    rw [zero_add] at hk
    subst hk
    exact Submodule.zero_mem _
  have hfst : ∀ b, ∀ v ∈ K, ν b (LinearMap.fst Ω V V v) ≤ 1 * μ b v := fun b v _ => by
    rw [one_mul]
    exact le_sup_left
  have h2 := hL L Ω t hb (V × V) V V'' μ ν (LinearMap.fst Ω V V) K (fun _ => 1) hKW
    (h_map_eq_7 ▸ hS L Ω t hb V V V ν (A ⊔ B) (A ⊓ B) hAB inf_le_sup) (fun _ => one_pos) h_valuation_prop_3 hfst
  rw [is_unit_preserved_under_ring_map, integral_of_constant_function_is_zero hI, mul_zero, add_zero] at h1
  rw [h_map_eq_7, h_ker_inf_eq_bot, norm_bot_eq_zero hI, integral_of_constant_function_is_zero hI, mul_zero, add_zero, sub_zero] at h2
  linarith

end bounded_height_framework.reduced_basis_valuation
