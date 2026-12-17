module
public import Proofs.dual_height_implication

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ}

private theorem entry_le_one (K : dual_structure_bundle) {s : ultrametric_data} {v : Valuation F ℝ≥0} {t : ℝ≥0} {ω : ⋀[F]^g Ω[F⁄dual_algebraic_closure_Q]}
    (h : dual_form_representable s v ω t) (r : smooth_frame_approximation_height_bounds.differential_form_generated_by dual_algebraic_closure_Q {y | v y ≤ 1} ω) : t ≤ 1 := by
  obtain ⟨boolean_component_weight, T, ψ, hT, e, rfl⟩ := h
  obtain ⟨n, a, f, ha, e'⟩ := r
  have B := ((K.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F g T).2.2 hT.basis).1
  choose χ hχ _ using fun j => B (eval_2 dual_algebraic_closure_Q (a j) (f j))
  have sum : ω = eval_2 dual_algebraic_closure_Q (∑ j, χ j) T := by
    rw [e', eval_2, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hχ j
  rw [(B ω).unique e sum]
  exact v.map_sum_le fun j _ => (((K.dual_prop_1 F s v g).2 _ _ ⟨boolean_component_weight, T, χ j, hT, hχ j, rfl⟩).2 _ _ (ha j).2 rfl).trans
    (ha j).1

public theorem main_result_19 : single_implication_a_to_d_alt := by
  intro K F _ _ s g φ x
  refine ⟨fun v t => entry_le_one K, fun ⟨c, 𝒮, c₀, cover, reg⟩ => ?_⟩
  have alg : IsAlgebraic ℤ c⁻¹ := (IsFractionRing.isAlgebraic_iff ℤ ℚ dual_algebraic_closure_Q).2 ((AlgebraicClosure.isAlgebraic ℚ).1 _)
  obtain ⟨n, n₀, hn⟩ := alg.exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_pos.2 n₀, fun s' => ?_⟩
  have le : s'.v n.natAbs ≤ s'.v c := by
    have : s'.v (n • c⁻¹) ≤ 1 := (Valuation.integer.integers s'.v).mem_of_integral hn.tower_top
    rw [zsmul_eq_mul, map_mul, map_inv₀, mul_inv_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero s'.v).2 c₀)), one_mul] at this
    rcases Int.natAbs_eq n with e | e <;> rw [e] at this <;> simpa using this
  refine (mul_le_mul_left (ENNReal.coe_le_coe.2 le) _).trans ?_
  rw [← (K.dual_prop_11 F F s' g φ x).1 c c₀]
  refine iSup₂_le fun v t => iSup_le fun h => ENNReal.coe_le_one_iff.2 (entry_le_one K h ?_)
  obtain ⟨S, hS, sub⟩ := cover v.valuationSubring
  obtain ⟨n, a, f, ha, e⟩ := reg S hS
  exact ⟨n, a, f, fun j => ⟨sub _ (ha j).1, fun i => sub _ ((ha j).2 i)⟩, e⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
