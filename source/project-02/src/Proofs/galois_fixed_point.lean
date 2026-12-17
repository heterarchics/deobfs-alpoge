import Proofs.eigenvalue_decomposition
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

namespace frame_fixed_point_properties

variable {L K : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K]

theorem build_frame (hC : conjecture_bundle_reduced_basis_valuation) : Nonempty (Frame L K) := by
  obtain ⟨x, hx, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := L) (F := K)
  obtain ⟨D, hD⟩ := hC.exists_derivation_unit L K x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem iterate_fixed_point_and_multiplier (h_intro_assumption_3 : group_action_on_matroid) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) (hP : base_tag_true ψ P = P) (n : ℕ) :
    base_tag_true (ψ ^ n) P = P ∧ galois_ratio_value (ψ ^ n) P = galois_ratio_value ψ P ^ n := by
  obtain ⟨h1, -, hm⟩ := h_intro_assumption_3 L K X
  have hfix : ∀ n : ℕ, base_tag_true (ψ ^ n) P = P := fun n => by
    rw [((hm ψ ψ).2.2.1 n).1]; exact Function.iterate_fixed hP n
  refine ⟨hfix n, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (h1 P).2
  | succ n ih =>
    rw [pow_succ', ((hm ψ (ψ ^ n)).2.2.2.2.2.2 P hP).2.2 (hfix n), ih, pow_succ']

theorem valuation_nonzero_unit (hC : conjecture_bundle_reduced_basis_valuation) (h_intro_assumption_3 : group_action_on_matroid) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K)
    (hfin : IsOfFinOrder ψ) (hP : base_tag_true ψ P = P) (hr : galois_ratio_value ψ P = 1) : ψ = 1 := by
  have := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := L) (F := K)
  obtain ⟨-, -, hm⟩ := h_intro_assumption_3 L K X
  by_contra kernel_nonzero
  obtain ⟨f, hf⟩ : ∃ f, ψ f ≠ f := not_forall.1 fun h => kernel_nonzero (AlgEquiv.ext h)
  have h0 : ψ f - f ≠ 0 := sub_ne_zero.2 hf
  have hm0 : 0 < orderOf ψ := hfin.orderOf_pos
  have hsum : ∑ i ∈ range (orderOf ψ), (ψ ^ i) (ψ f - f) = 0 := by
    have h1 : ∀ i, (ψ ^ i) (ψ f - f) = (ψ ^ (i + 1)) f - (ψ ^ i) f := fun i => by
      rw [map_sub, pow_succ, AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_range_sub (fun i => (ψ ^ i) f),
      pow_orderOf_eq_one, pow_zero, AlgEquiv.one_apply, sub_self]
  have hu : ∀ i, P.upper_tail_sup 1 ((ψ ^ i) (ψ f - f) / (ψ f - f) - 1) := by
    intro i
    obtain ⟨hfx, hri⟩ := iterate_fixed_point_and_multiplier h_intro_assumption_3 X ψ P hP i
    obtain ⟨ho, frame_derivative_formula⟩ := ((hm (ψ ^ i) 1).2.2.2.2.2.2 P hfx).1 _ h0
    rw [hri, hr, one_pow, one_zpow] at frame_derivative_formula
    have hg : P.upper_tail_sup 0 ((ψ ^ i) (ψ f - f) / (ψ f - f)) := Or.inr ho.symm.le
    have h2 := P.val_residue_exists hC.val_residue_approx hg
    rwa [frame_derivative_formula, map_one] at h2
  have independent_on_Z := P.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation (range (orderOf ψ)) 1 _ fun i _ => hu i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, zero_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, zero_sub] at independent_on_Z
  have h5 : (-(orderOf ψ : L)) = 0 :=
    P.valuation_algebra_map_one_iff_zero hC.trivial_on_base (by rw [map_neg, map_natCast]; exact independent_on_Z)
  have reduction_coordinate_height_dichotomy : (orderOf ψ : L) = 0 := neg_eq_zero.1 h5
  exact hm0.ne' (by exact_mod_cast reduction_coordinate_height_dichotomy)

end frame_fixed_point_properties

theorem instance_lattice_reduction_main : implication_i_k_to_l_prop := by
  intro hC h_intro_assumption_3 L K _ _ _ _ φ P hfin hP
  obtain ⟨X⟩ := frame_fixed_point_properties.build_frame (L := L) (K := K) hC
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← (frame_fixed_point_properties.iterate_fixed_point_and_multiplier h_intro_assumption_3 X φ P hP _).2, pow_orderOf_eq_one]
    exact ((h_intro_assumption_3 L K X).1 P).2
  · rw [← (frame_fixed_point_properties.iterate_fixed_point_and_multiplier h_intro_assumption_3 X φ P hP l).2] at hl
    exact orderOf_dvd_of_pow_eq_one
      (frame_fixed_point_properties.valuation_nonzero_unit hC h_intro_assumption_3 X (φ ^ l) P hfin.pow (frame_fixed_point_properties.iterate_fixed_point_and_multiplier h_intro_assumption_3 X φ P hP l).1 hl)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
