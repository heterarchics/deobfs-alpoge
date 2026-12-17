import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_prop_imp_single_c_holds : local_implication_single_c := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β a h
  have hC := T.extended_scheme_structure_instance.def_X
  have injective_power_product_identity := T.loc.valuation_implication L Ω F t₀ hB X b
  obtain ⟨u, u0, u1, -, primrec_snd_unpair⟩ := (T.extended_scheme_structure_instance.form.gen_val_props L Ω F t₀ hB X b S M hM β 1 (X.D a)).2.2.2
  have e := primrec_snd_unpair (by
    rw [reduction_problem_data.minimal_bound_implies_main, zpow_one]
    exact ((injective_power_product_identity.1 _ _ (injective_power_product_identity.2 S M.tovaluation_reduction_data_reduced_basis_valuation hM.tocompatible_valuation_axioms _).1).2 a).trans h.2.1)
  rw [zpow_one, zpow_one, mul_comm, T.loc.derivative_reduction L Ω F t₀ hB X b S M hM _ a h.2.1] at e
  obtain ⟨g_at_base, g1⟩ := (T.loc.skel L S).2.2.1 β
  rw [(T.loc.skel L S).2.1] at g1
  rw [e]
  refine ⟨fun h1 => ?_, fun hn h1 => ?_⟩
  · have d0 : (S.X β.1).D (M.red β.1 a) ≠ 0 :=
      (S.X β.1).frame_derivative_nonzero_at_root_reduced_basis_valuation hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value β.2 h1
    refine ⟨mul_ne_zero (mul_ne_zero d0 g_at_base) u0, ?_⟩
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (mul_ne_zero d0 g_at_base) u0, hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ d0 g_at_base, u1, g1, hC.frame_k_formula _ _ _ _ _ h1]
    split_ifs <;> simp
  · obtain ⟨-, -, -, -, c1, c2, -, -, matrix_divisibility_implies_subspace_preservation, -⟩ := T.extended_scheme_structure_instance.has_valuation_axioms_2 L _ (S.X β.1) β.2 _ (β.2.valuation_uniformizer_val hC.h_val_surjective)
    have := (matrix_divisibility_implies_subspace_preservation 1 1 ((S.X β.1).D (M.red β.1 a))).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2, (c1 2 _).mp h1 _ (by omega), mul_zero])
    rw [if_pos hn] at g1
    exact β.2.val_mono_valuation_algebraic_properties_3 (by omega) (β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio this (.inr g1.ge)) (.inr u1.ge))

end bounded_height_framework.scheme_height_bounds.Loc
