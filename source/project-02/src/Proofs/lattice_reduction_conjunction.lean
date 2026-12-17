import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem conjunction_from_opaque_hypothesis : prop_k_lattice_reduction_core := by
  intro cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 la nat_literal_bound L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a i hd hf ha hz
  have le := hM.shift_deriv i a (fun c => by rw [ha c, hM.ext]; exact hd c) hz
  choose s s1 s2 using hM.reduced_surjective i
  have key : ∀ h, M.v i h ≤ 1 → M.red i (a (s (M.red i h))) = M.red i (a h) := fun h hh => by
    rw [hM.tocompatible_valuation_axioms.cast_zmod_eq_iff_dvd ((le _).trans (s1 _)) ((le _).trans hh), ← map_sub]
    exact (le _).trans_lt ((hM.tocompatible_valuation_axioms.cast_zmod_eq_iff_dvd (s1 _) hh).1 (s2 _))
  have main_theorem_chain_2_main_implication_chains := fun y => (le _).trans (s1 y)
  have mul : ∀ y y', M.red i (a (s (y * y'))) = y * M.red i (a (s y')) + y' * M.red i (a (s y)) := fun y y' => by
    have := key _ (hM.tocompatible_valuation_axioms.val_mul_le_one (s1 y) (s1 y'))
    rwa [hM.cast_zmod_mul i _ _ (s1 y) (s1 y'), a.leibniz, smul_eq_mul, smul_eq_mul, hM.cast_zmod_add i _ _
      (hM.tocompatible_valuation_axioms.val_mul_le_one (s1 y) (main_theorem_chain_2_main_implication_chains y')) (hM.tocompatible_valuation_axioms.val_mul_le_one (s1 y') (main_theorem_chain_2_main_implication_chains y)), hM.cast_zmod_mul i _ _ (s1 y) (main_theorem_chain_2_main_implication_chains y'),
      hM.cast_zmod_mul i _ _ (s1 y') (main_theorem_chain_2_main_implication_chains y), s2, s2] at this
  have card_le_pow_self : ∀ l : L, M.red i (a (s (algebraMap L _ l))) = 0 := fun l => by
    have h : M.v i (a (algebraMap Ω F (algebraMap L Ω l))) < 1 := by rw [ha, hM.ext]; exact hf l
    rw [← hM.extend_valuation_algebra_map, key _ (by rw [hM.ext]; exact b.b_algebraMap_le_one l), (hM.extend_valuation_zero i _ h.le).2 h]
  let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
    { toFun := fun y => M.red i (a (s y))
      map_add' := fun y y' => by
        have := key _ ((M.v i).map_add_le (s1 y) (s1 y'))
        rwa [hM.cast_zmod_add i _ _ (s1 y) (s1 y'), map_add, hM.cast_zmod_add i _ _ (main_theorem_chain_2_main_implication_chains y) (main_theorem_chain_2_main_implication_chains y'), s2, s2] at this
      map_smul' := fun l y => by simp [Algebra.smul_def, mul, card_le_pow_self] } mul
  have one : ∀ h, M.v i h ≤ 1 → M.red i (a h) = lifted_derivation_action_lattice_reduction_core_3 M a i * (S.X i).D (M.red i h) := fun h hh => by
    have := congrArg (fun D : Derivation L (S.K i) (S.K i) => D (M.red i h))
      (cl.derivation_scaling_value L _ (S.X i).D δ _ (S.X i).hD)
    rw [← key h hh, lifted_derivation_action_lattice_reduction_core_3, ← key _ (hM.frame i).1, (hM.frame i).2]
    exact this
  refine ⟨one, fun n q hq => ?_⟩
  have z0 := (convolution_shift_identity_witt_vector_measure.vertex L Ω F t ht X b S M hM.pre i).2.2
  have h1 : M.v i (X.D (a (M.z i)) / X.D (M.z i)) ≤ 1 := by
    rw [div_eq_inv_mul]
    exact (hM.shift_deriv i (node_image X (X.D (M.z i))⁻¹) (by simp) (by simp [z0]) _).trans hz
  have h2 := (instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).1 i _ hz
  rw [reduction_problem_data.scaled_reduction, zpow_one] at h2
  obtain ⟨h3, h4⟩ := valuation_smul_module hM (valuation_map_integer n) (hM.tocompatible_valuation_axioms.val_mul_le_one h1 hq)
  rw [Algebra.smul_def, map_intCast, ← mul_assoc] at h3 h4
  rw [reduction_problem_data.minimal_bound_implies_main, reduction_problem_data.scaled_reduction, (((la Ω F X).2.2.2 d a ha).2 n _ q z0)]
  refine ⟨(M.v i).map_add_le ((le _).trans hq) h3, ?_⟩
  rw [hM.cast_zmod_add i _ _ ((le _).trans hq) h3, h4, hM.cast_zmod_mul i _ _ h1 hq, h2, one _ hq]
  simp [indexed_twisted_derivation, twisted_derivation_apply_lattice_reduction_core, (S.X i).hD, reduction_problem_data.scaled_reduction, lifted_derivation_action_lattice_reduction_core_3, Algebra.smul_def, mul_assoc]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
