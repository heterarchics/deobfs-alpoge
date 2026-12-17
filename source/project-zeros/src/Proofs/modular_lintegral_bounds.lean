module

public import Proofs.step_function_energy
import Proofs.quadratic_form_energy_2
import Proofs.joint_measure_shifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

private theorem modular_inequality_with_sum_correction (x y : type_c (chain_threshold_structure.stab_one K) M) (T : Finset K) :
    type_c.sup_value (x ⊔ y) + type_c.sup_value (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (type_c.ev (s : OnePoint K) x ⊓ type_c.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤
      type_c.sup_value x + type_c.sup_value y := by
  have h := type_c.drop x y (T.map ⟨((↑) : K → OnePoint K), OnePoint.coe_injective⟩)
  rw [Finset.sum_map] at h
  exact h

private def push (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := M) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) :
    BoundedLatticeHom (type_c (chain_threshold_structure.stab_one K) M) (type_c (chain_threshold_structure.stab_one K) M) where
  toFun := type_c.hom φ hφ
  map_sup' := type_c.hom_preserves_join_complete_lattice_valuation_rank_3 φ hφ
  map_inf' := type_c.hom_preserves_meet_complete_lattice_valuation_rank_3 φ hφ
  map_top' := type_c.hom_preserves_top φ hφ
  map_bot' := valued_complete_lattice.nonpositive_implies_bot (by rw [type_c.hom_preserves_val_complete_lattice_valuation_rank_3, valued_complete_lattice.val_bot])

private theorem step_evaluation_commutes (c : step_function_structure_matrix_step_filtration_foundations M) (s : K) (a : ℝ) :
    type_c.ev (s : OnePoint K) ((c.martingale_from_chain (chain_threshold_structure.stab_one K) 0).step a) = (c.support_pair (s, 1)).step a := rfl

private theorem lintegral_step_bound_probabilistic_independence_bounds (c : step_function_structure_matrix_step_filtration_foundations M) :
    ∫⁻ a, type_c.sup_value ((c.martingale_from_chain (chain_threshold_structure.stab_one K) 0).step a) ≤ ENNReal.ofReal c.sup_value := by
  obtain ⟨fin, le⟩ := c.constructed_map_properties (Λ := chain_threshold_structure.stab_one K) 0
  simp only [chain_threshold_structure.Q, pow_zero, Nat.cast_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem eval_one_point_sub_mul_eq_val_inf (s : OnePoint K) (U : M.Sub Unit) (x : type_c (chain_threshold_structure.stab_one K) M) :
    type_c.lipschitz_extension s (step_function_structure_entropy_decomposition_determinant.of_submodule U) x = val (U ⊓ type_c.ev s x) := by
  rw [type_c.beta_step_support_formula s (a := 0) (step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos U le_rfl)
    (fun b hb => step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one U (by linarith)), step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val]
  exact congrArg val (inf_comm _ _)

private theorem sum_val_inf_bound_for_divisor {k : ℕ} (D : matrix_step_function_data_structure M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = step_function_structure_entropy_decomposition_determinant.of_submodule (U v)) (hg : ∀ v, D.g v = matrix_from_fin3 (c v : OnePoint K))
    {x : type_c (chain_threshold_structure.stab_one K) M} (hx : type_c.sup_value x ≠ ∞) :
    ∑ v, val (U v ⊓ type_c.ev (c v : OnePoint K) x) - (type_c.sup_value x).toReal ≤
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule x) (D.mk_step_function_data.martingale_from_chain (chain_threshold_structure.stab_one K) 0) := by
  classical
  set nd : Fin k → OnePoint K := fun v => c v
  have inj : nd.Injective := OnePoint.coe_injective.comp fun v w e => by
    by_contra kernel_nonzero_2
    exact D.reduced_matrix_construction kernel_nonzero_2 (by rw [hg, hg, e, mul_comm])
  have key : ∀ v, Function.extend nd D.z 0 (nd v) = step_function_structure_entropy_decomposition_determinant.of_submodule (U v) :=
    fun v => (inj.extend_apply _ _ v).trans (hz v)
  have h := (D.neg_at_zero (chain_threshold_structure.stab_one K) (Finset.univ.image nd) _ nd (by simp)
    (fun v => by rw [matrix_step_function_data_structure.integral_step_def, hg]; exact (one_point_orthogonality_iff_eq _ _).2 rfl)
    fun v => (hz v).trans (key v).symm).energy_minimizer_bound hx
  rw [Finset.sum_image fun v _ w _ e => inj e] at h
  simpa only [key, eval_one_point_sub_mul_eq_val_inf] using h

theorem nonempty_adic_completion_module {K : Type} [Field K] [Infinite K] (M : finite_strict_complete_distance.{0} K) (hM : M.top_val = 1) :
    Nonempty (term_znkbkc M hM) :=
  ⟨{ S := type_c (chain_threshold_structure.stab_one K) M, top_val_eq_one := type_c.val_eq_M_val.trans hM
     ev := fun s => type_c.ev (s : OnePoint K)
     elem_val_eq := fun s => type_c.elem_val_eq (s : OnePoint K)
     ev_spec_iso_inv_eq_ring_hom := fun s => type_c.top_eval_is_top_complete_lattice_valuation_rank_3 (s : OnePoint K)
     c_of_sub_eval := type_c.unit_submodule_bounded_lattice_hom (chain_threshold_structure.stab_one K) M
     ev_nat_seq_eq := fun _ _ => rfl
     dg := type_c.sup_value
     norm_of_trivial_sub_zero := fun U => type_c.norm_of_trivial_sub_zero U
     volume_le_of_limit := type_c.volume_le_of_limit
     drop := modular_inequality_with_sum_correction
     push := fun φ hφ => ⟨push φ (hφ Unit), type_c.hom_preserves_val_complete_lattice_valuation_rank_3 φ (hφ Unit), fun _ _ => rfl,
       type_c.hom_decreases_norm φ (hφ Unit)⟩
     hn := fun D => ⟨D.mk_step_function_data.martingale_from_chain (chain_threshold_structure.stab_one K) 0, fun s a => step_evaluation_commutes _ s a, lintegral_step_bound_probabilistic_independence_bounds _,
       fun U c hz hg _ hx => sum_val_inf_bound_for_divisor D U c hz hg hx⟩ }⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
