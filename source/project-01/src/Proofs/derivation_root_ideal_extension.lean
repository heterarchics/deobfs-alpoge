import Proofs.irreducibility_framework
import Proofs.field_extension_root_constructions

set_option autoImplicit false
noncomputable section

namespace ideal_saturation_main_theorems

theorem tensor_decomposition_valuation_bound : auxiliary_data_spectral_sl2_analytic → irreducibility_data → local_solution_data_group_action_analytic_solution := by
  intro o u k L _ _ _ _ hfg σ _ _ z D hD M s hM
  obtain ⟨L', _, _, _, _, ω, hf, hω⟩ := field_extension_root_constructions.exists_root_extending_independent_tuple k L M s hM
  choose D' hD' using fun i => ((o.derivation_axioms_2 k L').2.2 L).1 (D i)
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, D', ω, hf, hω, hD', fun h hh O hO => ?_⟩
  obtain ⟨v, ratio_le_sum_cross, hle⟩ := u.submatrix_top_left_sum_type k L hfg σ z D hD M hM _ hh (O.comap (algebraMap L L')) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  refine ⟨fun i => algebraMap L L' (v i), ratio_le_sum_cross, ?_⟩
  have h1 : (Matrix.of fun a b => D' a (algebraMap L L' (v b))).det = algebraMap L L' (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D v) := by
    rw [transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2, RingHom.map_det]
    congr 1
    ext a b
    exact hD' a (v b)
  rw [h1]
  exact field_extension_root_constructions.up (algebraMap L L') O hM (by rw [mul_pow, hω, map_mul, map_pow]) hle

end ideal_saturation_main_theorems
