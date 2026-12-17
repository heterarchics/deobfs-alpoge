import Proofs.manifold_chart_structure
import Proofs.approximation_relation_alg

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem implication_chain_6 : extended_hypotheses_spectral_sl2_analytic_3 → d_antisymmetric → kaelen_alg_pullback_holds := by
  intro C St n V _ _ _ G Z K
  obtain ⟨one_le_I1, -, -, -, -, h_lift_algebra, h_is_pull_family_5, -⟩ := C.operator_lift_algebra n V G Z K
  obtain ⟨-, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, -⟩ := C.ring_hom_valuation_descend n V G Z
  obtain ⟨r1, -, real_inequality_convexity, -⟩ := C.D2 n V G Z
  have hN : K.commutes_with_family K.P.N fun _ => G.N := one_le_I1 _ (symplectic_action_implies_matrix_en _ (by simp))
  have hh : K.commutes_with_family K.P.h fun _ => G.h := one_le_I1 _ (symplectic_action_implies_matrix_en _ (by simp))
  have hL : K.commutes_with_family K.P.L fun x => G.L (Z.g x) := one_le_I1 _ (symplectic_action_implies_matrix_en _ (by simp))
  have hΛ : K.commutes_with_family K.P.Λ fun x => G.Λ (Z.g x) := one_le_I1 _ (symplectic_action_implies_matrix_en _ (by simp))
  refine approximation_relation_algebraic_closure.index_type_constructor C.field_torsion_bound C.form_preservation_diophantine C.dvr_uniformizer_order C.weighted_finsupp_sum_def hN hh hL hΛ
    (approximation_relation_algebraic_closure.floor_div_unique (h_is_pull_family_5 _ _ _ h_lift_algebra) approximation_relation_algebraic_closure.zero_2 fun x => (C.dvr_uniformizer_order n V G _ (Z.pos x)).1) (St n V G Z K) fun x => ?_
  obtain ⟨c, θ, hc, hx, hp⟩ := Z.energy_functional x
  have hs := ((C.D1 n Z).1 c hc).1
  refine ⟨c, fun s s' e => ?_, ?_, fun f hf => ((((C.E8 n V G).1 _ θ _ hp).self_of_nhds).2 f hf).2⟩
  · exact ((r1 (K.ι s) x).2 c hs hx).1.trans ((congrArg _ e).trans ((r1 (K.ι s') x).2 c hs hx).1.symm)
  · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy s
    have a1 := (real_inequality_convexity _ ((K.range _).1 ⟨s, rfl⟩)).2 c hs y hy
    have a2 : ∀ X a, K.commutes_with_family X a → G.rep (K.ι (X s)) c y = G.bundle_endomorphism_rep a c y (G.rep (K.ι s) c y) := fun X a h => by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
      exact ((t2 c hs y hy).1 a).2.1 _
    refine ⟨a1.1, by rw [K.d_eq]; exact a1.2, ?_, ?_, ?_⟩
    · rw [a2 _ _ hN, (bound_on_bind_one_pow_height_bound_parameters c hc y hy).2.2.1]
    · rw [a2 _ _ hh, (t2 c hs y hy).2.2.1]
    · rw [a2 _ _ hL, (bound_on_bind_one_pow_height_bound_parameters c hc y hy).2.2.2.1]

end ideal_saturation_main_theorems.spectral_sl2_analytic
