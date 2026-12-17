import Proofs.nondegenerate_polynomial
set_option autoImplicit false

namespace derivation_frame_existence.spectral_sl2_analytic
open MvPolynomial Filter Topology

theorem integration_by_parts_base_case : entropy_admissibility → height_bound_tower_estimates := by
  intro l n S _ _ M
  have l := l n S M
  refine ⟨fun k u => ?_, fun g => ?_⟩
  · have gen : ∀ g h v, (∀ i, M.c i v = 0) → M.m g (M.m' h v) ∈ Submodule.span ℂ {x | ∃ g h v, (∀ i, M.c i v = 0) ∧ x = M.m g (M.m' h v)} :=
      fun g h v ratio_le_sum_cross => Submodule.subset_span ⟨g, h, v, ratio_le_sum_cross, rfl⟩
    have mem := M.top.cyc (Submodule.span ℂ {x | ∃ g h v, (∀ i, M.c i v = 0) ∧ x = M.m g (M.m' h v)})
      (fun w hw => by simpa only [map_one, l.one', Module.End.one_apply] using gen 1 1 w hw) (fun i u hu => by
        refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ hu)
        rintro _ ⟨g, h, v, ratio_le_sum_cross, rfl⟩
        refine Submodule.mem_comap.2 ?_
        cases i with
        | inl i =>
          have e : M.c' (.inl i) * (M.m g * M.m' h) = M.m (X i * g) * M.m' h - M.m g * M.m' (pderiv i h) - M.m g * M.m' h * M.c (.inr i) := by
            rw [map_mul, M.h_height_bound_25, ← (l.valuation_comap_inequality i h).1, add_mul, (l.cm i g).2.1.eq]
            noncomm_ring
          have f := LinearMap.congr_fun e v
          simp only [Module.End.mul_apply, LinearMap.sub_apply, ratio_le_sum_cross, map_zero, sub_zero] at f
          rw [f]
          exact sub_mem (gen _ _ v ratio_le_sum_cross) (gen _ _ v ratio_le_sum_cross)
        | inr i =>
          have e : M.c' (.inr i) * (M.m g * M.m' h) = M.m g * M.m' (X i * h) - M.m (pderiv i g) * M.m' h - M.m g * M.m' h * M.c (.inl i) := by
            rw [l.mul', ← mul_assoc (M.m g), (l.mm g (X i)).2.1.eq, l.X', ← (l.cm i g).1, mul_assoc (M.m g) (M.m' h), ← (l.valuation_comap_inequality i h).2.1.eq]
            noncomm_ring
          have f := LinearMap.congr_fun e v
          simp only [Module.End.mul_apply, LinearMap.sub_apply, ratio_le_sum_cross, map_zero, sub_zero] at f
          rw [f]
          exact sub_mem (gen _ _ v ratio_le_sum_cross) (gen _ _ v ratio_le_sum_cross)) k u
    obtain ⟨s, a, x, e⟩ := Submodule.mem_span_set'.1 mem
    choose g h v ratio_le_sum_cross hx using fun j => (x j).2
    refine ⟨s, fun j => a j • g j, h, v, ratio_le_sum_cross, e.symm.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
    rw [hx, map_smul, LinearMap.smul_apply]
  · induction g using MvPolynomial.induction_on with
    | C a =>
      intro u
      have e : ∀ w, M.m (C a) w = a • w := fun w => by rw [← algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
      simp only [e]
      exact (M.top.lim u).const_smul a
    | add p q a b =>
      intro u
      simp only [map_add, LinearMap.add_apply]
      exact (a u).add (b u)
    | mul_X p i a =>
      intro u
      simp only [map_mul, M.h_height_bound_25, Module.End.mul_apply, LinearMap.add_apply, map_add]
      refine Tendsto.add (((a _).comp (tendsto_add_atTop_nat 1)).congr fun k => ?_) ((tendsto_add_atTop_iff_nat 1).1 ((a _).congr fun k => ?_))
      · exact congrArg (M.m p) (LinearMap.congr_fun (M.alg.shift' (.inl i) k) u).symm
      · exact congrArg (M.m p) (LinearMap.congr_fun (M.alg.shift (.inr i) k) u).symm
end derivation_frame_existence.spectral_sl2_analytic
