import Proofs.irreducibility_framework
import Proofs.poly_nonvanishing_transcendence

open MvPolynomial

namespace ideal_saturation_main_theorems

theorem implies_to_ideal_saturation_main_theorems_4 : auxiliary_data_spectral_sl2_analytic → nonvanishing_density_property := by
  intro _ k E _ _ _ _ p m A τ δ₀ δ y b r _ g g_at_base
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, r.gen.symm⟩)
  refine ⟨nonvanishing_polynomials_and_specialization.scaled_y0 g_at_base, fun U Φ s w m => ?_⟩
  obtain ⟨Δ, d0, t, e⟩ := nonvanishing_polynomials_and_specialization.dvd_eventually b.basis g_at_base
  refine ((nonvanishing_polynomials_and_specialization.normalize_coupling d0 w).and_eventually (Filter.eventually_mem_set.2 (s.1.mem_nhds m))).mono fun w' q z => q.1 ?_
  have e' := (comp_aeval_apply τ (Φ w') Δ).symm.trans (congrArg (Φ w') e)
  rwa [map_mul, z, zero_mul, _root_.funext (s.2.2 w' q.2)] at e'

end ideal_saturation_main_theorems
