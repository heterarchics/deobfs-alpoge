import Mathlib

namespace galois_stabilizer_arithmetic.etale_algebra_analytic_topology

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] [Algebra F ℂ]

noncomputable scoped instance : TopologicalSpace (R →ₐ[F] ℂ) :=
  .induced (fun (w : R →ₐ[F] ℂ) (a : R) => w a) inferInstance

theorem pair_shift : Topology.IsEmbedding fun (w : R →ₐ[F] ℂ) (a : R) => w a :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem evaluation_continuous_etale_algebra_analytic_topology (a : R) : Continuous fun w : R →ₐ[F] ℂ => w a :=
  (continuous_apply a).comp pair_shift.continuous

theorem tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2 {α : Type} {l : Filter α} {w : α → R →ₐ[F] ℂ} {o : R →ₐ[F] ℂ} :
    Filter.Tendsto w l (nhds o) ↔ ∀ a, Filter.Tendsto (fun t => w t a) l (nhds (o a)) :=
  pair_shift.tendsto_nhds_iff.trans tendsto_pi_nhds

end galois_stabilizer_arithmetic.etale_algebra_analytic_topology
