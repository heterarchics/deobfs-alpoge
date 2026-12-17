import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem main_result_138 : prop_m_implication_chain_eight_hypotheses := by
  intro grothendieck_group teichmuller_rep_eval de option_sign_int coordinate_cell ga hb hl L Ω F _ _ _ _ _ _ t ht hg C n hn
  have n0 : n ≥ 0 := by omega
  obtain ⟨r, e, he, li, inv, -⟩ := de L Ω F t ht hg C (C.X.R n 0) (grothendieck_group.def_X.h_finite_dim_7 _ _ _) fun γ =>
    (teichmuller_rep_eval Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.aeval_intertwining γ⟩ (C.fix γ)).2.1 n
  have em : ∀ j, e j ∈ C.X.R n 0 := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  have lo := hl L Ω F t ht hg C n n0
  have mv : ∀ (γ : Ω ≃ₐ[C.N.1] Ω) (a : Fin r → Ω), C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := fun γ a => by
    simp only [map_sum, Algebra.smul_def, map_mul, C.aeval_intertwining, inv]
  have scaling_factor_existence := fun γ b b' h (a : Fin r → Ω) => mv γ a ▸ (lo b _ (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (a j) (em j))).2.2.1 γ b' h
  have r1 : number_field_p_adic_transfer C.N (C.ν n) e := fun γ b b' h a => (scaling_factor_existence γ b b' h a).1
  have r2 : number_field_p_adic_transfer C.N (C.hat n) e := fun γ b b' h a => (scaling_factor_existence γ b b' h a).2
  have al := option_sign_int L Ω F t ht hg C n n0 r e li em
  refine ⟨⟨fun b => (coordinate_cell L Ω F t ht hg C b n n0).1, C.N, r, e, he, r1, al⟩, ⟨fun b => ?_, C.N, r, e, he, r2,
    al.imp fun a h => ⟨h.1, fun b hb => ga Ω F b.1 _ r e li
      (fun j => ⟨em j, (inv · j), ((orthonormal_basis_norm_bound (h.2 b hb)).1 j).le⟩) fun q hq => ?_⟩⟩, ⟨r, e, he, li, inv, r1, r2⟩,
    fun b q hq => ⟨(lo b q hq).1, (lo b q hq).2.1⟩, fun n' hn' b q hq q' hq' =>
      ⟨((coordinate_cell L Ω F t ht hg C b n n0).2 n' (by omega) q hq q' hq').2, (lo b q hq).2.2.2 n' (by omega) q' hq'⟩⟩
  · obtain ⟨r', e', h1, -, -, h2, -⟩ := hb L Ω F t ht hg C b n n0
    exact ⟨r', e', h1, h2⟩
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq.1)
    exact ⟨x, fun j => ((orthonormal_basis_norm_bound (h.2 b hb)).2 x j).trans hq.2.2, rfl⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
