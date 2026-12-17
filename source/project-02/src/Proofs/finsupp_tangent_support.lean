import Proofs.valuation_deriv_axioms

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace finsupp_support_finite

variable {L : Type} [Field L] (S : galois_frame_structure L)

theorem finsupp_support_finite_of_finite_slices (g : ∀ i, valuation_subring_data_reduced_basis_valuation L (S.K i) × ℕ → L) (h : ∀ i, (Function.support (g i)).Finite) :
    (Function.support fun x : S.dependent_pair_type × ℕ => g x.1.1 (x.1.2, x.2)).Finite := by
  refine (Set.finite_iUnion fun i => (h i).image fun p => ((⟨i, p.1⟩ : S.dependent_pair_type), p.2)).subset ?_
  rintro ⟨⟨i, P⟩, m⟩ hx
  exact Set.mem_iUnion.2 ⟨i, ⟨(P, m), hx, rfl⟩⟩

def finsupp_comap_index (i : S.ι) (v : S.dependent_pair_type × ℕ →₀ L) : valuation_subring_data_reduced_basis_valuation L (S.K i) × ℕ →₀ L :=
  Finsupp.comapDomain (fun p : valuation_subring_data_reduced_basis_valuation L (S.K i) × ℕ => ((⟨i, p.1⟩ : S.dependent_pair_type), p.2)) v
    (fun a _ b _ h => by simp_all [Prod.ext_iff])

end finsupp_support_finite

open finsupp_support_finite in
theorem tangent_space_axioms_imply_solution_existence : tangent_space_implies_solution_existence := by
  intro hcs L _ S n z hz
  have h := fun i => hcs L (S.K i) (S.X i) n (fun P => z ⟨i, P⟩) (fun P => hz ⟨i, P⟩)
  choose Y hc hG every_mv_polynomial_is_bounded hT using h
  let Z : zeta_function_structure L (∀ i, S.K i) S.dependent_pair_type :=
    { c := fun β j => (Y β.1).c β.2 j ∘ₗ LinearMap.proj β.1
      t := fun β j => Pi.single β.1 ((Y β.1).t β.2 j)
      fin := fun f => finsupp_support_finite_of_finite_slices S (fun i p => (Y i).c p.1 (neg_index_shift p.2) (f i)) fun i => (Y i).fin (f i)
      dual := fun β i j => by simpa using (Y β.1).dual β.2 i j }
  have morphism_evaluation_at_points : ∀ β j f, Z.c β j f = (Y β.1).c β.2 j (f β.1) := fun _ _ _ => rfl
  have h_gl_int_membership : ∀ β i f, Z.G β i f ↔ (Y β.1).G β.2 i (f β.1) := fun _ _ _ => Iff.rfl
  refine ⟨Z, fun β i q => hc β.1 β.2 i (q β.1), fun β i q => (h_gl_int_membership β i q).trans (hG β.1 β.2 i (q β.1)),
    fun Q v => ?_, fun f => ?_⟩
  · choose q hq using fun i => every_mv_polynomial_is_bounded i (Q i) (finsupp_comap_index S i v)
    exact ⟨q, fun ⟨⟨i, P⟩, m⟩ hy => hq i (P, m) hy⟩
  · choose T analytic_approx iterated_tower_bounds_2 using fun i => hT i (f i)
    choose D N hB using fun i => (iterated_tower_bounds_2 i).convolution_identity_D
    refine ⟨LinearMap.pi fun i => T i ∘ₗ LinearMap.proj i, fun q => funext fun i => analytic_approx i (q i), ?_⟩
    refine ⟨⟨Finset.univ.sigma D, Finset.univ.sup N, fun β i g hg => ?_, fun β hβ g hg => ?_⟩,
      fun β j l => ?_, finsupp_support_finite_of_finite_slices S _ fun i => (iterated_tower_bounds_2 i).fin⟩
    · have hle : N β.1 ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
      intro l hl
      exact (hB β.1).1 β.2 i (g β.1) hg l (by omega)
    · exact (hB β.1).2 β.2 (by simpa using hβ) (g β.1) hg
    · obtain ⟨i, P⟩ := β
      have ht : Z.t ⟨i, P⟩ l i = (Y i).t P l := by simp [Z]
      simpa [zeta_function_structure.m, morphism_evaluation_at_points, ht] using (iterated_tower_bounds_2 i).entry P j l

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
