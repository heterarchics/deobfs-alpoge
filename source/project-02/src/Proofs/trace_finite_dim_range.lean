import Proofs.graded_trace_commutator

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

namespace finite_rank_trace

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

theorem finite_dim_range_of_submodule_bound (E : X →ₗ[k] Y) (W : Submodule k Y) [FiniteDimensional k W]
    (h : LinearMap.range E ≤ W) : finite_range_endomorphism E :=
  Submodule.finiteDimensional_of_le h

theorem finite_dim_range_iff (E : X →ₗ[k] Y) : finite_range_endomorphism E ↔ FiniteDimensional k (LinearMap.range E) := Iff.rfl

theorem trace_via_restrict (E : End k X) (W : Submodule k X) [FiniteDimensional k W] (h : LinearMap.range E ≤ W) :
    trace_of_endomorphism E = LinearMap.trace k W (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) := by
  have : FiniteDimensional k (LinearMap.range E) := Submodule.finiteDimensional_of_le h
  let ι : LinearMap.range E →ₗ[k] W := Submodule.inclusion h
  let π : W →ₗ[k] LinearMap.range E := E.rangeRestrict ∘ₗ W.subtype
  have h1 : (E.restrict fun x _ => LinearMap.mem_range_self E x) = π ∘ₗ ι := by
    ext x; rfl
  have h2 : (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) = ι ∘ₗ π := by
    ext x; rfl
  unfold trace_of_endomorphism
  rw [h1, h2, LinearMap.trace_comp_comm']

theorem trace_composition_swap {R : Type} [AddCommGroup R] [Module k R] [FiniteDimensional k R]
    (f : R →ₗ[k] X) (g : X →ₗ[k] R) : trace_of_endomorphism (f ∘ₗ g) = LinearMap.trace k R (g ∘ₗ f) := by
  have hle : LinearMap.range (f ∘ₗ g) ≤ LinearMap.range f := LinearMap.range_comp_le_range g f
  rw [trace_via_restrict _ (LinearMap.range f) hle]
  let f' : R →ₗ[k] LinearMap.range f := f.rangeRestrict
  let g' : LinearMap.range f →ₗ[k] R := g ∘ₗ (LinearMap.range f).subtype
  have h1 : ((f ∘ₗ g).restrict fun x _ => hle (LinearMap.mem_range_self (f ∘ₗ g) x)) = f' ∘ₗ g' := by
    ext x; rfl
  rw [h1, LinearMap.trace_comp_comm']
  rfl


theorem trace_equals_matrix_diagonal_sum {ι : Type} [Fintype ι] (q : ι → X) (m : ι → ι → k) (E : End k X)
    (hq : LinearIndependent k q) (hE : ∀ f, E f ∈ Submodule.span k (Set.range q))
    (hm : ∀ i, E (q i) = ∑ j, m i j • q j) : finite_range_endomorphism E ∧ trace_of_endomorphism E = ∑ i, m i i := by
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  have h : LinearMap.range E ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩; exact hE f
  refine ⟨finite_dim_range_of_submodule_bound E _ h, ?_⟩
  rw [trace_via_restrict E _ h]
  let b := Basis.span hq
  rw [LinearMap.trace_eq_matrix_trace k b]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  have : (E.restrict fun x _ => h (LinearMap.mem_range_self E x)) (b i) = ∑ j, m i j • b j := by
    apply Subtype.ext
    simp [b, hm]
  rw [this, b.repr_sum_self]

end finite_rank_trace

open finite_rank_trace in
theorem linear_algebra_main_result_implies_trace_axioms : trace_axioms_renamed := by
  intro k A V _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E E' hE h_k_exists
    have : FiniteDimensional k (LinearMap.range E) := hE
    have : FiniteDimensional k (LinearMap.range E') := h_k_exists
    refine ⟨finite_dim_range_of_submodule_bound _ (LinearMap.range E ⊔ LinearMap.range E') ?_,
      finite_dim_range_of_submodule_bound _ (LinearMap.range E ⊔ LinearMap.range E') ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sub_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
  · intro W _ _ E E' h
    rcases h with h | h
    · have : FiniteDimensional k (LinearMap.range E) := h
      refine finite_dim_range_of_submodule_bound _ (LinearMap.range (E' ∘ₗ (LinearMap.range E).subtype)) ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨E x, LinearMap.mem_range_self E x⟩, rfl⟩
    · have : FiniteDimensional k (LinearMap.range E') := h
      exact finite_dim_range_of_submodule_bound _ (LinearMap.range E') (LinearMap.range_comp_le_range E E')
  · intro E E' a hE h_k_exists
    have : FiniteDimensional k (LinearMap.range E) := hE
    have : FiniteDimensional k (LinearMap.range E') := h_k_exists
    have h1 : LinearMap.range E ≤ LinearMap.range E ⊔ LinearMap.range E' := le_sup_left
    have h2 : LinearMap.range E' ≤ LinearMap.range E ⊔ LinearMap.range E' := le_sup_right
    have h3 : LinearMap.range (E + E') ≤ LinearMap.range E ⊔ LinearMap.range E' := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    have h4 : LinearMap.range (E - E') ≤ LinearMap.range E ⊔ LinearMap.range E' := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.sub_mem_sup (LinearMap.mem_range_self E x) (LinearMap.mem_range_self E' x)
    have h5 : LinearMap.range (a • E) ≤ LinearMap.range E := by
      rintro _ ⟨x, rfl⟩
      exact ⟨a • x, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [trace_via_restrict _ _ h3, trace_via_restrict E _ h1, trace_via_restrict E' _ h2, ← map_add]
      congr 1
    · rw [trace_via_restrict _ _ h4, trace_via_restrict E _ h1, trace_via_restrict E' _ h2, ← map_sub]
      congr 1
    · rw [trace_via_restrict _ _ h5, trace_via_restrict E _ le_rfl, ← smul_eq_mul, ← map_smul]
      congr 1
  · intro u v hu
    have : FiniteDimensional k (LinearMap.range u) := hu
    have e1 : u ∘ₗ v = (LinearMap.range u).subtype ∘ₗ (u.rangeRestrict ∘ₗ v) := by ext; rfl
    have e2 : v ∘ₗ u = (v ∘ₗ (LinearMap.range u).subtype) ∘ₗ u.rangeRestrict := by ext; rfl
    rw [e1, e2, trace_composition_swap, trace_composition_swap]
    rfl
  · intro r q m E hq hE hm
    obtain ⟨h1, h2⟩ := trace_equals_matrix_diagonal_sum q m E hq hE hm
    exact ⟨h1, h2⟩
  · intro I s E hE
    let q : s → (I →₀ k) := fun x => Finsupp.single x.1 1
    have hq : LinearIndependent k q :=
      (Finsupp.linearIndependent_single_one k I).comp _ Subtype.val_injective
    have homogeneous_submodule_as_span : ∀ f : I →₀ k, f.support ⊆ s → f ∈ Submodule.span k (Set.range q) := by
      intro f hf
      rw [← Finsupp.sum_single f, Finsupp.sum_of_support_subset f hf _ (by simp)]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    have exp_nilpotent_intertiner : ∀ f : I →₀ k, f.support ⊆ s → f = ∑ y : s, f y • q y := by
      intro f hf
      conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum_of_support_subset f hf _ (by simp)]
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [q]
    obtain ⟨h1, h2⟩ := trace_equals_matrix_diagonal_sum q (fun x y => E (q x) y) E hq (fun f => homogeneous_submodule_as_span _ (hE f))
      (fun x => exp_nilpotent_intertiner _ (hE _))
    refine ⟨h1, ?_⟩
    rw [h2, ← Finset.sum_coe_sort s]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
