module
public import Proofs.homogeneous_ideal_membership_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership

open MvPolynomial

namespace degree_zero_homogeneous_constant

theorem homogeneous_degree_zero_is_constant_degree_zero_homogeneous_constant {σ K : Type} [Field K] {f : MvPolynomial σ K} (hf : f.IsHomogeneous 0) :
    f = C (f.coeff 0) :=
  (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp (hf.totalDegree_le))

end degree_zero_homogeneous_constant

theorem homogeneous_degree_zero_is_constant_ref : degree_zero_homogeneous_constant := by
  intro q N ι K _ _ _ f hf hz g _
  have hc : ∀ a, f a = C ((f a).coeff 0) := fun a => degree_zero_homogeneous_constant.homogeneous_degree_zero_is_constant_degree_zero_homogeneous_constant (hf a)
  obtain ⟨a, ha⟩ : ∃ a, (f a).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hz (fun _ => 1) (fun a => by rw [hc a, h a]; simp)
    exact one_ne_zero (congrFun h1 0)
  have hu : IsUnit (f a) := by
    rw [hc a]
    exact ha.isUnit.map C
  have hmem : f a ∈ Ideal.span (Set.range f) := Ideal.subset_span (Set.mem_range_self a)
  rw [Ideal.eq_top_of_isUnit_mem _ hmem hu]
  exact Submodule.mem_top

end bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership
