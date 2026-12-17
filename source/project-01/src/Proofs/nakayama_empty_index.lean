module
public import Proofs.nakayama_differential_complex

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial TensorProduct

variable {ι B : Type*} [IsEmpty ι] [CommRing B] {m : ℕ}

private lemma homogeneous_submodule_trivial (hm : 1 ≤ m) {p : MvPolynomial ι B}
    (hp : p ∈ homogeneousSubmodule ι B m) : p = 0 := by
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra h
  have hs := (mem_homogeneousSubmodule _ _).mp hp h
  rw [Subsingleton.elim s 0, map_zero] at hs
  omega

private lemma tensor_element_in_submodule_is_zero {𝔞 : Ideal (MvPolynomial ι B)} {P : Type*}
    [AddCommGroup P] [Module B P] (hm : 1 ≤ m) {x : (MvPolynomial ι B ⧸ 𝔞) ⊗[B] P}
    (hx : x ∈ homogeneous_component_submodule_tensor 𝔞 P m) : x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  have : Subsingleton (homogeneousSubmodule ι B m) :=
    ⟨fun a b => Subtype.ext <| (homogeneous_submodule_trivial hm a.2).trans
      (homogeneous_submodule_trivial hm b.2).symm⟩
  rw [Subsingleton.elim y 0, map_zero]

theorem nakayama_empty_index_main : nakayama_empty_index_statement := by
  intro ι B B' ν _ _ _ _ _ 𝔞 q m hm N c hc _
  refine ⟨0, 0, fun _ _ => Submodule.zero_mem _, fun I hI => ?_⟩
  obtain rfl := Finset.eq_empty_of_isEmpty I
  have h0 := tensor_element_in_submodule_is_zero (hm.trans (Nat.le_add_right m (q * N))) (hc ∅ hI)
  simp [alternating_sum_operator, h0]

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
