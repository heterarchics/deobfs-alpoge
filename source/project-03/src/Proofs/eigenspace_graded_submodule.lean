module
public import Proofs.kahler_differential_basis

public section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open DirectSum

variable {A K : Type} [CommRing A] [Field K]

private def eigenspace_submodule_valuation_ring_division_transfer (i : A →+* K) (σ : K →+* K) (d : ℤ) : Submodule ℤ A :=
  (AddMonoidHom.eqLocus (σ.toAddMonoidHom.comp i.toAddMonoidHom)
    ((AddMonoidHom.mulLeft ((2 : K) ^ d)).comp i.toAddMonoidHom)).toIntSubmodule

private theorem eigenspace_membership_iff {i : A →+* K} {σ : K →+* K} {d : ℤ} {v : A} :
    v ∈ eigenspace_submodule_valuation_ring_division_transfer i σ d ↔ σ (i v) = 2 ^ d * i v := Iff.rfl

private theorem eigenspace_graded_monoid [CharZero K] (i : A →+* K) (σ : K →+* K) :
    SetLike.GradedMonoid (eigenspace_submodule_valuation_ring_division_transfer i σ) where
  one_mem := by simp [eigenspace_membership_iff]
  mul_mem := by
    intro d e a b ha hb
    rw [eigenspace_membership_iff] at ha hb ⊢
    rw [map_mul, map_mul, ha, hb, zpow_add₀ two_ne_zero]
    ring

private theorem iSupIndep_of_injective_ring_hom [CharZero K] {i : A →+* K} (hi : Function.Injective i)
    (σ : K →+* K) : iSupIndep (eigenspace_submodule_valuation_ring_division_transfer i σ) := by
  let E : ℤ → Submodule ℚ K := fun d ↦
    Module.End.eigenspace σ.toRatAlgHom.toLinearMap ((2 : ℚ) ^ d)
  have hE : iSupIndep E := (Module.End.eigenspaces_iSupIndep _).comp
    (zpow_right_injective₀ two_pos (by norm_num))
  have hmem : ∀ d, ∀ v ∈ eigenspace_submodule_valuation_ring_division_transfer i σ d, i v ∈ E d := fun d v boolean_component_weight ↦ by
    simp [E, eigenspace_membership_iff.1 boolean_component_weight, Rat.smul_def]
  intro d
  rw [Submodule.disjoint_def]
  intro v boolean_component_weight hv'
  have hsup : ⨆ e, ⨆ (_ : e ≠ d), eigenspace_submodule_valuation_ring_division_transfer i σ e ≤
      ((⨆ e, ⨆ (_ : e ≠ d), E e).restrictScalars ℤ).comap i.toIntAlgHom.toLinearMap :=
    iSup₂_le fun e he w hw ↦ le_iSup₂ (f := fun e (_ : e ≠ d) ↦ E e) e he (hmem e w hw)
  exact hi ((Submodule.disjoint_def.1 (hE d) _ (hmem d v boolean_component_weight) (hsup hv')).trans (map_zero i).symm)

theorem geometric_data_holds : geometric_data := by
  intro A K _ _ _ i σ hi hA V _ ξ τ
  have htop : iSup (eigenspace_submodule_valuation_ring_division_transfer i σ) = ⊤ := by
    rw [eq_top_iff, ← Submodule.toAddSubgroup_le, Submodule.top_toAddSubgroup, ← hA]
    exact (AddSubgroup.closure_le _).2 <|
      Set.iUnion_subset fun d w hw ↦ Submodule.mem_iSup_of_mem d hw
  let := eigenspace_graded_monoid i σ
  let := (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_of_injective_ring_hom hi σ)
    htop).chooseDecomposition
  let : GradedRing (eigenspace_submodule_valuation_ring_division_transfer i σ) := {}
  let f : ∀ d, eigenspace_submodule_valuation_ring_division_transfer i σ d →+ V := fun d ↦
    (AddMonoidHom.mulLeft ((τ ^ d : Vˣ) : V)).comp
      (ξ.toAddMonoidHom.comp (eigenspace_submodule_valuation_ring_division_transfer i σ d).subtype.toAddMonoidHom)
  have house_one_le_one_house_function_and_theta_polynomials : f 0 (GradedMonoid.GOne.one (A := fun n ↦ eigenspace_submodule_valuation_ring_division_transfer i σ n)) = 1 := by
    simp [f]
  have hmul : ∀ {d e : ℤ} (a : eigenspace_submodule_valuation_ring_division_transfer i σ d) (b : eigenspace_submodule_valuation_ring_division_transfer i σ e),
      f (d + e) (GradedMonoid.GMul.mul (A := fun n ↦ eigenspace_submodule_valuation_ring_division_transfer i σ n) a b) = f d a * f e b := by
    intro d e a b
    simp [f, zpow_add]
    ring
  refine ⟨(toSemiring f house_one_le_one_house_function_and_theta_polynomials hmul).comp (decomposeRingEquiv (eigenspace_submodule_valuation_ring_division_transfer i σ)).toRingHom,
    fun d v boolean_component_weight ↦ ?_⟩
  change toSemiring f house_one_le_one_house_function_and_theta_polynomials hmul (decompose (eigenspace_submodule_valuation_ring_division_transfer i σ) v) = _
  rw [decompose_of_mem _ (eigenspace_membership_iff.2 boolean_component_weight), toSemiring_of]
  rfl

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
