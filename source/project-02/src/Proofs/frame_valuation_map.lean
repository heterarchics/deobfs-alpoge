import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Module reduced_basis_valuation Polynomial
open scoped Classical

namespace frame_val_linear_map

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def linear_map_mul_eval [alg_closed_char_zero_with_transcendental_ext k K] (hL : frame_map_linearity) (X : Frame k K) (y : valuation_subring_data_reduced_basis_valuation k K) : K →ₗ[k] k where
  toFun := X.residue_map_abbrev y
  map_add' f g := (hL k K X y f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, RingHom.id_apply, smul_eq_mul]
    exact (hL k K X y f 1 c).2

theorem frame_val_finite_sum (X : Frame k K) (c : k) (η : K)
    (hfin : {y : valuation_subring_data_reduced_basis_valuation k K | y.upper_tail_sup 1 (X.x - algebraMap k K c)}.Finite) :
    int_to_zmod_reduction X c η = ∑ y ∈ hfin.toFinset, X.residue_map_abbrev y η :=
  finsum_mem_eq_finite_toFinset_sum (fun y => X.residue_map_abbrev y η) hfin

end frame_val_linear_map

open frame_val_linear_map in
theorem frame_val_additive_property : val_prop_9 := by
  intro hC hP hO hT hK k K _ _ _ _ X s b hB
  obtain ⟨-, -, -, hfin, -⟩ := hO k K X s b hB
  have hT' := hT k K X s b hB
  refine ⟨fun u => ?_, fun d a ha η hη => ?_⟩
  · refine ⟨∑ i, u i • ∑ y ∈ (hfin (b i)).toFinset, linear_map_mul_eval hC.h_frame_map_linearity X y, fun η hη => ?_⟩
    rw [(hT' η hη).2.2.2 u]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frame_val_finite_sum X (b i) η (hfin (b i))]
    rfl
  · obtain ⟨hlift, θ, hθ, -⟩ := hP k K X
    obtain ⟨a', ⟨ha', ha'_prop⟩, -⟩ := hlift d 0
    have e1 : frame_deriv_sum X a η = frame_deriv_sum X a' η :=
      (hθ d a ha ⟨η, hη⟩).trans (hθ d a' ha' ⟨η, hη⟩).symm
    rw [e1, hK k K X s b hB d a' ha' ha'_prop η hη, (hT' η hη).2.2.2 (fun i => d (b i))]

end bounded_height_framework.scheme_height_bounds.Val
