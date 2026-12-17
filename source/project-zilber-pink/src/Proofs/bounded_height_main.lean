module
public import Proofs.witt_frobenius_endomorphism
import Proofs.witt_vector_evaluation_2
import Proofs.witt_polynomial_variable

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem main_theorem_bounded_height_framework : evaluation_compatibility_bounded_height_framework := by
  intro p _ K _ ι d n c S _ _ z
  refine MvPolynomial.algHom_ext fun v => ?_
  obtain ⟨⟨q, j⟩, hj⟩ := v
  have hjn : j < n := hj
  rw [AlgHom.comp_apply]
  have e1 := ev_coeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) ⟨(q, j), hj⟩
  rw [e1]
  unfold witt_frobenius_endomorphism
  have e2 := ev_coeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : ι × Fin d => n)) (c q.2 a) * teichm_ller_lift p (fun _ : ι × Fin d => n) K (q.1, a)) ⟨(q, j), hj⟩
  rw [e2]
  let f : main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : ι × Fin d => n) →+* S := (ev K (fun _ : ι × Fin d => n) z : main_hypotheses_bundle_automorphic_transfer_framework_2 K _ →+* S)
  have h1 : ev K (fun _ : ι × Fin d => n) z
      ((∑ a : Fin d, WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : ι × Fin d => n)) (c q.2 a) *
        teichm_ller_lift p (fun _ : ι × Fin d => n) K (q.1, a)).coeff j) =
      (WittVector.map f (∑ a : Fin d, WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : ι × Fin d => n)) (c q.2 a) *
        teichm_ller_lift p (fun _ : ι × Fin d => n) K (q.1, a))).coeff j := by
    rw [WittVector.map_coeff]
    rfl
  rw [h1]
  refine (variable_filtration_witt_coefficient.witt_truncate_eq_iff (n := n)).1 ?_ j hjn
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · congr 1
    ext i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact MvPolynomial.aeval_C _ _
  · exact truncate_map_ev (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a)

end bounded_height_framework
