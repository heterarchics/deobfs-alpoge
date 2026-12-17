import Proofs.witt_vector_truncation_2

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3.witt_truncation_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_truncate_eval_congruence

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem witt_vector_eval_map_commute {d n : ℕ} (z : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : computable_with_exp_bound K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : computable_with_exp_bound K (fun _ : Fin d => n) →+* K)
        (teichm_ller_lift p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem witt_vector_truncate_eval_congruence {d n : ℕ} {x y : Fin d → WittVector p K} (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end witt_truncate_eval_congruence

open witt_truncate_eval_congruence in
theorem evaluation_commutes_with_truncation_main : evaluation_commutes_with_truncation := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [ev_map_commute]
  refine DFunLike.congr_fun (eval_congr_on_vars fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (eval z (Ξ l)) := by
    rw [witt_vector_eval_map_commute]
    exact witt_vector_truncate_eval_congruence (fun i => truncate_n_map_ghostComp_eq (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, valuation_ring_structure.iterated_frobenius, WittVector.iterate_frobenius_coeff, valuation_ring_structure.map,
    WittVector.map_coeff, witt_truncation_eval, valuation_ring_structure.iterated_frobenius, WittVector.iterate_frobenius_coeff, map_pow, hj]

end bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3.witt_truncation_evaluation
