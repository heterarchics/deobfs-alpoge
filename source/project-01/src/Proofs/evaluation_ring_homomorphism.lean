import Proofs.germ_valuation_homogeneous_poly
import Proofs.degree_scaling_ratio_bound
import Proofs.germ_growth_class_roots
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
open E291425 (degree_2 surjective_valuation_structure)
variable {δ : ℕ} (S : ultrafilter_limit_homomorphism δ)
def ev (j : ℤ) (A : hermitian_complex_structure S.algebraic_closure_type 2) (n : ℕ) : Φ := aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (bind₁ (S.ι n j) (S.lift_mv_poly n A))
theorem ev_C (j : ℤ) (c : S.algebraic_closure_type) : block_map Φ (ev S j (C c)) = block_map Φ fun n => algebraMap dual_algebraic_closure_Q Φ (germ_rep (c : Q) n) :=
  Germ.coe_eq.2 ((S.approx_preserves_constant_embedding (τ := Fin 3) c).mono fun n h => by rw [ev, h, bind₁_C_right, aeval_C])
def ev_ring_homomorphism (j : ℤ) : hermitian_complex_structure S.algebraic_closure_type 2 →+* Germ germ_filter Φ := RingHom.mk' ⟨⟨fun A => block_map Φ (ev S j A), (ev_C S j 1).trans (Germ.coe_eq.2
    ((germ_one_eventually_one (K := dual_algebraic_closure_Q)).mono fun _ h => (congrArg _ h).trans (map_one _)))⟩, fun A B => Germ.coe_eq.2
      ((S.block_matrix_mul_lattice_reduction_congruence A B).mono fun n h => by rw [ev, h, map_mul, map_mul]; rfl)⟩
  fun A B => Germ.coe_eq.2 ((S.specialization_additive_specialization_and_algebraic_closure_transfer A B).mono fun n h => by rw [ev, h, map_add, map_add]; rfl)
theorem ev_injective_if_algebraic (rational_point_extension : good_triple_properties) {f} (hf : S.converges_to_delta f) (u : S.unbounded_integral_degree) (j : ℤ) (d : ℕ) : ∀ᶠ n in germ_filter, ∀ G : hermitian_complex_structure dual_algebraic_closure_Q 2, G.IsHomogeneous d →
    aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (bind₁ (S.ι n j) G) = 0 → G = 0 := (sigma_tendsto_at_top S hf u j (d + 1)).mono fun n l G h z => by_contra fun n0 => by
  have := totalDegree_le_of_dvd_of_isDomain (((rational_point_extension dual_algebraic_closure_Q _ _ _ (S.probability_x n j)).1 G (complex_structure_matrix.is_nonzero_homogeneous_intro h n0).1).1
    (homogeneous_vanishes_implies_zero_germ_evaluation_and_homogeneous_polynomials (h.aeval _ (S.probability_x n j).hom.1) z)) n0
  rw [h.totalDegree n0, (S.probability_x n j).hom.2.totalDegree (S.probability_x n j).prime.ne_zero] at this
  omega
theorem eventually_linear_independent_evaluation {r : ℕ} {A : Fin r → hermitian_complex_structure S.algebraic_closure_type 2} (h : LinearIndependent S.algebraic_closure_type A) :
    ∀ᶠ n in germ_filter, ∀ c : Fin r → dual_algebraic_closure_Q, ∑ i, C (c i) * S.lift_mv_poly n (A i) = 0 → c = 0 := germ_forall_swap fun c => by
  by_cases z : ∀ᶠ n in germ_filter, ∑ i, C (c n i) * S.lift_mv_poly n (A i) = 0
  swap
  · exact (germ_filter_complement z).mono fun _ a b => (a b).elim
  suffices ∀ i, block_map dual_algebraic_closure_Q (fun n => c n i) = 0 from
    (eventually_all.2 fun i => Germ.coe_eq.1 (this i)).mono fun n a _ => funext a
  refine fun i => by_contra fun n0 => ?_
  obtain ⟨φ, -, f1, f2, -⟩ := transfer_to_smaller_field (σ := Fin 3) (algebraMap S.algebraic_closure_type Q) n0
  refine f1 (Fintype.linearIndependent_iff.1 h (fun i => φ (block_map dual_algebraic_closure_Q fun n => c n i)) (MvPolynomial.ext _ _ fun α => ?_) i)
  have : block_map dual_algebraic_closure_Q (∑ i, (fun n => c n i) * germ_rep (algebraMap S.algebraic_closure_type Q ((A i).coeff α))) = block_map dual_algebraic_closure_Q 0 :=
    Germ.coe_eq.2 ((z.and (eval_germ_poly_coeff_eventually (τ := Fin 3) (K := dual_algebraic_closure_Q))).mono fun n a => by
      simpa [coeff_sum, ultrafilter_limit_homomorphism.lift_mv_poly, a.2, coeff_map] using congrArg (·.coeff α) a.1)
  simp only [map_sum, map_mul, map_zero, show ∀ a, block_map dual_algebraic_closure_Q (germ_rep a) = a from germ_rep_coe_eq_id] at this
  simp only [coeff_sum, coeff_smul, smul_eq_mul, ← f2, ← map_sum]
  exact (congrArg φ this).trans φ.map_zero

end height_chain_conjectures.approximation_germ_main.U
