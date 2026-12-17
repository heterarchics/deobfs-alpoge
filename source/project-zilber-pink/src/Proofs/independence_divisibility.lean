module
public import Proofs.galois_twist_approximation
public import Proofs.coordinate_map_expansion_surjective

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.independence_via_divisibility
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem indep_diff_of_divisibility (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : saturation_set → uniform_ball w.D q}
    {Y : saturation_set → uniform_ball w.D q'} (hXY : proper_analytic_action_data (pair_height_add X Y)) (hP : prime_ideal_degree p ∣ q') :
    Indep (fun o => compose_projection_inclusion p X o - compose_projection_inclusion p Y o) X := by
  obtain ⟨R, _, e, he⟩ := additive_combinatorics_sieve.Field.coord_map_quotient.coord_map_finite_decomposition (w.ext_galois_basis 1) p.1.ι hP
  obtain ⟨_, hY, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  have h_winding_integral : proper_analytic_action_data fun o => e (Y o) := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config hY e
  obtain ⟨hC, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (show proper_analytic_action_data (pair_height_add (fun o => (e (Y o)).1) fun o => (e (Y o)).2) from h_winding_integral)
  have hCX : Indep (fun o => (e (Y o)).1) X :=
    h_ae_linear.symm.mono (fun ω ω' h => by simp only [h]) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.Z_independent_of_itself X)
  have hS := (Indep.apply_equiv_x hC hCX fun x =>
    Equiv.subLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (inv_apply_2 (w.ext_galois_basis 1) x))).2
  refine hS.mono (fun ω ω' h => ?_) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.Z_independent_of_itself X)
  simp only [Equiv.subLeft_apply, he] at h
  have key : ∀ o, compose_projection_inclusion p X o - compose_projection_inclusion p Y o = RingHom.kerLift p.1.ι
      (Ideal.Quotient.mk (RingHom.ker p.1.ι) (inv_apply_2 (w.ext_galois_basis 1) (X o)) -
        Ideal.Quotient.mk (RingHom.ker p.1.ι) (inv_apply_2 (w.ext_galois_basis 1) (Y o))) := by
    intro o
    simp only [map_sub, RingHom.kerLift_mk, compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map]
  rw [key ω, key ω', h]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.independence_via_divisibility
