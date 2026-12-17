import Proofs.valuation_ring_extension
import Proofs.discrete_valuation_ring_props
import Proofs.integral_closure_module

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : extension_data_valuation_ring_integral_closure F K g)

theorem extension_data_valuation_ring_integral_closure.integral_adjoin_iff_mem_and_integral (f : K) :
    IsIntegral (Algebra.adjoin D.O {D.φ.1}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {D.φ.1}) f := by
  have le : Algebra.adjoin D.O {D.φ.1} ≤ (Algebra.adjoin F {D.φ.1}).restrictScalars D.O :=
    Algebra.adjoin_le Algebra.subset_adjoin
  refine ⟨fun h => ⟨D.integral_adjoin_phi_in_V h, h.map_of_comp_eq
    ((Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict (Algebra.adjoin F {D.φ.1}) fun x => le x.2)
    (RingHom.id K) (RingHom.ext fun _ => rfl)⟩, fun ⟨hV, h⟩ => ?_⟩
  have := D.phi_transcendental_and_finite_dim.2
  obtain ⟨p, hp, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (Algebra.adjoin D.O {D.φ.1}) K) (p := (minpoly F⟮D.φ.1⟯ f).map (algebraMap _ K))
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, D.adjoin_over_subring_from_valuation_ring
      (minpoly_coeff_in_adjoin D.phi_transcendental_and_finite_dim.1 h i) (D.minpoly_coefficients_in_valuation_ring_adjoin_valuation_ring_extension hV i)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩)
    ((minpoly.monic (Algebra.IsIntegral.isIntegral f)).map _)
  exact ⟨p, hm, by rw [← Polynomial.eval_map, hp, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩

theorem extension_data_valuation_ring_integral_closure.exists_renaming_closure_finite :
    Module.Finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) :=
  have := D.phi_transcendental_and_finite_dim.2
  have := is_discrete_valuation_ring_O fun a => (D.mem a).1
  have := O_is_fraction_ring_of_F fun a => (D.mem a).1
  integral_closure_finite_module_valuation_ring_integral_closure D.phi_transcendental_and_finite_dim.1 D.O

theorem smooth_ae_extension : residue_finiteness_property := by
  intro F K _ _ _ _ g D
  obtain ⟨τ, hτ, -⟩ := D.surjective_reduction_map_exists
  refine ⟨surjective_ring_hom_to_O_is_finite (fun a => (D.mem a).1) τ hτ, D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension, D.main_bound_with_constant_c, ?_⟩
  rintro ψ (rfl | rfl)
  exacts [⟨D.exists_renaming_closure_finite, D.integral_adjoin_iff_mem_and_integral⟩, ⟨D.swap.exists_renaming_closure_finite, D.swap.integral_adjoin_iff_mem_and_integral⟩]

end bounded_height_framework.height_bound_conjectures_2.Field
