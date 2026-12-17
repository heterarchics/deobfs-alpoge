import Proofs.fibonacci_growth_bounds
import Proofs.bounded_integer_conjectures
import Proofs.self_referential_existence
import Proofs.approximation_data_valuation
import Proofs.scaled_homomorphism_action
import Proofs.sc_iterate_growth

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation Matrix
variable {F : ℕ → ℕ} {S : zeta_measure_structure}
theorem identity_preservation (h : X.m_def_14 F S) : m_def_14 F S := by
  rintro D _ R rfl s k f σ x x' x'' u u'' α β fx
  obtain ⟨ζ, z, -, h⟩ := h D R k s f
  exact h σ x x' x'' u u'' α β (fx ζ (algebraic_in_bounded_set z))
theorem transfer_under_map (g : fast_growing_structure F) (h : existence_of_c_n F S) : X.existence_of_c_n F S := fun D R s ite_choice =>
  let ⟨c, l, h⟩ := h D R s ite_choice; ⟨c, l, D.n, s.2.1.1.trans (g.inverse_right_mul_eq_one R), h⟩
theorem finSuccEquiv_degree_bounded (fiber_norm_scaling : irreducible_triple_structure.invertible_scaling_element_exists_approximation_hypotheses_valuation_definitions (A 20)) (g : fast_growing_structure F) (property_embedding_monotone_in_R : consequences F) (hk : unit_action_preservation F S) : Ab_condition_def (iterate_99 F) S := fun D C M T o m R z => by
  have := g.prod_pow_units z.sd.1
  obtain ⟨c, cm⟩ := (property_embedding_monotone_in_R D R z.sd).1
  obtain ⟨α, q, -, a, -, f, n⟩ := fiber_norm_scaling D _ c (monotone_in_rank_bound z.sd) cm
  obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (measurable_bounded_measurable_bounded_integrability.lattice_hom_implies_scaled_hom a.1)
  obtain ⟨h1, h2⟩ := hk (F (F (F (F R)))) T D D o 1 M m z.property_downward.up
  obtain ⟨x, e, xs⟩ := h2 c cm.1 (valuation_bound_monotone_in_radius cm.2)
  rw [measurable_bounded_measurable_bounded_integrability.hom_identity_action] at e
  subst e
  exact ⟨(monotone_in_rank_bound z.sd).2.1.1, z.block_diag.up, x, γ, ⟨f, n⟩, xs.up, (h1 D 1 M m γ _ z.property_downward.up (square_upper_bound q (K.infl_bound_via_A g (n := 3) (by decide) _)) (by rw [Matrix.mul_one, Matrix.one_mul])).up⟩

end fast_growing_bounds_algebraic.M
