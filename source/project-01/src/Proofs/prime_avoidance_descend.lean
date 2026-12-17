import Proofs.galois_descend_spec_morphism
import Proofs.ring_aut_torsion
import Proofs.standard_etale_chart
import Proofs.scheme_spec_valuation
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.spec_lattice_torus
open CategoryTheory AlgebraicGeometry
open galois_stabilizer_arithmetic (proper_integral_group_object_galois_stabilizer_arithmetic field_structure_def algebraic_closure_Q_galois_stabilizer_arithmetic)
open lattice_reindexing_linear_maps.finite_cover_structure (low_rank_decomposition_circuit_complexity_encoding_3 conjugate_clm)

theorem eval_map_iff_aeval {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : axiom_bundle.valuation_ring_structure A i) {U : A.X.left.Opens} (m : ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ U) :
    ⊤ ≤ (axiom_bundle.valuation_ring_structure.map A ψ h P).additive_spec_hom_left_component ⁻¹ᵁ U ∧ ∀ s, axiom_bundle.ev (axiom_bundle.valuation_ring_structure.map A ψ h P).additive_spec_hom_left_component U s = ψ (axiom_bundle.ev P.additive_spec_hom_left_component U s) := by
  rw [axiom_bundle.map_compose_ring_hom]
  exact axiom_bundle.standard_etale_charts.ev_naturality_x m ψ

theorem reduction_map_lift_addMonoidHom {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} (P : low_rank_decomposition_circuit_complexity_encoding_3 A e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z), conjugate_clm A (fun z _ => k z) P = P) :
    ∃ P' : axiom_bundle.main_structure_unitary_approximation_setup A, axiom_bundle.valuation_ring_structure.map A e rfl P' = P := by
  obtain ⟨y, hy⟩ := lattice_reindexing_linear_maps.finite_cover_structure.galois_descend_spec_morphism e P.additive_spec_hom_left_component fun σ k => (axiom_bundle.map_compose_ring_hom A _ _ P).symm.trans (congrArg axiom_bundle.valuation_ring_structure.additive_spec_hom_left_component (h σ k))
  have := lattice_reindexing_linear_maps.finite_cover_structure.field_map_to_complex_is_epi e
  have w : y ≫ A.X.hom = axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) := swap_sum_components (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e A.X.hom y ((congrArg (· ≫ A.X.hom) hy).trans (Over.w P.hom))
  let P' : axiom_bundle.main_structure_unitary_approximation_setup A := Additive.ofMul (Over.homMk (U := axiom_bundle.spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) (V := A.X) y w)
  exact ⟨P', axiom_bundle.valuation_ring_structure.ext ((axiom_bundle.map_compose_ring_hom A e rfl P').trans hy)⟩

theorem ev_field_point_unit {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : axiom_bundle.ev P U 1 = 1 :=
  (dif_pos h).trans (one_2 P U h)

theorem pair_eval_alg_hom {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) {U U' : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) (n : axiom_bundle.ev P U s ≠ 0)
    (e : U ⊓ U' = Y.basicOpen s) : ⊤ ≤ P ⁻¹ᵁ U' :=
  (ring_hom_mem_image_iff P U').2 ((e.ge.trans inf_le_right) ((ring_hom_mem_image_iff P _).1 (basis_repr_decomposition P U h s fun z => n ((dif_pos h).trans z))))

end theta_abelian_variety_heights.P.spec_lattice_torus
