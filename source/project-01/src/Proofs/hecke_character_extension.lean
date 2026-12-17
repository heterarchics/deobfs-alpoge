import Proofs.abelian_variety_l_function
import Proofs.invariant_form_structure
import Proofs.root_of_unity_integral_matrix
import Proofs.character_torsion_finiteness

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.hermitian_complex_structure
open Matrix matrix_quadratic_forms_2

theorem taylor_product_expansion {K : galois_stabilizer_spec.field_structure_def} {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g : ℕ} (F : abelian_variety_multiplicative_structure A e g) :
    ∃ E, polarization_condition_matrix_quadratic_forms_2 F.complex E 0 := by
  have d := F.dim_eq
  subst d
  have x : axiom_bundle.schematization_data (X := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) F.parameter F.exp := ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩
  obtain ⟨H, h1, h2⟩ := group_action_lifting.T.existence_positive_definite_matrix (B := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) x (axiom_bundle.tangent_space_surjectivity_main_result K (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) _ _ _ _ x)
  have m : ∀ a, F.exp (F.period *ᵥ Pi.single a 1) = 0 := fun a => (F.kernel _).2 ⟨Pi.single a 1,
    congrArg _ (funext fun i => by simp [Pi.single_apply])⟩
  obtain ⟨E, a, p⟩ := eval_2 h1 F.period_complex.1 F.period_complex.2.1 fun a b => h2 _ (m a) _ (m b)
  exact ⟨E, a, p, 0, by simp⟩

theorem mem_2 {K : galois_stabilizer_spec.field_structure_def} {χ : galois_stabilizer_spec.stabilizer_of_intermediate_field K →* modular_ring_type} (h : cyclotomic_character_action χ) (s : galois_stabilizer_spec.stabilizer_of_intermediate_field K) : χ s ∈ modular_family_torsion := by
  simp only [modular_family_torsion, Subring.mem_iInf]
  exact fun N N' d => zmod_cast_compatibility s.1 (χ s) (h s) N N' d

theorem inv_2 {K : galois_stabilizer_spec.field_structure_def} [NumberField K] {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g : ℕ}
    (F : abelian_variety_multiplicative_structure A e g) {χ : galois_stabilizer_spec.stabilizer_of_intermediate_field K →* modular_ring_type} (h : cyclotomic_character_action χ) :
    ∃ E, is_polarization_pair F.complex E ∧ ∀ s, modular_polarization_relation (F.law s) (χ s) E E := by
  obtain ⟨E, hE⟩ := taylor_product_expansion F
  obtain ⟨c1, c2⟩ := unconditional_trivial_conclusion K A e g F χ h E 0 hE
  let v : modular_ring_type →+* ZMod (16 : ℕ+) := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  refine sum_adjugate_product_bound F.law χ ((v.mapMatrix.toMonoidHom.comp F.law).prod (v.toMonoidHom.comp χ)) E (is_polarization_pair F.complex)
    (fun a b p q => ⟨by rw [transpose_add, p.1, q.1, neg_add], ?_⟩)
    (fun s => (c1 s).imp fun D k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩) fun s o => c2 s (congrArg Prod.fst o) (congrArg Prod.snd o)
  have := p.2.add q.2
  rw [← Matrix.mul_add] at this
  exact (congrArg (fun X => (F.complexᵀ * X).PosDef) (int_matrix_cast_add (R := ℝ) a b)).mpr this

end complex_torus_lattice.P.hermitian_complex_structure

open complex_torus_lattice.P.hermitian_complex_structure Matrix in
theorem complex_torus_lattice.P.map_aeval_2 (_ : complex_torus_lattice.restricted_product_properties) : complex_torus_lattice.ranking_property := by
  intro K _
  obtain ⟨χ, h⟩ := matrix_quadratic_forms_2.exists_character_satisfying_property K
  refine ⟨fun s => ⟨χ (complex_torus_lattice.implies_4 s), mem_2 h _⟩, fun A e g Φ ⟨F, hj, hl, _⟩ => ?_⟩
  obtain ⟨E, r, c⟩ := inv_2 F h
  refine ⟨E, by rw [hj]; exact c_smul_formula F.period_complex.1 F.period_complex.2.1, by rw [hj]; exact r, fun s => ?_⟩
  have k : (F.law (complex_torus_lattice.implies_4 s))ᵀ * E.map (↑) * F.law (complex_torus_lattice.implies_4 s) = χ (complex_torus_lattice.implies_4 s) • E.map (↑) := c (complex_torus_lattice.implies_4 s)
  rw [← hl] at k
  have z : (complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion E).map complex_torus_lattice.modular_family_torsion.subtype = E.map (↑) := Matrix.ext fun i l => map_intCast complex_torus_lattice.modular_family_torsion.subtype (E i l)
  apply Matrix.map_injective (f := complex_torus_lattice.modular_family_torsion.subtype) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, z]
  refine k.trans ?_
  rw [← z]
  rfl
