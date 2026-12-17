import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.vanishing_ideal_lifting
import Proofs.weighted_homogeneous_vanishing
import Proofs.scheme_evaluation_geometry
import Proofs.weighted_homogeneous_coeff_map
import Proofs.scheme_morphism_evaluation
import Proofs.graded_algebra_surjection
import Proofs.galois_ring_integers

namespace vanishing_ideal_cone_geometry

open CategoryTheory AlgebraicGeometry Limits MvPolynomial galois_stabilizer_arithmetic kz_exponential_property MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : affine_cover_data_vanishing_ideal_cone_geometry X ι} {θ : (spec e ⟶ X) ≃ G} (h₁ : ∀ P, c.solution_point_data P.left (x (θ P)))
include h₁

end

section
variable {k : intermediate_field_Q_galois_stabilizer_arithmetic} {G ι : Type} [AddCommGroup G] {x : G → ι → algebraic_closure_Q_galois_stabilizer_arithmetic} {X : Over (Spec (.of k))}
  {c : affine_cover_data_vanishing_ideal_cone_geometry X ι} {θ : (spec (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ X) ≃ G} (h₁ : ∀ P, c.solution_point_data P.left (x (θ P)))
include h₁

theorem existence_of_vanishing_morphism (h0 : x 0 ≠ 0)
    (char_coeff_map_range : ∀ g : stabilizer_of_intermediate_field k, ∃ u : algebraic_closure_Q_galois_stabilizer_arithmetic, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := galois_ring_of_integers.is_galois_extension_galois_ring_of_integers ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := char_coeff_map_range ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ := affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.nsmul_map_descent c (RingHom.id k) (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem group_action_frame.equivariant_bijejection_and_evaluation {k : intermediate_field_Q_galois_stabilizer_arithmetic} {G ι : Type} [Finite ι] [AddCommGroup G] [DistribMulAction (stabilizer_of_intermediate_field k) G]
    {x : G → ι → algebraic_closure_Q_galois_stabilizer_arithmetic} (h : group_action_frame k x)
    (law : entropy_admissibility (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) : ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic k) (c : affine_cover_data_vanishing_ideal_cone_geometry A.X ι) (θ : main_structure_unitary_approximation_setup A ≃+ G),
      (∀ (g : stabilizer_of_intermediate_field k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.solution_point_data P.additive_spec_hom_left_component (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : tree_truncation_data A e, c.solution_point_data P.additive_spec_hom_left_component y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.geometrically_integral_proper_scheme_characterization
  have key : ∀ (P : spec (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ X) a, c.solution_point_data P.left (x a) → θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.smul.1 (h₁ P)
    exact h.inj _ _ u hu
  have char_coeff_map_range : ∀ (g : stabilizer_of_intermediate_field k) a, ∃ u : algebraic_closure_Q_galois_stabilizer_arithmetic, u ≠ 0 ∧ (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := proper_integral_finite_type_tensor X X
  obtain ⟨_, _⟩ := proper_integral_finite_type_tensor (X ⊗ X) X
  have extended_model : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      dense_in_closed_open ((·.left) '' (Set.univ : Set (spec (algebraMap k algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact alg_closed_surjectivity_vanishing_ideal_cone_geometry _ T
  have existence_of_lattice_with_height_bound := law.nsmul_map_descent k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using char_coeff_map_range g (g⁻¹ • a.1)
    · simpa using char_coeff_map_range g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := morphism_gluing_existence c (extended_model (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (difference_vanishing_on_open h₁ ![fst X X, snd X X] existence_of_lattice_with_height_bound P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := existence_of_vanishing_morphism h₁ (h.ne 0) fun g => by simpa using char_coeff_map_range g 0
  obtain ⟨grp, hg⟩ := group_object_from_subtraction θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => away_ring_hom_ext (extended_model X) fun P _ => e P) fun f g e => away_ring_hom_ext (extended_model _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := char_coeff_map_range g (θ P)
  refine ((h₁ P).map c (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)).smul.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end vanishing_ideal_cone_geometry
