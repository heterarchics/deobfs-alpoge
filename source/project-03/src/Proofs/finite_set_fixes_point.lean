import Proofs.spectrum_map_comp

namespace kz_exponential_property

open NumberField galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : intermediate_field_Q_galois_stabilizer_arithmetic}

theorem finite_set_fixes_point_proof {A : proper_integral_group_object_galois_stabilizer_arithmetic K} (P : main_structure_unitary_approximation_setup A) :
    ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g : stabilizer_of_intermediate_field K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.additive_spec_hom_left_component x))
  have hr : Set.range P.additive_spec_hom_left_component ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.additive_spec_hom_left_component hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.additive_spec_hom_left_component := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact spectrum_map_composition.spectrum_map_coordinate_composition P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => tree_truncation_data.ext ?_⟩
  show spec_map_of_ring_hom_galois_stabilizer_spec (g.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component = _
  rw [← e, ← Category.assoc, spec_map_of_ring_hom_galois_stabilizer_spec, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y := congrArg (fun f : CommRingCat.of K ⟶ .of algebraic_closure_Q_galois_stabilizer_arithmetic => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end kz_exponential_property
