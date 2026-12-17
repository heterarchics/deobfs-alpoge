import Proofs.cartan_subalgebra_variety
import Proofs.lie_algebra_bilinear_form

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix theta_series_lie_algebra.axiom_dimension_formula theta_series_lie_algebra.LT.block_matrix_bilinear Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r : ℕ}

theorem bracket_of_pair_products (A A' : matrix_over (g₁ + r₁) ℚ) (B B' : matrix_over (g + r) ℚ) : ⁅map_finset_sum_matrix A B, map_finset_sum_matrix A' B'⁆ = map_finset_sum_matrix ⁅A, A'⁆ ⁅B, B'⁆ := by
  rw [Ring.lie_def, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, sub_sub_2]; rfl
theorem generated_elements_are_pair_products (h4 : complex_conjugation_axioms) {s : triplet_structure (g₁ + r₁)} {T : triplet_structure (g + r)} (h : combine_integrals s T ∈ extended_siegel_domain _ _)
    (P : matrix_over (g₁ + r₁) ℚ → matrix_over (g + r) ℚ → Prop) (p0 : P 0 0)
    (pa : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B') ∧ P ⁅A, A'⁆ ⁅B, B'⁆)
    (embed_to_r_vector : ∀ (c : ℚ) A B, P A B → P (c • A) (c • B)) (growth_subalgebra : ∀ f : ℂ →ₗ[ℚ] ℚ, P ((to_onnf_abbrev s).map f) ((to_onnf_abbrev T).map f)) :
    ∀ Z ∈ minimal_sub_object (combine_integrals s T), ∃ A B, P A B ∧ Z = map_finset_sum_matrix A B := by
  let 𝔥 : Lie ((g₁ + g) + (r₁ + r)) :=
    { carrier := {Z | ∃ A B, P A B ∧ Z = map_finset_sum_matrix A B}
      zero_mem' := ⟨0, 0, p0, zero_zero_lie_algebra_decomposition.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).1, add_add_lie_algebra_decomposition ..⟩
      smul_mem' := by
        rintro c _ ⟨A, B, a, rfl⟩
        exact ⟨_, _, embed_to_r_vector c _ _ a, smul_lie_algebra_decomposition ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).2, bracket_of_pair_products ..⟩ }
  have k : minimal_sub_object (combine_integrals s T) ≤ 𝔥 := sInf_le (lie_algebra_galois_descent.2 fun f => ⟨_, _, growth_subalgebra f, by
    rw [pairing_additivity h4 s T h, blockDiag_map_block_matrix_bilinear _ f.map_zero]⟩)
  exact fun Z one_point_weighted_sum_probabilistic_independence_bounds => k one_point_weighted_sum_probabilistic_independence_bounds

theorem evaluation_preserves_pairing (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) (A : matrix_over (g₁ + r₁) ℂ) (B : matrix_over (g + r) ℂ) :
    ev (combine_integrals s T) (map_finset_sum_matrix A B) = combine_integrals (ev s A) (ev T B) := by
  have h : -combine_integrals s T = combine_integrals (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [additive_block_matrix_bilinear, add_neg_cancel, add_neg_cancel, block_matrix_reindex_from_blocks, fromBlocks_zero]; rfl)
  simp only [eval_linear_map_equals_eval, h, blockDiag_toBlocks, multiplicative_block_matrix_bilinear, additive_block_matrix_bilinear]
theorem dimension_formula_intersection_kernel {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (π : X →ₗ[ℂ] V) (ι : W →ₗ[ℂ] X) (hι : Function.Injective ι)
    (K : Submodule ℂ W) (h : U ⊓ LinearMap.ker π = K.map ι) : finrank ℂ U = finrank ℂ (U.map π) + finrank ℂ K := by
  rw [← LinearMap.finrank_range_add_finrank_ker (π.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective ι hι K).finrank_eq, ← h, ← Submodule.finrank_map_subtype_eq U,
    Submodule.map_comap_subtype]
def base_three_property_automorphism_valuation_transfer (g₁ r₁ g r : ℕ) : triplet_structure (g₁ + r₁) × triplet_structure (g + r) →ₗ[ℂ] triplet_structure ((g₁ + g) + (r₁ + r)) where
  toFun p := combine_integrals p.1 p.2
  map_add' p q := (additive_block_matrix_bilinear ..).symm
  map_smul' c p := by
    show reindex _ _ _ = reindex _ _ (c • fromBlocks p.1 0 0 p.2)
    rw [fromBlocks_smul, smul_zero, smul_zero]; rfl
def poly_q_is (g₁ r₁ g r : ℕ) : triplet_structure ((g₁ + g) + (r₁ + r)) →ₗ[ℂ] triplet_structure (g₁ + r₁) where
  toFun X := X.submatrix (fun i => box_add_rearrangement g₁ r₁ g r (.inl i)) fun i => box_add_rearrangement g₁ r₁ g r (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem submatrix_projection_left_inverse (a : triplet_structure (g₁ + r₁)) (b : triplet_structure (g + r)) : poly_q_is g₁ r₁ g r (combine_integrals a b) = a := by
  ext i j
  show combine_integrals a b (box_add_rearrangement g₁ r₁ g r (.inl i)) (box_add_rearrangement g₁ r₁ g r (.inl j)) = a i j
  simp [combine_integrals]

theorem holds_lie_ideal_dimension_bounds (l : symplectic_orbit_axioms_bundle) : degree_additivity_via_cartan_subalgebra := by
  intro g₁ r₁ g r s hs T hT
  have h := (mem_set_block_diag_iff s T).2 ⟨hs, hT⟩
  have ad := ((l.orbit_stabilizer_axioms_2 _ _).2.2 _ h).1
  obtain ⟨𝔨, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := frame_properties l.complex_conjugation_axioms_2 _ s T ad
  refine ⟨𝔨, matrix_right_inverse, matrix_left_inverse, ?_⟩
  have a := generated_elements_are_pair_products l.complex_conjugation_axioms_2 h (fun A _ => A ∈ minimal_sub_object s) (zero_mem _)
    (fun _ _ _ _ a b => ⟨add_mem a b, LieSubalgebra.lie_mem _ a b⟩) (fun c _ _ a => LieSubalgebra.smul_mem _ c a)
    (lie_algebra_galois_descent.1 ((l.orbit_stabilizer_axioms_2 _ _).2.2 _ hs).1.2.2)
  have e : ∀ A B, ev (combine_integrals s T) (toC (map_finset_sum_matrix A B)) = combine_integrals (ev s (toC A)) (ev T (toC B)) :=
    fun A B => block_diag_toC_commutes A B ▸ evaluation_preserves_pairing s T _ _
  let 𝔥 : Lie (g₁ + r₁) :=
    { carrier := {A | ∃ B, map_finset_sum_matrix A B ∈ minimal_sub_object (combine_integrals s T)}
      zero_mem' := ⟨0, by rw [zero_zero_lie_algebra_decomposition]; exact zero_mem _⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← add_add_lie_algebra_decomposition]; exact add_mem a b⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, by rw [← smul_lie_algebra_decomposition]; exact LieSubalgebra.smul_mem _ c a⟩
      lie_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← bracket_of_pair_products]; exact LieSubalgebra.lie_mem _ a b⟩ }
  have b : minimal_sub_object s ≤ 𝔥 := sInf_le (lie_algebra_galois_descent.2 fun f => ⟨(to_onnf_abbrev T).map f, by
    rw [← blockDiag_map_block_matrix_bilinear _ f.map_zero, ← pairing_additivity l.complex_conjugation_axioms_2 s T h]; exact lie_algebra_galois_descent.1 ad.2.2 f⟩)
  have c : (idempotent_trace_decomposition (minimal_sub_object (combine_integrals s T)) (combine_integrals s T)).map (poly_q_is g₁ r₁ g r) = idempotent_trace_decomposition (minimal_sub_object s) s := by
    rw [idempotent_trace_decomposition, Submodule.map_span, idempotent_trace_decomposition]
    refine congrArg _ (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩, rfl⟩
      obtain ⟨A, B, a1, rfl⟩ := a Z one_point_weighted_sum_probabilistic_independence_bounds
      exact ⟨A, a1, ((congrArg _ (e A B)).trans (submatrix_projection_left_inverse _ _)).symm⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨B, hB⟩ := b hA
      exact ⟨_, ⟨_, hB, rfl⟩, (congrArg _ (e A B)).trans (submatrix_projection_left_inverse _ _)⟩
  have d : idempotent_trace_decomposition (minimal_sub_object (combine_integrals s T)) (combine_integrals s T) ≤ LinearMap.range (base_three_property_automorphism_valuation_transfer g₁ r₁ g r) := Submodule.span_le.2 (by
    rintro _ ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩
    obtain ⟨A, B, -, rfl⟩ := a Z one_point_weighted_sum_probabilistic_independence_bounds
    exact ⟨(_, _), (e A B).symm⟩)
  have := dimension_formula_intersection_kernel (idempotent_trace_decomposition (minimal_sub_object (combine_integrals s T)) (combine_integrals s T)) (poly_q_is g₁ r₁ g r) (base_three_property_automorphism_valuation_transfer g₁ r₁ g r ∘ₗ LinearMap.inr ℂ _ _)
    (fun x y h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) (idempotent_trace_decomposition 𝔨 T) (le_antisymm (fun X ⟨x1, c0_prime_bound⟩ => by
      obtain ⟨⟨u, v⟩, rfl⟩ := d x1
      obtain rfl : u = 0 := (submatrix_projection_left_inverse u v).symm.trans c0_prime_bound
      exact ⟨v, (unit_shift_lemma v).2 x1, rfl⟩) (by
      rintro _ ⟨v, boolean_component_weight, rfl⟩
      exact ⟨(unit_shift_lemma v).1 boolean_component_weight, submatrix_projection_left_inverse 0 v⟩))
  rw [c] at this
  exact this

end theta_series_lie_algebra.lie_ideal_dimension_bounds
