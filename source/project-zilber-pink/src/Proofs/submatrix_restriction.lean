import Proofs.lie_complexification
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def bounded_of_succ {R : Type} [CommRing R] (f : Fin g₀ → Fin g) : matrix_over g R →ₗ[R] matrix_over g₀ R where
  toFun A := A.submatrix (Sum.map f f) (Sum.map f f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem submatrix_as_conjugation {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : matrix_over g R) : bounded_of_succ f A = (core_morphism_map R f)ᵀ * A * core_morphism_map R f := by
  rw [vandermonde_mul_submatrix, transpose_vandermonde_submatrix]; rfl
theorem restriction_of_up_is_identity {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f) (A : matrix_over g₀ R) :
    bounded_of_succ f (up f A) = A := (submatrix_as_conjugation _ _).trans (rank_condition_from_galois_data hf A)
theorem restriction_commutes_with_construction {R : Type} [Field R] (f : Fin g₀ → Fin g) (c : R) (a : matrix_over g R) (v : theta_series_lie_algebra.is_product_function g r R) (S : neighborhood_structure r R) :
    bounded_of_succ (ih r f) (submodule_of_sub c a v S) = submodule_of_sub c (bounded_of_succ f a) ((core_morphism_map R f)ᵀ * v) S := by
  have e : ∀ x, Sum.map (ih r f) (ih r f) (g_inverse_lipschitz g₀ r x) = g_inverse_lipschitz g r (Sum.map (Sum.map f f) id x) := by
    rintro ((x | x) | x | x) <;> simp [g_inverse_lipschitz, ih]
  have w : ((core_morphism_map R f)ᵀ * v)ᵀ * J (Fin g₀) R = (vᵀ * J (Fin g) R).submatrix id (Sum.map f f) := by
    rw [← vandermonde_mul_submatrix, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, vandermonde_commutes_with_J]
  ext x y
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g₀ r).surjective x
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g₀ r).surjective y
  change submodule_of_sub c a v S _ _ = _
  rw [e, e, submodule_of_sub, submodule_of_sub, fromBlocks_decomp, fromBlocks_decomp, w, transpose_vandermonde_submatrix]
  rcases x with x | x | x <;> rcases y with y | y | y <;> rfl
theorem restriction_disjoint_lifts_vanish {R : Type} [Field R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (c : R)
    (a : matrix_over g₁ R) (v : theta_series_lie_algebra.is_product_function g₁ r R) (S : neighborhood_structure r R) : bounded_of_succ (ih r f) (up (ih r h) (submodule_of_sub c a v S)) = submodule_of_sub c 0 0 S := by
  rw [up_induction_compat, restriction_commutes_with_construction, submatrix_as_conjugation, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, vandermonde_transpose_mul_disjoint_eq_zero d]
  simp
theorem toC_commutes_with_index_map (f : Fin g₀ → Fin g) (A : matrix_over g ℚ) : bounded_of_succ f (theta_series_lie_algebra.toC A) = theta_series_lie_algebra.toC (bounded_of_succ f A) := rfl
theorem commutes_with_linear_map (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : matrix_over g ℂ) (v : theta_series_lie_algebra.is_product_function g r ℂ) (S : neighborhood_structure r ℂ) :
    (submodule_of_sub c a v S).map l = submodule_of_sub (l c) (a.map l) (v.map l) (S.map l) := map_ring_hom_special_eigenspace_transform_2 c a v S l.toAddMonoidHom
theorem toC_rational (c : ℚ) (a : matrix_over g ℚ) (v : theta_series_lie_algebra.is_product_function g r ℚ) (S : neighborhood_structure r ℚ) :
    theta_series_lie_algebra.toC (submodule_of_sub c a v S) = submodule_of_sub (c : ℂ) (matrix_map_K_to_C ℂ a) (matrix_map_K_to_C ℂ v) (matrix_map_K_to_C ℂ S) := map_ring_hom_special_eigenspace_transform_2 c a v S (Rat.castHom ℂ).toAddMonoidHom
theorem symm_from_span_membership {K : Type} [Field K] [CharZero K] {𝔲 : Sub r} (h : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {S : neighborhood_structure r K} (x : S ∈ extend_scalars_submodule_theta_series_lie_algebra K 𝔲) : S.IsSymm := by
  induction x using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (h A hA).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem monotone_bounded_integer_lifts_and_rational_submodules {K m n : Type} [Field K] {U V : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ V) : extend_scalars_submodule_theta_series_lie_algebra K U ≤ extend_scalars_submodule_theta_series_lie_algebra K V :=
  Submodule.span_mono (Set.image_mono h)
theorem small_nats_distinct_mod_p (a : Fin g₀) (b : Fin g₁) : Fin.castAdd g₁ a ≠ Fin.natAdd g₀ b := fun e => by
  have := congrArg Fin.val e
  have := a.2
  simp at *; omega
theorem castAdd_comp_ne_ih {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (a : Fin g₀) (b : Fin (g₁ + r)) :
    (Fin.castAdd r ∘ f) a ≠ ih r h b := by
  induction b using Fin.addCases
  · simpa [ih] using d _ _
  · simpa [ih] using small_nats_distinct_mod_p _ _

section
variable (E : Ext)
include E
theorem isunit_equiv_mod_p {𝔲 : Sub r} {A : matrix_over (g + r) ℚ} : A ∈ pair_well_formed g 𝔲 ↔ ∃ S ∈ 𝔲, A = submodule_of_sub 0 0 0 S := (E.weight_div_mul_left.1 g r).2.2.1 𝔲 A
theorem mem_iff_structure_compatibility_and_submodule_decomposition_3 {𝔲 : Sub r} {Y : matrix_over (g + r) ℂ} : Y ∈ theta_series_lie_algebra.cons_bit (pair_well_formed g 𝔲) ↔ ∃ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, Y = submodule_of_sub 0 0 0 S := by
  refine ⟨fun h => ?_, fun ⟨S, x, e⟩ => lie_complex_extension_criterion.2 fun l => (isunit_equiv_mod_p E).2 ⟨_, mem_extension_iff_map.1 x l, by rw [e, commutes_with_linear_map]; simp⟩⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, a, rfl⟩ := hx
    obtain ⟨S, s, rfl⟩ := (isunit_equiv_mod_p E).1 a
    exact ⟨_, map_mem_extension s, by rw [toC_rational]; simp⟩
  | zero => exact ⟨0, zero_mem _, (mk_zero_x E.weight_div_mul_left.1).symm⟩
  | add x y _ _ a b =>
    obtain ⟨S, s, rfl⟩ := a
    obtain ⟨S', s', rfl⟩ := b
    exact ⟨_, add_mem s s', by simp [tuple_add _ _ _ _ _ _ _ _ E.weight_div_mul_left.1]⟩
  | smul c x _ a =>
    obtain ⟨S, s, rfl⟩ := a
    exact ⟨_, Submodule.smul_mem _ c s, by simp [tuple_smul _ _ _ _ _ E.weight_div_mul_left.1]⟩
theorem shift {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {S : triplet_structure r} (hS : S.IsSymm) : T + corner_pair g S ∈ extended_siegel_domain g r ∧
    delta_i (T + corner_pair g S) = delta_i T ∧ abs_ev (T + corner_pair g S) = abs_ev T ∧ at_5 (T + corner_pair g S) = at_5 T + S ∧
    to_onnf_abbrev (T + corner_pair g S) = to_onnf_abbrev T + submodule_of_sub 0 0 0 ((2 * I) • S) := by
  obtain ⟨m1, -, ad_J_is_idempotent_cubed, galois_division_valuation, -⟩ := E.weight_div_mul_left
  obtain ⟨-, a, -, b⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  obtain ⟨c, d, e, f, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T) _ (a.add hS)
  rw [b]
  refine ⟨c, d, e, f, ?_⟩
  rw [(galois_division_valuation g r _ c).2.2.1, (galois_division_valuation g r T hT).2.2.1, tuple_add _ _ _ _ _ _ _ _ m1, d, e, f]
  simp only [add_zero, smul_add]
  congr 1
  abel
theorem exists_shift_adjusting {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {S : triplet_structure r} (hS : S.IsSymm) :
    ∃ X ∈ extended_siegel_domain g r, to_onnf_abbrev X = to_onnf_abbrev T + submodule_of_sub 0 0 0 S := by
  obtain ⟨a, -, -, -, b⟩ := shift E hT (hS.smul (2 * I)⁻¹)
  exact ⟨_, a, by rw [b, smul_inv_smul₀ (by simp)]⟩
theorem decomposition_of_quadratic_form_identity {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : ∃ v S, S.IsSymm ∧ to_onnf_abbrev T = submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i T))) v S ∧
    to_onnf_abbrev T - I • theta_series_lie_algebra.toC (central_element g r) = submodule_of_sub 0 (real_cast_bound_at_level (cast_to_complex (delta_i T))) v S := by
  obtain ⟨m1, -, ad_J_is_idempotent_cubed, galois_division_valuation, -⟩ := E.weight_div_mul_left
  refine ⟨_, _, ?_, (galois_division_valuation g r T hT).2.2.1, ?_⟩
  · exact (((ad_J_is_idempotent_cubed g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)
  · rw [(galois_division_valuation g r T hT).2.2.1, central_element, toC_rational, tuple_smul _ _ _ _ _ m1, tuple_sub _ _ _ _ _ _ _ _ m1]
    simp
variable {𝔨 : Lie g} {B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} {L : Sub r} (t : principal_element_conditions 𝔨 B L)
include t
theorem mk_iff {ε : Bool} {A : matrix_over (g + r) ℚ} : A ∈ mk ε 𝔨 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = submodule_of_sub c a v S := ((E.weight_div_mul_left.1 g r).2.2.2 ε 𝔨 B L t).1 A
theorem mk_false_characterization {A : matrix_over (g + r) ℚ} : A ∈ mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = submodule_of_sub 0 a v S :=
  (mk_iff E t).trans ⟨fun ⟨_, h, x⟩ => h rfl ▸ x, fun x => ⟨0, fun _ => rfl, x⟩⟩
theorem mk_true_residual_in_complexification {T : triplet_structure (g + r)} (h : theta_series_lie_algebra.good_sequence_properties (mk true 𝔨 B L) T) :
    to_onnf_abbrev T - I • theta_series_lie_algebra.toC (central_element g r) ∈ theta_series_lie_algebra.cons_bit (mk false 𝔨 B L) := lie_complex_extension_criterion.2 fun l => by
  obtain ⟨v, S, -, a, b⟩ := decomposition_of_quadratic_form_identity E h.1
  obtain ⟨c, -, a', x, v', y, S', z, e⟩ := (mk_iff E t).1 (lie_complex_extension_criterion.1 h.2.2 l)
  rw [a, commutes_with_linear_map, tuple_eq_iff _ _ _ _ _ _ _ _ E.weight_div_mul_left.1] at e
  rw [b, commutes_with_linear_map, e.2.1, e.2.2.1, e.2.2.2, map_zero]
  exact (mk_false_characterization E t).2 ⟨_, x, _, y, _, z, rfl⟩
theorem from_disjoint_injective {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b) :
    nilpotent_triple_condition f (pushforward_lie_algebra (ih r h) (mk false 𝔨 B L)) := fun n y => by
  obtain ⟨n, one_le_y_x, rfl⟩ := (mem_lifted_lie_iff_image (ih_preserves_injective hh)).1 y
  clear y
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (mk_false_characterization E t).1 one_le_y_x
  have k : good_data 0 (submodule_of_sub 0 a v S) := by simpa using neg_c_isDiag 0 a v S E.weight_div_mul_left.1 (t.1 a x) (t.2.1 S z)
  have b := ((E.weight_div_mul_left.1 g r).1 ℚ 0 1 0 a 0 v 0 S 0).2.2.2.2 (t.1 a x) height_bounds_and_theta_series_approximation.G.zero_is_central
  rw [negative_shifted_sum_equals_diagonal_omega, mul_sub, sub_mul, k.2, k.p] at b
  refine ⟨up_induction_preserves_isDiag hh k, (mem_lifted_lie_iff_image (ih_preserves_injective hh)).2 ⟨_, (mk_false_characterization E t).2 ⟨0, zero_mem _, v, y, _, L.smul_mem 2 z, rfl⟩, ?_⟩,
    by simp [up, ← Matrix.mul_assoc, vandermonde_transpose_mul_disjoint_eq_zero (castAdd_comp_ne_ih d)],
    by simp [up, Matrix.mul_assoc, vandermonde_transpose_mul_disjoint_eq_zero fun x y => (castAdd_comp_ne_ih d y x).symm]⟩
  rw [up_intertwine (ih_is_good_embedding hh), up_pp_intertwine_right (ih_is_good_embedding hh), ← update_add_decomposition, add_comm (imag_det_def g r ℚ * _)]
  simpa [make_tuple] using congrArg (up (ih r h)) b
theorem injective_map_preserves_membership {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b)
    {n : matrix_over (G + r) ℂ} (y : n ∈ theta_series_lie_algebra.cons_bit (pushforward_lie_algebra (ih r h) (mk false 𝔨 B L))) : bounded_of_succ (ih r f) n ∈ theta_series_lie_algebra.cons_bit (pair_well_formed g₀ L) :=
  linear_map_preserves_complexification_membership (bounded_of_succ (ih r f)) (theta_series_lie_algebra.cons_bit (pair_well_formed g₀ L)) (fun A x => by
    obtain ⟨n, y, rfl⟩ := (mem_lifted_lie_iff_image (ih_preserves_injective hh)).1 x
    obtain ⟨a, -, v, -, S, z, rfl⟩ := (mk_false_characterization E t).1 y
    rw [toC_commutes_with_index_map, restriction_disjoint_lifts_vanish d]
    exact complexification_of_lie_element ((isunit_equiv_mod_p E).2 ⟨S, z, rfl⟩)) y
omit t in
theorem element_in_submodule {N : ℕ} (t : bounded_lie_submodule_condition N 𝔨 B L) : bounded_rational_submodule (mk false 𝔨 B L).toSubmodule N := fun A x0 => by
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (mk_false_characterization E t.1).1 x0
  let φ : (matrix_over g ℚ × theta_series_lie_algebra.is_product_function g r ℚ × neighborhood_structure r ℚ) →ₗ[ℚ] matrix_over (g + r) ℚ := ⟨⟨fun p => submodule_of_sub 0 p.1 p.2.1 p.2.2, fun p q => by
    simp [tuple_add _ _ _ _ _ _ _ _ E.weight_div_mul_left.1]⟩, fun c p => by simp [tuple_smul _ _ _ _ _ E.weight_div_mul_left.1]⟩
  have key : ∀ (a : matrix_over g ℤ) (v : theta_series_lie_algebra.is_product_function g r ℤ) (S : neighborhood_structure r ℤ), (∀ i j, |a i j| ≤ N) → (∀ i j, |v i j| ≤ N) →
      (∀ i j, |S i j| ≤ N) → ∃ C : matrix_over (g + r) ℤ, (∀ i j, |C i j| ≤ N) ∧ C.map (Int.cast : ℤ → ℚ) =
        submodule_of_sub 0 (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := fun a v S ha boolean_component_weight hS => by
    refine ⟨reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
      (fromBlocks 0 S 0 0)), fun x y => ?_, Matrix.ext fun x y => ?_⟩
    all_goals
      obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective x
      obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective y
      simp only [submodule_of_sub, fromBlocks_decomp, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [J, mul_apply, one_apply, ha, boolean_component_weight, hS]
  have e : submodule_of_sub 0 a v S = φ (a, 0, 0) + φ (0, v, 0) + φ (0, 0, S) := by rw [← map_add, ← map_add]; simp [φ]
  rw [e]
  refine add_mem (add_mem (span_membership_via_generators (φ ∘ₗ .inl ℚ _ _) ?_ (t.2.1 x))
    (span_membership_via_generators (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _) ?_ (t.2.2.1 y))) (span_membership_via_generators (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _) ?_ (t.2.2.2 z))
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(mk_false_characterization E t.1).2 ⟨_, x, 0, zero_mem _, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key C 0 0 c (by simp) (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(mk_false_characterization E t.1).2 ⟨0, zero_mem _, _, x, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key 0 C 0 (by simp) c (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(mk_false_characterization E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, _, x, rfl⟩,
      by simpa [φ] using key 0 0 C (by simp) (by simp) c⟩
end

end theta_series_lie_algebra.derivation_eval_structure
