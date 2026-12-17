import Proofs.factorial_growth_bounds
import Proofs.height_base_case
import Proofs.lattice_projection_symmetry
import Proofs.computability_bounding_function
import Proofs.lattice_factorization_dimension
import Proofs.determinant_bound_embedding

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec ring_automorphism_lifting.K MvPolynomial CategoryTheory AlgebraicGeometry Matrix NumberField

open private star_analytic_gauge_data.lattice_implies_extended_property from Proofs.determinant_bound_embedding in
theorem abelian_variety_multiplicative_structure.existence_of_eisenstein_series {K : field_structure_def} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e g} (F : abelian_variety_multiplicative_structure A e g) {χ}
    (hχ : cyclotomic_character_action χ) : ∃ E k, k ≠ 0 ∧ polarization_condition_matrix_quadratic_forms_2 F.complex E k ∧ ∀ s, modular_polarization_relation (F.law s) (χ s) E E := by
  obtain rfl := F.dim_eq
  have x : axiom_bundle.schematization_data (X := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) F.parameter F.exp := ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩
  obtain ⟨H, pos, int⟩ := group_action_lifting.T.existence_positive_definite_matrix x (axiom_bundle.tangent_space_surjectivity_main_result _ _ _ _ _ _ x)
  have mem (a) : F.exp (F.period.col a) = 0 := (F.kernel _).2 ⟨Pi.single a 1, (mulVec_single_one _ a).symm.trans
    (congrArg _ (funext fun i => by simp [Pi.single_apply]))⟩
  obtain ⟨E, hE⟩ := star_analytic_gauge_data.lattice_implies_extended_property F.period_complex pos fun a b => int _ (mem a) _ (mem b)
  exact (unconditional_trivial_conclusion K A e _ F χ hχ E 0 hE).existence_of_eisenstein_series

theorem shafarevich_conjecture_main_theorem : shafarevich_conjecture_statement := by
  refine ⟨fun g hg => ⟨16 * def_factorial_power_bound g, hg, by omega, dvd_mul_right _ _⟩, fun K _ A e => ?_⟩
  obtain ⟨⟨χ, hχ⟩, h⟩ := motive_character_torsion_finiteness_result K
  obtain ⟨F⟩ := (h A e).1
  obtain ⟨D, k, k₀, hD, inv⟩ := F.existence_of_eisenstein_series hχ
  exact ⟨k, fun N => main_result_155 K A e _ F χ D k N hχ hD k₀ inv⟩

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k N m : ℕ}

private theorem sub_map_map {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {i : K →+* R} {i' : K →+* R'}
    {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''} (w : ψ'.comp ψ = χ) (h : ψ.comp i = i')
    (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : valuation_ring_structure A i) :
    valuation_ring_structure.map A ψ' h' (valuation_ring_structure.map A ψ h P) = valuation_ring_structure.map A χ h'' P := lattice_reindexing_linear_maps.lie_algebra_slice_axioms_bundle.module_map_composition_commutes (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) w h h' h'' P

private theorem map_identity_is_identity (P : valuation_ring_structure A σ) : valuation_ring_structure.map A (RingHom.id ℂ) σ.id_comp P = P := valuation_ring_structure.ext (by
  change spec_map_of_ring_hom_abelian_variety_classification (RingHom.id ℂ) ≫ P.additive_spec_hom_left_component = _
  simp [spec_map_of_ring_hom_abelian_variety_classification])

private theorem abelian_variety_structure_matrix_quadratic_forms.eval_zero_iff_under_scaling (X : abelian_variety_structure_matrix_quadratic_forms A σ g k N m) {τ : ℂ →+* ℂ} {h : τ.comp σ = σ} {x x'}
    (move : valuation_ring_structure.map A τ h (X.exp_linear_map x) = X.exp_linear_map x') {Q : MvPolynomial (Fin m) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    eval (X.form · x') (map τ Q) = 0 ↔ eval (X.form · x) Q = 0 := by
  obtain ⟨κ, infinite_place_coefficient_data, q⟩ := (X.map_eq_exp_iff_form_relation τ h (P := X.exp_linear_map x) (X.variable_inclusion_map_substitution_polynomial_construction x) x').1 move
  rw [q, eval_homogeneous_scalar_mul_gaussian_theta_transformations (hQ.map τ), mul_eq_zero_iff_left (pow_ne_zero n infinite_place_coefficient_data), ← map_eval, map_eq_zero]

open private dense_orbit_preimage_cover from Proofs.abelian_variety_realization in
private theorem abelian_variety_structure_matrix_quadratic_forms.offset_implies_ampleness_private [NumberField K] (X : abelian_variety_structure_matrix_quadratic_forms A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {P : valuation_ring_structure A (RingHom.id K)} (off : non_membership_condition P) : ample_line_bundle P := by
  intro O h_valuation_subring_6
  obtain ⟨a, ha⟩ := X.exp_map_surjective (valuation_ring_structure.map A _ (RingHom.comp_id _) P)
  let c := X.lift_coefficient_tuple
  refine (dense_orbit_preimage_cover ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (u := fun x => (X.exp_linear_map x).hom)
    X.exp_map_surjective X.variable_inclusion_map_substitution_polynomial_construction (z := (· • a)) (fun Q n hQ zero w => by_contra fun ne => ?_) h_valuation_subring_6).imp fun j hj => ?_
  swap
  · rw [map_nsmul, ha, ← map_nsmul] at hj
    exact fun x _ => Subsingleton.elim (spec_map_of_ring_hom_abelian_variety_classification (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) default) x ▸
      hj (Set.mem_univ (default : Spec (.of ℂ)))
  have n₀ : n ≠ 0 := by
    rintro rfl
    have e (x) : eval x Q = eval 0 Q := by simpa using (eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ 0 x).symm
    exact ne ((e _).trans ((e _).symm.trans (zero 0)))
  let S := (fun Q x => eval (X.form · x) Q) '' {Q | Q.IsHomogeneous n ∧ ∀ j : ℕ, eval (X.form · (j • a)) Q = 0}
  have fix (τ : ℂ →+* ℂ) (h) : valuation_ring_structure.map A τ h (X.exp_linear_map a) = X.exp_linear_map a := by
    rw [ha]
    exact sub_map_map h _ _ _ P
  have key {τ : ℂ →+* ℂ} {h x x'} (move : valuation_ring_structure.map A τ h (X.exp_linear_map x) = X.exp_linear_map x') (z : ∀ F ∈ S, F x' = 0) :
      ∀ F ∈ S, F x = 0 := by
    rintro _ ⟨G, ⟨hG, G₀⟩, rfl⟩
    exact (X.eval_zero_iff_under_scaling move hG).1 (z _ ⟨_, ⟨hG.map τ, fun j => (X.eval_zero_iff_under_scaling (h := h)
      (by rw [map_nsmul, map_nsmul, fix]) hG).2 (G₀ j)⟩, rfl⟩)
  have k₀ := X.ne_zero
  have morphism_evaluation_at_points (x) : X.exp_linear_map x ∈ X.exp_linear_map '' {x | ∀ F ∈ S, F x = 0} ↔ ∀ F ∈ S, F x = 0 :=
    ⟨fun ⟨_, z, q⟩ => key ((map_identity_is_identity _).trans q.symm) z, fun z => ⟨x, z, rfl⟩⟩
  obtain ⟨p, δ, hp, p₁, δ₀, bounded_degree_polynomial_representation_height_integrality_etal, ⟨x, hx⟩, E_element_sum_zero⟩ := main_existence_with_symmetry X.symm_implies (even_two_mul k)
    (by positivity) (S := S) (q := n * N ^ 2) (by
      rintro _ ⟨G, hG, rfl⟩
      exact periodic_eigenform_structure.homogeneous_poly_eval X.modular_form_even_weight hG.1) (by positivity) ⟨_, ⟨Q, ⟨hQ, zero⟩, rfl⟩, Function.ne_iff.2 ⟨w, ne⟩⟩
    (a := a) (by
      rintro _ ⟨G, hG, rfl⟩
      exact hG.2) X.exp_map_surjective (fun l => by
      rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, X.exp_map_kills_scaled_vector, smul_zero]) morphism_evaluation_at_points
  obtain ⟨B, φ, sub, lt, mem⟩ := X.dimension_drop_under_linear_map N₀ hN hp p₁ δ₀ bounded_degree_polynomial_representation_height_integrality_etal fun τ h => by
    have h' : (τ.symm : ℂ →+* ℂ).comp _ = _ := RingHom.ext fun z => τ.symm_apply_eq.2 (RingHom.congr_fun h z).symm
    have left (y) := (sub_map_map (A := A) τ.symm_comp h h' _ y).trans (map_identity_is_identity y)
    refine E_element_sum_zero ((valuation_ring_structure.map A _ h).toAddEquiv (valuation_ring_structure.map A _ h') (AddMonoidHom.ext left) (AddMonoidHom.ext fun y =>
      (sub_map_map τ.comp_symm h' h _ y).trans (map_identity_is_identity y))) (fix _ h) fun y => ?_
    obtain ⟨y, rfl⟩ := X.exp_map_surjective y
    obtain ⟨y', q⟩ := X.exp_map_surjective (valuation_ring_structure.map A _ h (X.exp_linear_map y))
    rw [AddMonoidHom.toAddEquiv_apply, ← q, morphism_evaluation_at_points, morphism_evaluation_at_points]
    exact ⟨key q.symm, key ((congrArg (valuation_ring_structure.map A _ h') q).trans (left _))⟩
  exact off B φ δ sub (lt.trans_eq X.dim_eq.symm) δ₀ (mem _ x (by rw [sub_map_map rfl _ _ (RingHom.comp_id _), map_nsmul, ← ha, hx]))

theorem main_theorem_second_result : main_conjecture_statement_matrix_quadratic_forms_5 := by
  intro K _ A P
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)
  refine ⟨fun off => ?_, fun simple infinite B φ n sub lt n₀ ⟨Q, hQ⟩ => ?_⟩
  · obtain ⟨k, h⟩ := shafarevich_conjecture_main_theorem.2 K A e
    obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
    exact X.offset_implies_ampleness_private (by decide) (by decide) off
  obtain ⟨U, t, u, hu⟩ := existence_of_structured_decomposition_matrix_quadratic_forms B (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  have : IsEmpty (Fin (dim B)) := simple B φ sub lt ▸ inferInstance
  obtain rfl : Q = 0 := axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector B) e rfl (hu.surj.subsingleton.elim _ _)
  exact infinite (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n₀.bot_lt, axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A)
    (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) rfl (hQ.symm.trans ((map_zero φ).trans (map_zero _).symm))⟩)

open factorial_growth_bounds_and_computability in
theorem existence_of_special_point_matrix_quadratic_forms {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : elimination_height_bounds.determinant_height_bound_statement e C) {b n : ℕ} [NumberField K]
    (deg : Module.finrank ℚ K ≤ min b n) (field_sum_sq_bound : (discr K).natAbs ≤ n) (good : bounded_rank_property b n A) (i : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ)
    (N₀ : N ≠ 0) (hN : 16 ∣ N) : ∃ m, Nonempty (abelian_variety_structure_matrix_quadratic_forms A (i.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) (dim A)
      (aux_func_bS_composition b (bounding_function_b_n_E b n (composed_bound_function_matrix_quadratic_forms e C b))).factorial N m) := by
  obtain ⟨⟨χ, hχ⟩, frames⟩ := motive_character_torsion_finiteness_result K
  obtain ⟨F⟩ := (frames A i).1
  obtain ⟨E, hE, inv⟩ := (main_theorem_10 e C h b n _ le_rfl).character_polynomial_existence K A i _ F (le_min_iff.1 deg).1 good.1
    ⟨(le_min_iff.1 deg).2, field_sum_sq_bound⟩ good.2 χ hχ
  exact main_result_155 K A i _ F χ E _ N hχ hE (Nat.factorial_ne_zero _) inv N₀ hN

end matrix_quadratic_forms_2
