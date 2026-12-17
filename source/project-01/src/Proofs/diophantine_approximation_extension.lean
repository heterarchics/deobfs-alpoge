import Proofs.diophantine_approximation_conjecture
import Proofs.theta_identity_expansion
import Proofs.uniform_height_bounds_3
import Proofs.polynomial_vanishing_density
import Proofs.modular_symbol_congruence

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T vanishing_ideal_cone_geometry lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure discriminant_bound_number_field Matrix Module CategoryTheory

variable {K : field_structure_def} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e}

theorem existence_of_number_field_with_galois_invariance (t : periodicity_data_structure A Ω j) (principal : ∀ l, j (lattice_span l) = 0) (N₀ : N ≠ 0) (z_sub_x_ne_zero : 8 ∣ N) :
    ∃ (L : field_structure_def) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ ((4 * N ^ 2) ^ (2 * g)).factorial * finrank ℚ K * 16 ∧
      ∀ (τ : RingAut ℂ) a, (∀ x : L, τ (e x) = e x) → spec_map_of_ring_hom_abelian_variety_classification (τ : ℂ →+* ℂ) ≫ (j a).additive_spec_hom_left_component = (j a).additive_spec_hom_left_component → ∀ b c,
        τ (discrete_gaussian_lattice N Ω (affine_transform Ω a) c / discrete_gaussian_lattice N Ω (affine_transform Ω a) b) = discrete_gaussian_lattice N Ω (affine_transform Ω a) c / discrete_gaussian_lattice N Ω (affine_transform Ω a) b := by
  have n₀ : 4 * N ^ 2 ≠ 0 := by positivity
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight A n₀
  obtain ⟨M, _, le, deg, fix⟩ := torsion_extension_criterion (DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup A)) fin
    (t.dim ▸ (vanishing_ideal_cone_geometry.summand_weight _ A _ n₀).2.le) (lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin)
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  have root : e (ε (1 / 8)) = ex (1 / 8) := by simpa using hε (1 / 8)
  obtain ⟨L, _, le', mem, truncation_totalDegree_bound, -⟩ := root_of_unity_extension (K := M) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by
      rw [map_pow, root, map_one, ← zpow_natCast, ← ex_mul_pow]
      exact (congrArg ex (by norm_num)).trans (complex_exp_two_mul_integer 1)))
  refine ⟨L, ‹_›, le.trans le', truncation_totalDegree_bound.trans (Nat.mul_le_mul_right _ deg), fun τ a hτ q b c => ?_⟩
  have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ ⟨z, le' (le m)⟩
  obtain ⟨γ, hγ⟩ := ring_aut_extends_to_group_action e hσ
  obtain ⟨d, hd⟩ := (main_congruence_result_matrix_quadratic_forms (hσ := hσ) t principal N₀ z_sub_x_ne_zero (root ▸ hτ ⟨_, mem⟩) fun Q o => by
    obtain ⟨Q, rfl⟩ := torsion_element_lifts_kz_exponential_property (conclusion_implies_final vanishing_ideal_cone_geometry.summand_weight) rfl n₀ o
    exact ((lie_algebra_slice_axioms_bundle.module_map_composition_commutes rfl _ _ (ring_aut_fixes_composite_map hσ) Q).trans (lie_algebra_slice_axioms_bundle.module_map_composition_commutes (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
      (congrArg _ (show γ • Q = Q from (fix γ).1 (fun z m => e.injective ((hγ z).symm.trans (hτ ⟨z, le' m⟩))) Q
        (map_injective_for_fields A e rfl (((valuation_ring_structure.map A e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))).2 a a
    (axiom_bundle.valuation_ring_structure.ext q)
  have d₀ : d ≠ 0 := fun o => (module_property_of_basis_function t.sg (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) N₀).2
    (affine_transform Ω a) (funext fun c => by simpa [o] using congrFun hd c)
  rw [map_div₀, congrFun hd, congrFun hd]
  exact mul_div_mul_left _ _ d₀

theorem height_bound_with_discriminant_condition.degree_bound_extension_to_larger_dimension {d c D : ℕ} (hc : height_bound_with_discriminant_condition g N D c fun _ => True) (N₀ : N ≠ 0) (z_sub_x_ne_zero : 8 ∣ N)
    (hD : ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16 = D) : diophantine_approximation_property_matrix_quadratic_forms g N d (c + D) := by
  intro K _ A σ U t u Ω T P a hK dim x s T₀ ker ha dense
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).comp_algebraMap⟩
  replace x : schematization_data (X := embed_real_vector A) t u := ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨R, hR⟩ := s.lift_equiv_from_images
  let j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 (embed_real_vector A) e := (u.comp T.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (T *ᵥ affine_transform Ω a) := by rw [← hR]; rfl
  have principal (l) : j (lattice_span l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, matrix_column_identity_galois_lattice_torsion Ω (Sum.elim l.1 l.2)⟩)
  obtain ⟨L, _, le, deg, fix⟩ := existence_of_number_field_with_galois_invariance (A := embed_real_vector A) (j := j) ⟨dim, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← matrix_column_identity_galois_lattice_torsion, ← hR] at q
    exact mem_lattice_iff_exists_index.2 ⟨_, R.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_exists_index.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, T, x, T₀, hj⟩ principal N₀ z_sub_x_ne_zero
  replace deg : finrank ℚ L ≤ D := deg.trans (hD ▸ by gcongr)
  have E := module_property_of_basis_function s (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) N₀
  have mor (n : ℕ) : (j (n • a)).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ≫ (n • P).additive_spec_hom_left_component := by
    rw [map_nsmul, hj]
    exact congrArg galois_stabilizer_spec.valuation_ring_structure.additive_spec_hom_left_component ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  have value (b) : ∃ κ : ℂ, κ ≠ 0 ∧ evaluation_2 N Ω (N • b) = κ • discrete_gaussian_lattice N Ω (affine_transform Ω b) := ⟨_, approximation_hypotheses_valuation_definitions.exp_complex_nonzero _, by
    rw [← s.gaussian_power_formula, ← Nat.cast_smul_eq_nsmul ℝ]
    exact funext fun c => theta_shift_identity_matrix_quadratic_forms_2 s _ c⟩
  have rep (n : ℕ) : ∃ y, residue_pair_def (e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)) y (evaluation_2 N Ω (n • N • a)) := by
    obtain ⟨κ, infinite_place_coefficient_data, q⟩ := value (n • a)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (E.2 (affine_transform Ω (n • a)))
    choose _ y hy using fun c => ring_automorphism_lifting.K.fixed_point_in_subfield 1 (e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)).fieldRange fun τ hτ =>
      fix τ (n • a) (fun x => hτ _ ⟨x, rfl⟩) (by
        rw [mor, ← Category.assoc, zero_sum_existence.spectrum_map_comp, ring_aut_fixes_composite_map fun z m => hτ _ ⟨⟨z, le m⟩, rfl⟩]) b c
    refine ⟨y, _, mul_ne_zero infinite_place_coefficient_data hb, (congrArg _ (smul_comm ..)).trans (q.trans (funext fun c => ?_))⟩
    rw [Pi.smul_apply, Pi.smul_apply, Function.comp_apply, hy, one_pow, pow_one, smul_eq_mul, smul_eq_mul, mul_assoc,
      mul_div_cancel₀ _ hb]
  choose y hy using rep
  let W := (T.toLinearEquiv' (T.invertibleOfIsUnitDet T₀.isUnit)).toContinuousLinearEquiv
  let o : diophantine_approximation_data_matrix_quadratic_forms g N L := ⟨Ω, N • a, _, y, s, hy, fun Q n hQ zero b => by
    obtain ⟨κ, -, q⟩ := value ((N : ℝ)⁻¹ • b)
    rw [← scalar_cancel_natural N₀ b, q, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ, ← W.symm_apply_apply (affine_transform Ω _)]
    refine mul_eq_zero_of_right _ (homogeneous_polynomial_vanishing_spread (A := embed_real_vector A) (P := fun n : ℕ => (n • P :)) x
      (e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)) (E.1.comp W.symm.differentiable) (fun z => E.2 _) (fun τ z p q => ?_) dense
      (z := fun n => W (affine_transform Ω (n • a))) (fun n => (congrArg valuation_ring_structure.additive_spec_hom_left_component (hj _)).symm.trans (mor n)) hQ (fun n => ?_) _)
    · obtain ⟨z, rfl⟩ := W.surjective z
      obtain ⟨z, rfl⟩ := hR ▸ R.surjective z
      rw [Function.comp_apply, W.symm_apply_apply]
      exact fix τ z p (hj z ▸ q)
    · obtain ⟨κ, infinite_place_coefficient_data, q⟩ := value (n • a)
      have := zero n
      rw [smul_comm, q, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ] at this
      rw [Function.comp_apply, W.symm_apply_apply]
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ infinite_place_coefficient_data)⟩
  exact ⟨L, ‹_›, o, le_add_left deg, rfl, rfl, o.number_field_element_exists N₀ (.trans (by decide) z_sub_x_ne_zero), fun η k =>
    (hc L o η deg trivial k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) k.nonneg_s)⟩

theorem diophantine_approximation_main_matrix_quadratic_forms_3 : main_conjecture_matrix_quadratic_forms := fun gauss_norm g N _ g₀ hN z_sub_x_ne_zero =>
  ((trivial_implication_for_height_bound g N _ g₀ hN (.trans (by decide) z_sub_x_ne_zero)).1 gauss_norm).elim fun _ hc =>
    ⟨_, hc.degree_bound_extension_to_larger_dimension (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hN).ne' z_sub_x_ne_zero rfl⟩

end matrix_quadratic_forms_2
