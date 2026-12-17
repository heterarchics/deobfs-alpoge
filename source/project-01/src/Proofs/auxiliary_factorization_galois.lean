import Proofs.periodic_analytic_lift
import Proofs.character_torsion_finiteness
import Proofs.torsion_classification

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

theorem auxiliary_function_factorization_matrix_quadratic_forms_2 (K : field_structure_def) [NumberField K] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g m : ℕ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : theta_structure_matrix_quadratic_forms f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, residue_pair_def e y (f z))
    (E_element_sum_zero : ∀ σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (F : abelian_variety_multiplicative_structure A e g) (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, residue_pair_def e y (f z) → ∃ P, valuation_ring_structure.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : main_structure_unitary_approximation_setup A) y z, valuation_ring_structure.map A e rfl P = F.exp (T z) → (c.lifts_to P.additive_spec_hom_left_component y ↔ residue_pair_def e y (f z))) ∧
        ∀ (P : main_structure_unitary_approximation_setup A) (y : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic) (s : stabilizer_of_intermediate_field K), c.lifts_to P.additive_spec_hom_left_component y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : vanishing_ideal_cone_geometry.complex_analytic_structure e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.existence_with_galois_condition K fun σ hσ => by
    let τ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine existence_of_group_homomorphism_on_quotient tor (E_element_sum_zero τ).2 (fun w => ?_) (E_element_sum_zero τ).1
    obtain ⟨z, a, q⟩ := (E_element_sum_zero τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (vanishing_ideal_cone_geometry.sigma_equiv_scalar_nonzero tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((motive_character_torsion_finiteness_result K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.regular_add_scalar, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.tale_point_data P.additive_spec_hom_left_component y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.holds_commutation_under_algebra_map z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.subset_lemma c (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := vanishing_ideal_cone_geometry.map_injective_on_points B e ((axiom_bundle.valuation_ring_structure.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.tale_point_data (s • P).additive_spec_hom_left_component fun i => s.1 (y i) := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map c (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) k
    refine ⟨fun q i j => ?_, fun q => vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.ext c (P := (s • P).hom) (Q := P.hom) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.smul.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.smul.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero), funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end matrix_quadratic_forms_2
