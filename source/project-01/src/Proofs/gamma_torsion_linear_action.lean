import Proofs.matrix_block_identity
import Proofs.polarization_lattice_membership
import Proofs.finite_set_fixes_point
import Proofs.galois_frame_torsion
import Proofs.bilinear_form_lifts

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K M : field_structure_def} {A B C : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A}

variable (ε A) in
def lie_algebra_slice_axioms_bundle (γ : stabilizer_of_intermediate_field K) : Prop := (∀ P : axiom_bundle.main_structure_unitary_approximation_setup A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def gamma_linear_action_condition (γ : stabilizer_of_intermediate_field K) : Prop := ∃ F, structure_differentiable_at_zero X.Ω 1 F ∧ (∀ l, π l = 0 → sqrt_eight_lambda_eta 1 (replace_form (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (replace_form (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (cross_term_matrix a b)) = ε (cross_term_matrix (U a) (U b))

open CategoryTheory in
theorem abelian_module_periodicity_structure.project_family_to_universe [NumberField K] (h : abelian_module_periodicity_structure A X π) {γ : stabilizer_of_intermediate_field K} (f : lie_algebra_slice_axioms_bundle A ε γ) : gamma_linear_action_condition X π γ := by
  obtain ⟨j, t, hπ⟩ := h.and_of_pred
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := axiom_bundle.valuation_ring_structure.map A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl
  replace hπ : ∀ a, io (π a) = j (replace_form a) := hπ
  have inj : Function.Injective io := axiom_bundle.map_injective_for_fields A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : low_rank_decomposition_circuit_complexity_encoding_3 A e} (q : n • y = 0) : ∃ P, io P = y :=
    axiom_bundle.torsion_element_lifts_kz_exponential_property (axiom_bundle.conclusion_implies_final summand_weight) rfl z q
  have fx (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ (low_rank_decomposition_circuit_complexity_encoding_3 A e) :=
    { toFun σ := (conjugate_clm A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => axiom_bundle.valuation_ring_structure.ext (by
        change axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (RingHom.id ℂ) ≫ P.additive_spec_hom_left_component = _
        simp [axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification])
      map_mul' σ τ := LinearMap.ext fun P => axiom_bundle.valuation_ring_structure.ext (by
        change axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.additive_spec_hom_left_component =
          axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (τ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component
        simp [axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification]) }
  have gl_integral_lift (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) (ν : stabilizer_of_intermediate_field K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := axiom_bundle.valuation_ring_structure.ext (by
    change axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification e ≫ _ =
      axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification e ≫ axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (ν.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ _
    rw [← Category.assoc, ← Category.assoc, axiom_bundle.zero_sum_existence.spectrum_map_comp, axiom_bundle.zero_sum_existence.spectrum_map_comp]
    congr 2
    exact RingHom.ext q)
  have ga : J.galois_module_structure_galois_lattice_decomposition X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.mvpoly_eq_sum_monomials_from_support _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := axiom_bundle.finite_set_fixes_point_proof P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := ring_aut_extends_to_group_action e (fx σ)
      rw [gl_integral_lift σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.height_bound_from_valuations (fx σ)⟩
  obtain ⟨σ, hσ⟩ := field_aut_extension_to_complex e γ.1
  have G_composition : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := number_field_kernel_relation ga ⟨σ, J.galois_orbit_integer_forms.projection_fixes_span G_composition⟩ (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, gl_integral_lift _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.ex_mem_degree_sum.ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := J.galois_orbit_integer_forms.conj ga G_composition
  obtain rfl := J.galois_orbit_integer_forms.compatible_form_unique ga G_composition (J.galois_orbit_integer_forms.integer_form_implies_compatible G_composition a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N theta_nonvanishing_bound => ?_⟩
  · rw [norm_homogeneous_on_lattice, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • replace_form a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← norm_homogeneous_on_lattice, ← hπ, ha, map_zero]
  have sum_type_cardinality_bound : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := real_linear_map_descends_to_rational (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (sum_type_cardinality_bound _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, replace_form (((m : ℚ)⁻¹ • U₁) a) = U (replace_form a) := fun a => by
    rw [LinearMap.smul_apply, map_smul_matrix_quadratic_forms_3, v₁, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.ex_mem_degree_sum.sg.nonzero_complex_exponential_fundamentals
    (X.ex_mem_degree_sum.sg.c_prime_is_valid.continuous_2.ext_on rational_points_dense_complex_exponential_fundamentals continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation hx
      exact (X.ex_mem_degree_sum.coefficient_true_branch a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (replace_form a) (sum_type_cardinality_bound _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← norm_homogeneous_on_lattice, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (gl_integral_lift _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.ex_mem_degree_sum.coefficient_true_branch, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [polarization_lattice_span.pointwise_subset_of_family_eq, LinearMap.mk₂_apply] at this
    simp only [map_smul, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry] at this
    rw [← hσ, X.ex_mem_degree_sum.ex, X.ex_mem_degree_sum.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← symmetric_form_preserved_under_map,
      ← symmetric_form_preserved_under_map, v, v]
    convert this using 3 <;> push_cast <;> ring

end lattice_reindexing_linear_maps.finite_cover_structure

end
