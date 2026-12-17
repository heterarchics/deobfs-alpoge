import Proofs.matrix_block_identity
import Proofs.polarization_lattice_membership
import Proofs.finite_set_fixes_point
import Proofs.galois_frame_torsion
import Proofs.bilinear_form_lifts

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M : intermediate_field_Q_galois_stabilizer_arithmetic} {A B C : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A}

variable (ε A) in
def is_fourier_type (γ : stabilizer_of_intermediate_field K) : Prop := (∀ P : kz_exponential_property.main_structure_unitary_approximation_setup A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def gamma_linear_action_condition (γ : stabilizer_of_intermediate_field K) : Prop := ∃ F, structure_differentiable_at_zero X.Ω 1 F ∧ (∀ l, π l = 0 → alg_ev_map 1 (replace_form (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (replace_form (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (alternating_dot_product a b)) = ε (alternating_dot_product (U a) (U b))

open CategoryTheory in
theorem abelian_module_periodicity_structure.torsion_implies_linear_action [NumberField K] (h : abelian_module_periodicity_structure A X π) {γ : stabilizer_of_intermediate_field K} (f : is_fourier_type A ε γ) : gamma_linear_action_condition X π γ := by
  obtain ⟨j, t, hπ⟩ := h.cone_eval_polynomial_analytic
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := kz_exponential_property.tree_truncation_data.map A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl
  replace hπ : ∀ a, io (π a) = j (replace_form a) := hπ
  have inj : Function.Injective io := kz_exponential_property.map_injective_for_fields A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : low_rank_decomposition_circuit_complexity_encoding_3 A e} (q : n • y = 0) : ∃ P, io P = y :=
    kz_exponential_property.torsion_element_lifts_kz_exponential_property (kz_exponential_property.conclusion_implies_final summand_weight) rfl z q
  have fx (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ (low_rank_decomposition_circuit_complexity_encoding_3 A e) :=
    { toFun σ := (tau_power_action A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => kz_exponential_property.tree_truncation_data.ext (by
        change kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id ℂ) ≫ P.additive_spec_hom_left_component = _
        simp [kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec])
      map_mul' σ τ := LinearMap.ext fun P => kz_exponential_property.tree_truncation_data.ext (by
        change kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.additive_spec_hom_left_component =
          kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ.1 : ℂ →+* ℂ) ≫ kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (τ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component
        simp [kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec]) }
  have product_gaussian_measure (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K)) (ν : stabilizer_of_intermediate_field K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := kz_exponential_property.tree_truncation_data.ext (by
    change kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (σ.1 : ℂ →+* ℂ) ≫ kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec e ≫ _ =
      kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec e ≫ kz_exponential_property.spec_map_of_ring_hom_galois_stabilizer_spec (ν.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ _
    rw [← Category.assoc, ← Category.assoc, kz_exponential_property.spectrum_map_composition.spec_preserves_composition, kz_exponential_property.spectrum_map_composition.spec_preserves_composition]
    congr 2
    exact RingHom.ext q)
  have ga : J.galois_module_structure_galois_lattice_decomposition X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective_cover _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := kz_exponential_property.finite_set_fixes_point_proof P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := ring_aut_extends_to_group_action e (fx σ)
      rw [product_gaussian_measure σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.automorphism_preserves_structure (fx σ)⟩
  obtain ⟨σ, hσ⟩ := field_aut_extension_to_complex e γ.1
  have teichmuller_rep_eval : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := number_field_kernel_relation ga ⟨σ, J.galois_orbit_integer_forms.fixes_image_membership teichmuller_rep_eval⟩ (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, product_gaussian_measure _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.half_dim_intersection.ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := J.galois_orbit_integer_forms.conj ga teichmuller_rep_eval
  obtain rfl := J.galois_orbit_integer_forms.compatible_form_unique ga teichmuller_rep_eval (J.galois_orbit_integer_forms.integer_form_implies_compatible teichmuller_rep_eval a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N valuation_bound_submodule => ?_⟩
  · rw [norm_homogeneous_on_lattice, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • replace_form a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← norm_homogeneous_on_lattice, ← hπ, ha, map_zero]
  have q_times_H1_times_exp_le_H1_pi : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := real_linear_map_descends_to_rational (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (q_times_H1_times_exp_le_H1_pi _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, replace_form (((m : ℚ)⁻¹ • U₁) a) = U (replace_form a) := fun a => by
    rw [LinearMap.smul_apply, map_respects_scalar_mult_lattice_reindexing_linear_maps, v₁, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.half_dim_intersection.sg.nonzero_complex_exponential_fundamentals
    (X.half_dim_intersection.sg.gaussians_is_gaussian.continuous_2.ext_on rational_points_dense_complex_exponential_fundamentals continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation hx
      exact (X.half_dim_intersection.sc_nnreal a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (replace_form a) (q_times_H1_times_exp_le_H1_pi _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← norm_homogeneous_on_lattice, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (product_gaussian_measure _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.half_dim_intersection.sc_nnreal, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [polarization_lattice_span.scaled_symmetric_bilinear_form, LinearMap.mk₂_apply] at this
    simp only [map_smul, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry] at this
    rw [← hσ, X.half_dim_intersection.ex, X.half_dim_intersection.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← symmetric_form_preserved_under_map,
      ← symmetric_form_preserved_under_map, v, v]
    convert this using 3 <;> push_cast <;> ring

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
