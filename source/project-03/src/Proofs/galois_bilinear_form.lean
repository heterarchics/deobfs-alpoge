import Proofs.empty_2

namespace matrix_quadratic_forms

open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T vanishing_ideal_cone_geometry ring_automorphism_lifting.K sigma_decomposition_and_lattice sigma_decomposition_and_lattice.J sigma_decomposition_and_lattice.J.galois_orbit_integer_forms lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion
open polarization_lattice_span (prod_basis_fun_def generator_in_span_polarization_lattice_span scaled_symmetric_bilinear_form)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}

private theorem existence_positive_semidefinite_hermitian {A : Type} [AddCommGroup A] {j : V (Fin g) →+ A} {σ : RingAut ℂ}
    {φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ A} (h : galois_module_structure_galois_lattice_decomposition Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
      (∀ a b, B a b = (hermitian_form_bilinear H (affine_transform Ω a) (affine_transform Ω b)).im) ∧ galois_orbit_integer_forms.Int j B ∧ well_typed_assignment j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.lift_equiv_from_images
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : is_lattice Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := c_function_identities.mem_implies_exists_l (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (energy_vector l) = 0 ↔ ‖P.symm (P (energy_vector l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (prod_basis_fun_def g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (prod_basis_fun_def g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (generator_in_span_polarization_lattice_span i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, fixes_image_membership hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have extended_model {z a} : (z, a) ∈ G ↔ φ ⟨σ, fixes_image_membership hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : analytic_group_data Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (orbit_surjectivity_galois_orbit_integer_forms h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (orbit_surjectivity_galois_orbit_integer_forms h hσ a).1.elim fun a' k => ⟨P a', extended_model.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [extended_model, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [extended_model, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.gaussians_is_gaussian ⟨σ, fixes_image_membership hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, fin_measurable, -, pm_identity, ev_negation_identity⟩ := cg.product_upper_set
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (hermitian_form_bilinear H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitian_form_bilinear, mulVec_add]) (fun _ _ _ => by simp [hermitian_form_bilinear, mulVec_smul])
    (fun _ _ _ => by simp [hermitian_form_bilinear]) fun _ _ _ => by simp [hermitian_form_bilinear]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := pm_identity 0 0 G.zero_mem
    exact (teichmuller_lift_degree_bound h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : galois_orbit_integer_forms.Int j A := fun a ha b hb => (theta_function_transformation_theta_function_analytic_lattice.to_nat_primrec fin_measurable lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, (theta_function_transformation_theta_function_analytic_lattice.to_nat_primrec fin_measurable lt t0).1, fun a b => hP ▸ rfl, int, integer_form_implies_compatible hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := ev_negation_identity n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨fixes_image_membership hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

def galois_compatibility_condition_matrix_quadratic_forms {A : proper_integral_group_object_galois_stabilizer_arithmetic K} (j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e) (γ : stabilizer_of_intermediate_field K) (σ : RingAut ℂ)
    (B : V (Fin g) → V (Fin g) → ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : kz_exponential_property.main_structure_unitary_approximation_setup A) a b a' b', n ≠ 0 → n • P = 0 → n • Q = 0 → kz_exponential_property.tree_truncation_data.map A e rfl P = j a →
    kz_exponential_property.tree_truncation_data.map A e rfl Q = j b → kz_exponential_property.tree_truncation_data.map A e rfl (γ • P) = j a' → kz_exponential_property.tree_truncation_data.map A e rfl (γ • Q) = j b' →
      σ (ex (16 * sym a b) ^ (2 * n)) = ex (B a' b') ^ (2 * n)

open CategoryTheory in
theorem galois_equivariance_of_bilinear_form [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e} (t : periodicity_data_structure A Ω j) (γ : stabilizer_of_intermediate_field K) :
    ∃ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) ∧
      (∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))), H.PosSemidef ∧
        (∀ a b, B a b = (hermitian_form_bilinear H (affine_transform Ω a) (affine_transform Ω b)).im) ∧ galois_orbit_integer_forms.Int j B ∧ galois_compatibility_condition_matrix_quadratic_forms j γ σ fun a b => B a b) ∧
      ((∀ P : kz_exponential_property.main_structure_unitary_approximation_setup A, 8 • P = 0 → γ • P = P) → σ Complex.I = Complex.I →
        galois_compatibility_condition_matrix_quadratic_forms j γ σ fun a b => 16 * sym a b) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := kz_exponential_property.tree_truncation_data.map A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl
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
  have ga : J.galois_module_structure_galois_lattice_decomposition Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective_cover _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := kz_exponential_property.finite_set_fixes_point_proof P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := ring_aut_extends_to_group_action e (fx σ)
      rw [product_gaussian_measure σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.automorphism_preserves_structure (fx σ)⟩
  obtain ⟨σ, hσ⟩ := field_aut_extension_to_complex e γ.1
  have teichmuller_rep_eval : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have key {B} (h : well_typed_assignment j φ B σ) : galois_compatibility_condition_matrix_quadratic_forms j γ σ fun a b => B a b :=
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨galois_orbit_integer_forms.fixes_image_membership teichmuller_rep_eval, by rw [← ha, ← ha']; exact product_gaussian_measure _ γ hσ P⟩ ⟨galois_orbit_integer_forms.fixes_image_membership teichmuller_rep_eval, by rw [← hb, ← hb']; exact product_gaussian_measure _ γ hσ Q⟩
  obtain ⟨H, B, h₁, h₂, h₃, h₄⟩ := existence_positive_semidefinite_hermitian ga teichmuller_rep_eval
  refine ⟨σ, hσ, ⟨H, B, h₁, h₂, h₃, key h₄⟩, fun f i => key (number_field_kernel_relation ga ⟨σ, galois_orbit_integer_forms.fixes_image_membership teichmuller_rep_eval⟩ (fun a ha => ?_) i)⟩
  rw [map_nsmul] at ha
  obtain ⟨P, hP⟩ := alg (by decide) ha
  rw [← hP, product_gaussian_measure _ γ hσ, f P (inj (by rw [map_nsmul, hP, ha, map_zero]))]

end matrix_quadratic_forms
