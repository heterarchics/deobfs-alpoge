module
public import Proofs.directional_derivative

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.prime_ideal_derivations

open MvPolynomial Module Fintype

theorem integral_element_monic_polynomial_prime_ideal_derivations {κ σ K : Type} [Field K] [CharZero K] (z : κ → K) (t : σ → κ)
    (hind : AlgebraicIndependent ℚ (z ∘ t)) (k : κ) (hk : IsIntegral (bounded_integral_presentation.adjoin_range_bounded_integral_presentation (z ∘ t)) (z k)) :
    ∃ G : Polynomial (MvPolynomial σ ℚ), G.Monic ∧
      aeval z ((G.map (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom).eval (X k)) = 0 := by
  obtain ⟨p, pm_intertwining, hp⟩ := hk
  have hmem : ∀ g, aeval (z ∘ t) g ∈ bounded_integral_presentation.adjoin_range_bounded_integral_presentation (z ∘ t) := fun g => by
    rw [bounded_integral_presentation.adjoin_range_bounded_integral_presentation, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨g, rfl⟩
  let product_triple_homomorphism : MvPolynomial σ ℚ →ₐ[ℚ] bounded_integral_presentation.adjoin_range_bounded_integral_presentation (z ∘ t) := (aeval (z ∘ t)).codRestrict _ hmem
  have hsurj : Function.Surjective product_triple_homomorphism := by
    rintro ⟨c, hc⟩
    rw [bounded_integral_presentation.adjoin_range_bounded_integral_presentation, Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨g, rfl⟩ := hc
    exact ⟨g, rfl⟩
  have hinj : Function.Injective product_triple_homomorphism := fun a b h =>
    (algebraicIndependent_iff_injective_aeval.mp hind) (congrArg Subtype.val h)
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective product_triple_homomorphism.toRingHom hsurj p
  refine ⟨G, Polynomial.monic_of_injective hinj pm_intertwining, ?_⟩
  have key : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom.comp
      (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom =
      (algebraMap (bounded_integral_presentation.adjoin_range_bounded_integral_presentation (z ∘ t)) K).comp product_triple_homomorphism.toRingHom := by
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
    rfl
  have h1 := eval_map_ring_hom_commute (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom
    (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom G (X k)
  have h2 : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom (X k) = z k := by simp
  have h3 : ((G.map product_triple_homomorphism.toRingHom).map (algebraMap (bounded_integral_presentation.adjoin_range_bounded_integral_presentation (z ∘ t)) K)).eval (z k) = 0 := by
    rw [Polynomial.eval_map]; exact hp
  rw [key, ← Polynomial.map_map, h2, h3] at h1
  exact h1

theorem aeval_X_equals_map_cast {κ : Type} (p : MvPolynomial κ ℤ) :
    aeval (R := ℤ) (X : κ → MvPolynomial κ ℚ) p = map (Int.castRingHom ℚ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp]

theorem composition_integral_closure_jacobian (hA : prime_ideal_principal_factorization) (hB : submodule_rank_matrix_nonsingular) (hC : prime_has_nonvanishing_derivative) :
    prime_ideal_derivations := by
  intro K κ μ σ _ _ _ _ _ z t rel q f hind hint hclosed existence_of_differentiable_determinant_function hq hle hf hcomap
  classical
  haveI := hq
  set φ : MvPolynomial κ ℚ →+* q.ResidueField := algebraMap _ _ with phi_def
  have hφ : ∀ x, φ x = 0 ↔ x ∈ q := fun x => Ideal.algebraMap_residueField_eq_zero
  haveI : CharZero q.ResidueField := charZero_of_injective_ringHom (φ.comp C).injective
  have h_injective_3 : Function.Injective t := hind.injective.of_comp
  obtain ⟨π, h_pi, hπ⟩ := hA K κ σ z t q f hind hint hclosed hq hle hf hcomap
  obtain ⟨ring_int_embedding, hj0⟩ := hC σ f hf
  set r : μ → κ → q.ResidueField := fun i j => φ (pderiv j (map (Int.castRingHom ℚ) (rel i))) with hr
  let S : Submodule q.ResidueField (κ → q.ResidueField) :=
    { carrier := {v | ∀ i, ∑ j, r i j * v j = 0}
      add_mem' := fun {a b} ha hb i => by
        simp only [Set.mem_setOf_eq] at ha hb
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c a ha i => by
        simp only [Set.mem_setOf_eq] at ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha i, mul_zero] }
  have h_deformation : Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ≤ q := by
    rw [← existence_of_differentiable_determinant_function]; exact hle
  have h_forall_b_y : ∀ v ∈ S, ∀ a ∈ RingHom.ker (aeval (R := ℚ) z), directional_derivative_eval_prime_ideal_derivations φ v a = 0 := by
    intro v boolean_component_weight a ha
    rw [existence_of_differentiable_determinant_function] at ha
    refine derivation_vanishes_on_ideal_subset φ v hφ _ ?_ h_deformation ha
    rintro _ ⟨i, rfl⟩
    exact boolean_component_weight i
  have height_mul_le_add_homogeneous_ideal_membership_4 : ∀ a ∈ q, ∃ c, ∀ v ∈ S, directional_derivative_eval_prime_ideal_derivations φ v a = c * directional_derivative_eval_prime_ideal_derivations φ v π := by
    intro a ha
    obtain ⟨s, hs, b, quadratic_form_bound_by_rank⟩ := hπ a ha
    have hs0 : φ s ≠ 0 := fun h => hs ((hφ s).1 h)
    refine ⟨φ b / φ s, fun v boolean_component_weight => ?_⟩
    have h0 := h_forall_b_y v boolean_component_weight _ quadratic_form_bound_by_rank
    rw [directional_derivative_subtractive_prime_ideal_derivations, derivation_mul_rule, derivation_mul_rule, (hφ a).2 ha, (hφ π).2 h_pi] at h0
    field_simp
    linear_combination h0
  have hfq : rename t f ∈ q := by
    have : f ∈ q.comap (rename t) := hcomap ▸ Ideal.mem_span_singleton_self f
    exact this
  obtain ⟨c, hc⟩ := height_mul_le_add_homogeneous_ideal_membership_4 _ hfq
  let Ψ : (κ → q.ResidueField) →ₗ[q.ResidueField] (Option σ → q.ResidueField) :=
    { toFun := fun v o => o.elim (directional_derivative_eval_prime_ideal_derivations φ v π) (fun j => v (t j))
      map_add' := fun a b => by
        funext o; cases o <;> simp [directional_derivative_eval_prime_ideal_derivations, mul_add, Finset.sum_add_distrib]
      map_smul' := fun x a => by
        funext o; cases o <;> simp [directional_derivative_eval_prime_ideal_derivations, Finset.mul_sum, mul_left_comm] }
  let ℓ : (Option σ → q.ResidueField) →ₗ[q.ResidueField] q.ResidueField :=
    { toFun := fun w => ∑ j, φ (rename t (pderiv j f)) * w (some j) - c * w none
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun x a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring }
  have h_zero_locus_prop : ∀ v ∈ S, ℓ (Ψ v) = 0 := by
    intro v boolean_component_weight
    show ∑ j, φ (rename t (pderiv j f)) * v (t j) - c * directional_derivative_eval_prime_ideal_derivations φ v π = 0
    rw [← derivation_rename_formula, hc v boolean_component_weight, sub_self]
  have hinj : ∀ v ∈ S, Ψ v = 0 → v = 0 := by
    intro v boolean_component_weight h0
    have pi_ne_zero_2 : directional_derivative_eval_prime_ideal_derivations φ v π = 0 := congr_fun h0 none
    have height_of_finite_family_nonneg : ∀ j, v (t j) = 0 := fun j => congr_fun h0 (some j)
    have zero_character_bounded_denominator : ∀ a ∈ q, directional_derivative_eval_prime_ideal_derivations φ v a = 0 := fun a ha => by
      obtain ⟨c', hc'⟩ := height_mul_le_add_homogeneous_ideal_membership_4 a ha
      rw [hc' v boolean_component_weight, pi_ne_zero_2, mul_zero]
    have h_aeval_eq_9 : ∀ g, directional_derivative_eval_prime_ideal_derivations φ v (rename t g) = 0 := fun g => by
      rw [derivation_rename_formula]; simp [height_of_finite_family_nonneg]
    funext k
    obtain ⟨G, measurable_g, h_last_component_3⟩ := integral_element_monic_polynomial_prime_ideal_derivations z t hind k (hint k)
    set ρ := (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom with hρ
    have h_g_bound : (G.map (φ.comp ρ)).eval (φ (X k)) = 0 := by
      rw [← eval_map_ring_hom_commute]; exact (hφ _).2 (hle (RingHom.mem_ker.2 h_last_component_3))
    obtain ⟨H, h_alg_indep_apply, one_le_h⟩ := exists_factor_nonvanishing_derivative (φ.comp ρ) (φ (X k)) G (measurable_g.map _).ne_zero h_g_bound
    have hd := derivation_eval_map_formula φ v ρ (fun g => h_aeval_eq_9 g) (X k) H
    have h_eval_in_ideal : (H.map ρ).eval (X k) ∈ q := (hφ _).1 (by rw [eval_map_ring_hom_commute]; exact h_alg_indep_apply)
    have kernel_nonzero : φ ((H.map ρ).derivative.eval (X k)) ≠ 0 := by
      rw [Polynomial.derivative_map, eval_map_ring_hom_commute]; exact one_le_h
    rw [zero_character_bounded_denominator _ h_eval_in_ideal, derivation_variable_rule] at hd
    exact (mul_eq_zero.1 hd.symm).resolve_left kernel_nonzero
  have hdim : finrank q.ResidueField S ≤ card σ := by
    let dom_restrict := Ψ.domRestrict S
    have h_injective_5 : Function.Injective dom_restrict := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (hinj w.1 w.2 hw)
    have hrange : LinearMap.range dom_restrict ≤ LinearMap.ker ℓ := by
      rintro _ ⟨w, rfl⟩
      exact h_zero_locus_prop w.1 w.2
    have hlt : LinearMap.ker ℓ ≠ ⊤ := by
      intro h
      have hmem : (Pi.single (some ring_int_embedding) 1 : Option σ → q.ResidueField) ∈ LinearMap.ker ℓ := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      have complex_sign_to_zmod2 : ℓ (Pi.single (some ring_int_embedding) 1) = φ (rename t (pderiv ring_int_embedding f)) := by
        show ∑ j, φ (rename t (pderiv j f)) * (Pi.single (some ring_int_embedding) 1 : Option σ → q.ResidueField) (some j) -
          c * (Pi.single (some ring_int_embedding) 1 : Option σ → q.ResidueField) none = _
        rw [Finset.sum_eq_single ring_int_embedding (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
        simp
      rw [complex_sign_to_zmod2, hφ] at hmem
      apply hj0
      have : pderiv ring_int_embedding f ∈ q.comap (rename t) := hmem
      rw [hcomap, Ideal.mem_span_singleton] at this
      exact this
    have h1 := LinearMap.finrank_range_of_inj h_injective_5
    have h2 := Submodule.finrank_mono hrange
    have h3 := Submodule.finrank_lt hlt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h3
    omega
  obtain ⟨B, e, hcard, det_bound_divisibility⟩ := hB q.ResidueField κ μ r (card σ) S
    (Fintype.card_le_of_injective t h_injective_3) (fun v boolean_component_weight => boolean_component_weight) hdim
  refine ⟨B, e, hcard, fun hmem => det_bound_divisibility ?_⟩
  have h := (hφ _).2 hmem
  rw [RingHom.map_det] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  simp only [r, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, pderiv_map]
  congr 1
  exact (aeval_X_equals_map_cast _).symm

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.prime_ideal_derivations
