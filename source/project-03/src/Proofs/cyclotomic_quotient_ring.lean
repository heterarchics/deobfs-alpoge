module
public import Proofs.integral_closure_trdeg
public import Proofs.cyclotomic_quotient_hom
public import Proofs.etale_approximation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

namespace structure_weighted_generators

variable (P : structure_weighted_generators g M)

abbrev scaled_difference : Type := MvPolynomial P.witt_polynomial_data_index_type ℤ ⧸ P.homogeneous_vanishing_ideal_matrix_quadratic_forms

theorem mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) : G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ↔ aeval P.eval_map_cyclotomic_quotient_ring_construction G = 0 :=
  RingHom.mem_ker

private theorem aeval_mem_laurange (G : MvPolynomial P.witt_polynomial_data_index_type ℤ) {S : Set (fraction_ring_of_integral_domain g)}
    (hS : Set.range P.eval_map_cyclotomic_quotient_ring_construction ⊆ S) : aeval P.eval_map_cyclotomic_quotient_ring_construction G ∈ Algebra.adjoin ℚ S := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (hS ⟨v, rfl⟩))

private theorem algebra_map_in_adjoin {F : mv_polynomial_over_mv g} (hF : F ∈ generated_subalgebra_closure g M) {S : Set (fraction_ring_of_integral_domain g)}
    (hS : Set.range P.eval_map_cyclotomic_quotient_ring_construction ⊆ S) : algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F ∈ Algebra.adjoin ℚ S := by
  obtain ⟨n, G, hn, hG⟩ := P.ring_element_is_polynomial_eval hF
  have h := P.aeval_mem_laurange G hS
  rw [hG] at h
  have hn' : (n : ℚ)⁻¹ • ((n : fraction_ring_of_integral_domain g) * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F) =
      algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ (fraction_ring_of_integral_domain g)) n, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one, one_mul]
  rw [← hn']
  exact Subalgebra.smul_mem _ h _

private theorem update_col_det_in_adjoin (f : Frame g M) (i : extended_domain_as_option g) {F : mv_polynomial_over_mv g}
    (hF : F ∈ generated_subalgebra_closure g M) {S : Set (fraction_ring_of_integral_domain g)} (hS : Set.range P.eval_map_cyclotomic_quotient_ring_construction ⊆ S) :
    ((Matrix.of fun a j : extended_domain_as_option g => scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction (Sum.inl (f j)))).updateCol i
      fun a => scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F)).det ∈ Algebra.adjoin ℚ S := by
  have heq : (Matrix.of fun a j : extended_domain_as_option g => scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction (Sum.inl (f j)))).updateCol i
      (fun a => scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F)) =
      Matrix.of fun a j => scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g)
        (Function.update (fun s => scaled_matrix_function M (f s)) i F j)) := by
    ext a j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, eval_map_cyclotomic_quotient_ring_construction]
  rw [heq, derivation_matrix_determinant_identity_gaussian_theta_transformations]
  exact P.algebra_map_in_adjoin (update_preserves_lattice hF f i) hS

private theorem nonvanishing_implies_injective {c : ℕ} (W : Frame g M → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f))
    {f : Frame g M} (hf : W f ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) : Function.Injective f := by
  intro i j hij
  by_contra kernel_nonzero
  apply hf
  rw [mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction, hW]
  have h := derivation_matrix_determinant_identity_gaussian_theta_transformations (fun s => scaled_matrix_function M (f s))
  rw [Matrix.det_zero_of_column_eq kernel_nonzero (fun a => by simp only [Matrix.of_apply, hij])] at h
  change (c : fraction_ring_of_integral_domain g) * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (residue_integral_transform fun s => scaled_matrix_function M (f s)) = 0
  rw [← h, mul_zero]

private theorem subsingleton_ring_hom_etale {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

private theorem jacobian_det_invariant_under_finset_eq {V : Type*} [DecidableEq V] [Fintype V] {s s' : Finset V} (h : s = s')
    (e : (sᶜ : Finset V) → MvPolynomial V ℤ) :
    ∃ e' : (s'ᶜ : Finset V) → MvPolynomial V ℤ, Set.range e' = Set.range e ∧
      (Matrix.of fun i j : (s'ᶜ : Finset V) => pderiv (j : V) (e' i)).det =
        (Matrix.of fun i j : (sᶜ : Finset V) => pderiv (j : V) (e i)).det := by
  subst h
  exact ⟨e, rfl, rfl⟩

theorem proper_morphism_finite_affine_cover (hfin : finite_generation_property_gaussian_theta_transformations g M) (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M)
    (delta_bound_hypothesis : ideal_radical_nonvanishing g M) {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (h_scaled_weight : ∀ f, (W f).IsWeightedHomogeneous P.action_2 (dimension_formula_g g))
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f))
    (D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (h_derivative_extension : ∀ E, (D E).IsWeightedHomogeneous P.action_2 (g + 2))
    (hD : ∀ E, aeval P.eval_map_cyclotomic_quotient_ring_construction (D E) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (obtain_cover_2 : ∀ k, (ch k).IsWeightedHomogeneous P.action_2 (4 ^ g))
    (hch : ∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ,
      (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
        aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n)) :
    ∃ (a : ℤ) (m : ℕ) (adjoin_subalgebra : Fin m → Fin r × Frame g M × (Fin g → derivation_rank_kernel_structure g M))
      (eqn : ∀ α, ((Finset.univ.image fun i => (Sum.inl ((adjoin_subalgebra α).2.1 i) : P.witt_polynomial_data_index_type))ᶜ : Finset P.witt_polynomial_data_index_type) →
        MvPolynomial P.witt_polynomial_data_index_type ℤ)
      (Δ : Fin m → MvPolynomial P.witt_polynomial_data_index_type ℤ), a ≠ 0 ∧
      (∀ α i, eqn α i ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.action_2 e) ∧
      (∀ α, (Matrix.of fun i j :
        ((Finset.univ.image fun i => (Sum.inl ((adjoin_subalgebra α).2.1 i) : P.witt_polynomial_data_index_type))ᶜ : Finset P.witt_polynomial_data_index_type) =>
          pderiv (j : P.witt_polynomial_data_index_type) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (adjoin_subalgebra α).2.1 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ D (adjoin_subalgebra α).2.2 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧
        C a * (ch (adjoin_subalgebra α).1 * D (adjoin_subalgebra α).2.2 * W (adjoin_subalgebra α).2.1) ∣ Δ α) ∧
      (∀ k f E, C a * (ch k * D E * W f) ∈ (P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ k f E, (aeval fun i : extended_domain_as_option g => algebraMap P.scaled_difference
          (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * (ch k * D E * W f))))
          (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (X (Sum.inl (f i)))) :
        MvPolynomial (extended_domain_as_option g) ℤ →ₐ[ℤ]
          Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  let t : Fin r × Frame g M × (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_polynomial_data_index_type ℤ :=
    fun x => ch x.1 * D x.2.2 * W x.2.1
  let Φ := {x : Fin r × Frame g M × (Fin g → derivation_rank_kernel_structure g M) // t x ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms}
  have h_not_in_ideal_3 : ∀ l : Φ, W l.1.2.1 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := fun l h => l.2 (P.homogeneous_vanishing_ideal_matrix_quadratic_forms.mul_mem_left _ h)
  have deriv_not_in_ideal : ∀ l : Φ, D l.1.2.2 ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := fun l h =>
    l.2 (P.homogeneous_vanishing_ideal_matrix_quadratic_forms.mul_mem_right (W l.1.2.1) (P.homogeneous_vanishing_ideal_matrix_quadratic_forms.mul_mem_left (ch l.1.1) h))
  let fr : Φ → extended_domain_as_option g ↪ P.witt_polynomial_data_index_type := fun l =>
    ⟨fun i => Sum.inl (l.1.2.1 i), Sum.inl_injective.comp (P.nonvanishing_implies_injective W hW (h_not_in_ideal_3 l))⟩
  have complex_sign_to_zmod2 : ∀ l : Φ, aeval P.eval_map_cyclotomic_quotient_ring_construction (t l.1) ≠ 0 := fun l h => l.2 ((P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction _).2 h)
  let t' : Φ → fraction_ring_of_integral_domain g := fun l => (aeval P.eval_map_cyclotomic_quotient_ring_construction (t l.1))⁻¹
  have ht' : ∀ l, aeval P.eval_map_cyclotomic_quotient_ring_construction (t l.1) * t' l = 1 := fun l => mul_inv_cancel₀ (complex_sign_to_zmod2 l)
  let S : Φ → Set (fraction_ring_of_integral_domain g) := fun l => insert (t' l) (Set.range P.eval_map_cyclotomic_quotient_ring_construction)
  have hsub : ∀ l, Set.range P.eval_map_cyclotomic_quotient_ring_construction ⊆ S l := fun l => Set.subset_insert _ _
  let w : Φ → fraction_ring_of_integral_domain g := fun l =>
    (c : fraction_ring_of_integral_domain g) * aeval P.eval_map_cyclotomic_quotient_ring_construction (ch l.1.1) * aeval P.eval_map_cyclotomic_quotient_ring_construction (D l.1.2.2) * t' l
  have hw : ∀ l, w l ∈ Algebra.adjoin ℚ (S l) := fun l =>
    mul_mem (mul_mem (mul_mem (natCast_mem _ c) (P.aeval_mem_laurange _ (hsub l)))
      (P.aeval_mem_laurange _ (hsub l))) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have h_matrix_def : ∀ l : Φ, (Matrix.of fun a j => scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction (fr l j))) =
      Matrix.of fun a j : extended_domain_as_option g => scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction (Sum.inl (l.1.2.1 j))) :=
    fun l => rfl
  have det_bound_divisibility : ∀ l, w l * (Matrix.of fun a j => scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction (fr l j))).det = 1 := by
    intro l
    have hm : (Matrix.of fun a j : extended_domain_as_option g => scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction (Sum.inl (l.1.2.1 j)))) =
        Matrix.of fun a j => scaled_partial_derivative_gaussian_theta_transformations a
          (algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) ((fun s => scaled_matrix_function M (l.1.2.1 s)) j)) := by
      ext a j; simp [eval_map_cyclotomic_quotient_ring_construction]
    rw [h_matrix_def, hm, derivation_matrix_determinant_identity_gaussian_theta_transformations]
    have hf : algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (residue_integral_transform fun s => scaled_matrix_function M (l.1.2.1 s)) =
        algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M l.1.2.1) := rfl
    have h1 := ht' l
    simp only [t, map_mul, hW] at h1
    rw [hf]
    simp only [w]
    linear_combination h1
  have hinv : ∀ l : Φ, (aeval P.eval_map_cyclotomic_quotient_ring_construction (ch l.1.1))⁻¹ ∈ Algebra.adjoin ℚ (S l) := by
    intro l
    have h1 := ht' l
    simp only [t, map_mul] at h1
    have h2 : (aeval P.eval_map_cyclotomic_quotient_ring_construction (D l.1.2.2) * aeval P.eval_map_cyclotomic_quotient_ring_construction (W l.1.2.1) * t' l) *
        aeval P.eval_map_cyclotomic_quotient_ring_construction (ch l.1.1) = 1 := by linear_combination h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact mul_mem (mul_mem (P.aeval_mem_laurange _ (hsub l)) (P.aeval_mem_laurange _ (hsub l)))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hs : ∀ l v i, ((Matrix.of fun a j => scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction (fr l j))).updateCol i
      fun a => scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction v)).det ∈ Algebra.adjoin ℚ (S l) := by
    intro l v i
    rw [h_matrix_def]
    rcases v with b | y
    · exact P.update_col_det_in_adjoin l.1.2.1 i (eisenstein_series_in_lattice M b) (hsub l)
    · obtain ⟨nn, hnn, h_ne_zero_12⟩ := hch l.1.1
      obtain ⟨subfield_membership_2, hint⟩ := P.aeval_in_set_and_integral (X (Sum.inr y))
      rw [aeval_X] at subfield_membership_2 hint
      obtain ⟨m, hm⟩ := integral_element_cleared_by_general_denominator hfin pred_trace delta_bound_hypothesis hnn subfield_membership_2 hint
      obtain ⟨F, hF, h_f_eq_enreal⟩ := Subalgebra.mem_map.1 hm
      set χ := algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M nn) with w_def_x
      have hF' : algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F = P.eval_map_cyclotomic_quotient_ring_construction (Sum.inr y) * χ ^ m := by
        rw [← h_f_eq_enreal]; rfl
      have hχ : χ ≠ 0 := by
        intro h0
        apply complex_sign_to_zmod2 l
        simp only [t, map_mul, h_ne_zero_12, h0, zero_mul]
      have h_mem_adjoin : χ ∈ Algebra.adjoin ℚ (S l) := h_ne_zero_12 ▸ P.aeval_mem_laurange _ (hsub l)
      have h_scale_invariant : χ⁻¹ ∈ Algebra.adjoin ℚ (S l) := h_ne_zero_12 ▸ hinv l
      have h_derivation_degree : χ⁻¹ ^ m * χ ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hχ)]
      have hcol : (fun a => scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction (Sum.inr y))) =
          (χ⁻¹ ^ m) • (fun a => scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) F)) +
          (-(χ⁻¹ ^ m * ((m : fraction_ring_of_integral_domain g) * P.eval_map_cyclotomic_quotient_ring_construction (Sum.inr y) * χ ^ (m - 1)))) •
            (fun a => scaled_partial_derivative_gaussian_theta_transformations a χ) := by
        funext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF', Derivation.leibniz, Derivation.leibniz_pow,
          nsmul_eq_mul]
        linear_combination (-(scaled_partial_derivative_gaussian_theta_transformations a (P.eval_map_cyclotomic_quotient_ring_construction (Sum.inr y)))) * h_derivation_degree
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      refine add_mem (mul_mem (pow_mem h_scale_invariant m) (P.update_col_det_in_adjoin _ i hF (hsub l)))
        (mul_mem (neg_mem (mul_mem (pow_mem h_scale_invariant m) (mul_mem (mul_mem (natCast_mem _ m)
          (Algebra.subset_adjoin (hsub l ⟨_, rfl⟩))) (pow_mem h_mem_adjoin _))))
          (P.update_col_det_in_adjoin _ i (weighted_sum_in_subalgebra M nn) (hsub l)))
  obtain ⟨a, n, frame, eqn, Δ, ha, h_separation_5, hhom, homomorphism_prop, h_deformation, hdvd, not_lt_hyp, het⟩ :=
    derivation_lift_etale_smooth.main_tale_approximation_theorem (K := ℚ) (H := fraction_ring_of_integral_domain g) (ι := extended_domain_as_option g) P.action_2 P.eval_map_cyclotomic_quotient_ring_construction
      P.homogeneous_vanishing_ideal_matrix_quadratic_forms P.mem_ideal_iff_aeval_zero_cyclotomic_quotient_ring_construction (fun G hG m => P.weighted_component_preserves_ideal hG m) fr
      (fun l => t l.1) (fun l => ⟨_, ((obtain_cover_2 l.1.1).mul (h_derivative_extension l.1.2.2)).mul (h_scaled_weight l.1.2.1)⟩) t' ht'
      (fun _ a => scaled_partial_derivative_gaussian_theta_transformations a) w hw det_bound_divisibility hs (P.trdeg_quotient_bound pred_trace)
  have h_witt_eval_exists : ∀ α, ∃ e' : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.witt_polynomial_data_index_type))ᶜ :
      Finset P.witt_polynomial_data_index_type) → MvPolynomial P.witt_polynomial_data_index_type ℤ, Set.range e' = Set.range (eqn α) ∧
      (Matrix.of fun i j : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.witt_polynomial_data_index_type))ᶜ :
        Finset P.witt_polynomial_data_index_type) => pderiv (j : P.witt_polynomial_data_index_type) (e' i)).det =
      (Matrix.of fun i j : ((Finset.univ.map (fr (frame α)))ᶜ : Finset P.witt_polynomial_data_index_type) =>
        pderiv (j : P.witt_polynomial_data_index_type) (eqn α i)).det :=
    fun α => jacobian_det_invariant_under_finset_eq (by rw [Finset.map_eq_image]; rfl) (eqn α)
  choose h_choice_3 hrange hdet' using h_witt_eval_exists
  refine ⟨a, n, fun α => (frame α).1, h_choice_3, Δ, ha, ?_, hhom, ?_, ?_, ?_, ?_, ?_⟩
  · intro α i
    obtain ⟨j, hj⟩ : h_choice_3 α i ∈ Set.range (eqn α) := hrange α ▸ ⟨i, rfl⟩
    rw [← hj]
    exact h_separation_5 α j
  · intro α
    rw [hdet' α]
    exact homomorphism_prop α
  · intro α G hG
    rw [hrange α]
    exact h_deformation α G hG
  · intro α
    exact ⟨h_not_in_ideal_3 _, deriv_not_in_ideal _, hdvd α⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms
    · exact Ideal.le_radical (Ideal.mem_sup_left (P.homogeneous_vanishing_ideal_matrix_quadratic_forms.mul_mem_left _ hx))
    · exact not_lt_hyp ⟨(k, f, E), hx⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms
    · have h0 : Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * (ch k * D E * W f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (P.homogeneous_vanishing_ideal_matrix_quadratic_forms.mul_mem_left _ hx)
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * (ch k * D E * W f)))) :=
        IsLocalization.subsingleton (M := Submonoid.powers (Ideal.Quotient.mk P.homogeneous_vanishing_ideal_matrix_quadratic_forms (C a * (ch k * D E * W f))))
          (by rw [h0]; exact Submonoid.mem_powers 0)
      exact subsingleton_ring_hom_etale _
    · exact het ⟨(k, f, E), hx⟩

end structure_weighted_generators

end bounded_height_framework.gaussian_theta_transformations
