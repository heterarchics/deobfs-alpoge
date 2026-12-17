import Proofs.schwarz_orbit_extension
import Proofs.quadratic_form_auxiliary_data

namespace matrix_quadratic_forms_2

open discriminant_bound_number_field galois_stabilizer_arithmetic axiom_bundle ring_automorphism_lifting.K Matrix Module NumberField Height

theorem span_descent_along_embedding (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {ι : Type} {v : ι → algebraic_closure_Q_galois_stabilizer_arithmetic} {S : Set (ι → algebraic_closure_Q_galois_stabilizer_arithmetic)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ := (Algebra.linearMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h => exact fun c => h.elim fun y q => q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem factor_matrix_trace_bound {K : Type} [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) : ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H := hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact mul_height_from_log_height (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, hom_exists, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_, natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (hom_exists.trans hx) ((embedding_abs_le_mul_height_number_field_discriminant_height_bounds φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (hom_exists.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem periodic_eigenform_structure.box_vanishing_implies_zero {g N M r : ℕ} {Ω} {F : V (Fin g) → ℂ} (hF : periodic_eigenform_structure N Ω r F) (h : symmetric_positive_definite_imaginary Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (N * M), F (main_result_degree_four M (approximation_hypotheses_valuation_definitions.up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.even_integer_representation h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := approximation_hypotheses_valuation_definitions.subgroup_map (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show approximation_hypotheses_valuation_definitions.up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (main_result_degree_four M (approximation_hypotheses_valuation_definitions.up a))
  rw [z, sqrt_eight_lambda_eta, show main_result_degree_four M (approximation_hypotheses_valuation_definitions.up a) + _ = main_result_degree_four M l by
    rw [hq, main_result_degree_four, main_result_degree_four, approximation_hypotheses_valuation_definitions.isogeny_addition_formula, approximation_hypotheses_valuation_definitions.embed_int_smul, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : field_structure_def} {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k : ℕ} {F : abelian_variety_multiplicative_structure A e g}
  {X : abelian_variety_data g k (galois_stabilizer_spec.valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))}

theorem abelian_variety_multiplicative_structure.covering_structure.exponential_kernel_property (c : F.covering_structure X) : lattice_matrix_approximation F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have algebraic_element_periodic_under_ring_endo (m : frobenius_energy_measure g → ℤ) :
      affine_transform X.Ω (lattice_span (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ring_automorphism_lifting.K.affine_transform]
    rfl
  refine ⟨X.symm_implies, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (algebraic_element_periodic_under_ring_endo (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (algebraic_element_periodic_under_ring_endo m)).symm.trans ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem abelian_variety_multiplicative_structure.covering_structure.action_commutes_with_map_matrix_quadratic_forms_3 (c : F.covering_structure X) {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)} {γ : galois_stabilizer_spec.stabilizer_of_intermediate_field K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : galois_stabilizer_spec.main_structure_unitary_approximation_setup A) :
    X.action σ (galois_stabilizer_spec.valuation_ring_structure.map A e rfl P) = galois_stabilizer_spec.valuation_ring_structure.map A e rfl (γ • P) := by
  refine galois_stabilizer_spec.valuation_ring_structure.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification e) P.additive_spec_hom_left_component) =
    CategoryTheory.CategoryStruct.comp (galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification e)
      (CategoryTheory.CategoryStruct.comp (galois_stabilizer_spec.spec_map_of_ring_hom_abelian_variety_classification (γ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic)) P.additive_spec_hom_left_component)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (h z).symm]

theorem abelian_variety_multiplicative_structure.covering_structure.greedy_fix (c : F.covering_structure X) {ψ} (h : ∀ σ, X.galois_theta_compatibility σ ψ ψ) {x} (hx : X.map x = 0) {z : algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hz : e z = ψ (4 • x)) (s : galois_stabilizer_spec.stabilizer_of_intermediate_field K) (fix : ∀ P : galois_stabilizer_spec.main_structure_unitary_approximation_setup A, 4 ^ 2 • P = 0 → s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := group_action_lifting.T.over_morphism_nonempty e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.torsion_element_lift (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by rw [← map_nsmul, o, hx])
  let τ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.action_commutes_with_map_matrix_quadratic_forms_3 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem property_transfer_via_fixed_points [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K, p_adic_galois_invariance n z)
    (good : ∀ (w : galois_stabilizer_spec.rule_entry K) (E : galois_stabilizer_spec.padic_data w), n < E.p → galois_stabilizer_spec.ramification_condition_ramification_uniformization A w) {z : algebraic_closure_Q_galois_stabilizer_arithmetic}
    (h : ∀ s : galois_stabilizer_spec.stabilizer_of_intermediate_field K, (∀ P : galois_stabilizer_spec.main_structure_unitary_approximation_setup A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) : p_adic_galois_invariance n z := by
  intro p _ ι γ lt fr
  let E : padic_data (padic_norm_roots_of_unity.height_one_ideal (ι.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) := ⟨p, ι, fun _ => Iff.rfl⟩
  let s : galois_stabilizer_spec.stabilizer_of_intermediate_field K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ derivation_structure_standard_etale_charts (padic_norm_roots_of_unity.height_one_ideal (ι.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.divisibility_iff_dvd _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open private affine_cover_data_matrix_quadratic_forms.reindex_T affine_cover_data_matrix_quadratic_forms.pullback_chart_iff from Proofs.birational_pullback_chart in
open CategoryTheory in
theorem auxiliary_data_structure_matrix_quadratic_forms.chamber_condition.satisfaction_downward_closed {m : ℕ} {C : auxiliary_data_structure_matrix_quadratic_forms g k m} {A' : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} (h : C.chamber_condition A')
    (i : isomorphic_divisor_classes A A') : C.chamber_condition A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : galois_stabilizer_spec.main_structure_unitary_approximation_setup A, (φ P).additive_spec_hom_left_component = P.additive_spec_hom_left_component ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨affine_cover_data_matrix_quadratic_forms.reindex_T c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [affine_cover_data_matrix_quadratic_forms.pullback_chart_iff c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (affine_cover_data_matrix_quadratic_forms.pullback_chart_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (affine_cover_data_matrix_quadratic_forms.pullback_chart_iff c f _ y).2 ?_⟩
    have : P.additive_spec_hom_left_component = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end matrix_quadratic_forms_2
