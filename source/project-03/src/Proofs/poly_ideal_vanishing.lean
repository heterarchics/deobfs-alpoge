module
public import Proofs.theta_ratio_transcendence
public import Proofs.gauss_summability_theta_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

theorem differentiable_mv_polynomial_eval {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → E → ℂ) (hf : ∀ c, Differentiable ℂ (f c)) (P : MvPolynomial ι ℂ) :
    Differentiable ℂ fun t => eval (fun c => f c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using differentiable_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p c hp => simp only [map_mul, eval_X]; exact hp.mul (hf c)

theorem vanishing_on_open_implies_everywhere_gaussian_theta_transformations_2 (has_deriv_at_smul_single : differentiability_of_periodic_function)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ)
    {V : Set (Fin g → ℂ)} (hV : IsOpen V) (kernel_nonzero : V.Nonempty)
    (h0 : ∀ z ∈ V, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0) (z : Fin g → ℂ) :
    eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
  obtain ⟨z₀, hz₀⟩ := kernel_nonzero
  set φ : ℂ → ℂ := fun t => eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z₀ + t • (z - z₀)) c) P with hφ
  have hd : Differentiable ℂ φ :=
    differentiable_mv_polynomial_eval (fun c t => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z₀ + t • (z - z₀)) c)
      (fun c => has_deriv_at_smul_single g M τ hτ c z₀ (z - z₀)) P
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have homogeneous_form_eval_diophantine_approximation_main_2 : φ =ᶠ[nhds 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ nhds (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) homogeneous_form_eval_diophantine_approximation_main_2 (Set.mem_univ 1)
  simpa [hφ] using this

theorem eval2_hom_eq_eval_map {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P z =
      eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (map i P) := by
  rw [eval_map]
  change Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z (eval₂Hom _ _ P) = _
  rw [MvPolynomial.map_eval₂Hom]
  rfl

theorem ideal_membership_iff_vanishing_gaussian_theta_transformations_6 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    P ∈ extended_vanishing_ideal L i τ M ↔ ∀ z, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (map i P) = 0 := by
  rw [extended_vanishing_ideal, RingHom.mem_ker, funext_iff]
  simp only [eval2_hom_eq_eval_map, Pi.zero_apply]

theorem ideal_membership_from_open_vanishing (has_deriv_at_smul_single : differentiability_of_periodic_function) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V)
    (kernel_nonzero : V.Nonempty) (h0 : ∀ z ∈ V, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (map i P) = 0) :
    P ∈ extended_vanishing_ideal L i τ M :=
  (ideal_membership_iff_vanishing_gaussian_theta_transformations_6 i τ P).2 (vanishing_on_open_implies_everywhere_gaussian_theta_transformations_2 has_deriv_at_smul_single hτ _ hV kernel_nonzero h0)

section Cone

variable (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M)

abbrev fraction_ring_of_prime_ideal [(extended_vanishing_ideal L i τ M).IsPrime] : Type :=
  FractionRing (MvPolynomial (derivation_rank_kernel_structure g M) L ⧸ extended_vanishing_ideal L i τ M)

def quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 [(extended_vanishing_ideal L i τ M).IsPrime] :
    MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] fraction_ring_of_prime_ideal M L i τ :=
  (IsScalarTower.toAlgHom L (MvPolynomial (derivation_rank_kernel_structure g M) L ⧸ extended_vanishing_ideal L i τ M)
    (fraction_ring_of_prime_ideal M L i τ)).comp (Ideal.Quotient.mkₐ L (extended_vanishing_ideal L i τ M))

theorem fraction_ring_satisfies_property [(extended_vanishing_ideal L i τ M).IsPrime] :
    kernel_equals_evaluation_ideal L i τ M (fraction_ring_of_prime_ideal M L i τ) (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ) := by
  ext P
  simp only [RingHom.mem_ker, quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2, AlgHom.coe_comp, Function.comp_apply,
    IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem eval_agreement_implies_image_equality [(extended_vanishing_ideal L i τ M).IsPrime] (has_deriv_at_smul_single : differentiability_of_periodic_function)
    (hτ : symmetric_positive_definite_imag τ) (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L) {V : Set (Fin g → ℂ)}
    (hV : IsOpen V) (kernel_nonzero : V.Nonempty)
    (h : ∀ z ∈ V, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (map i P) =
      eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (map i Q)) :
    quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ P = quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ Q := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  change P - Q ∈ RingHom.ker (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ).toRingHom
  rw [show RingHom.ker (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ).toRingHom = extended_vanishing_ideal L i τ M from
    fraction_ring_satisfies_property M L i τ]
  exact ideal_membership_from_open_vanishing has_deriv_at_smul_single i hτ _ hV kernel_nonzero fun z hz => by simp [h z hz]

end Cone


open CategoryTheory AlgebraicGeometry

namespace geometrically_integral_proper_over_spec

private lemma restriction_compat {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    evaluate_section P U' (Y.presheaf.map (homOfLE hle).op s) = evaluate_section P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  rw [evaluate_section, evaluate_section, dif_pos h, dif_pos h']
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma scheme_eval_additive {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    evaluate_section P U (s + s') = evaluate_section P U s + evaluate_section P U s' := by
  simp only [evaluate_section, dif_pos h, map_add]

private lemma scheme_eval_multiplicative {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    evaluate_section P U (s * s') = evaluate_section P U s * evaluate_section P U s' := by
  simp only [evaluate_section, dif_pos h, map_mul]

variable {F : Type} [Field F] (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.morphism_group σ)

private lemma nonempty_inf_of_nonempty {U U' : A.toOver.left.Opens} (hU : Nonempty (U : Set A.toOver.left))
    (hU' : Nonempty (U' : Set A.toOver.left)) :
    Nonempty ((U ⊓ U' : A.toOver.left.Opens) : Set A.toOver.left) := by
  obtain ⟨⟨x, hx⟩⟩ := hU
  obtain ⟨⟨x', hx'⟩⟩ := hU'
  obtain ⟨y, hy, hy'⟩ := nonempty_preirreducible_inter U.isOpen U'.isOpen ⟨x, hx⟩ ⟨x', hx'⟩
  exact ⟨⟨y, hy, hy'⟩⟩

theorem function_field_local_representability.mono {f : A.functionField_abelian_scheme_morphisms} {h : (Fin n → ℂ) → ℂ} {V V' : Set (Fin n → ℂ)}
    (hf : A.function_field_local_representability ψ f h V) (hV : V' ⊆ V) : A.function_field_local_representability ψ f h V' := by
  obtain ⟨U, hU, s, hs, boolean_component_weight⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => boolean_component_weight z (hV hz)⟩

private lemma function_field_local_representability.converges_at_binary_op {f f' : A.functionField_abelian_scheme_morphisms} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.function_field_local_representability ψ f h V) (hf' : A.function_field_local_representability ψ f' h' V)
    (op : ∀ W : A.toOver.left.Opens, Γ(A.toOver.left, W) → Γ(A.toOver.left, W) →
      Γ(A.toOver.left, W))
    (cover_family_is_cover : ℂ → ℂ → ℂ) (opf : A.functionField_abelian_scheme_morphisms → A.functionField_abelian_scheme_morphisms → A.functionField_abelian_scheme_morphisms)
    (germ_eq_f : ∀ (W : A.toOver.left.Opens) [Nonempty W] (s s' : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom (op W s s') =
        opf ((A.toOver.left.germToFunctionField W).hom s)
          ((A.toOver.left.germToFunctionField W).hom s'))
    (complex_sign_to_zmod2 : ∀ (W : A.toOver.left.Opens) (P : Spec (.of ℂ) ⟶ A.toOver.left), ⊤ ≤ P ⁻¹ᵁ W →
      ∀ s s' : Γ(A.toOver.left, W),
        evaluate_section P W (op W s s') = cover_family_is_cover (evaluate_section P W s) (evaluate_section P W s')) :
    A.function_field_local_representability ψ (opf f f') (fun z => cover_family_is_cover (h z) (h' z)) V := by
  obtain ⟨U, hU, s, hs, boolean_component_weight⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  obtain ⟨x⟩ := A.nonempty_inf_of_nonempty hU hU'
  refine ⟨U ⊓ U', ⟨⟨x.1, x.2⟩⟩, op _ (A.toOver.left.presheaf.map (homOfLE inf_le_left).op s)
    (A.toOver.left.presheaf.map (homOfLE inf_le_right).op s'), ?_, fun z hz => ?_⟩
  · rw [germ_eq_f, ← hs, ← hs']
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
  · have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(boolean_component_weight z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨h3, ?_⟩
    show cover_family_is_cover (h z) (h' z) = _
    rw [complex_sign_to_zmod2 _ _ h3, restriction_compat _ _ _ h3, restriction_compat _ _ _ h3, (boolean_component_weight z hz).2,
      (hv' z hz).2]

theorem function_field_local_representability.add {f f' : A.functionField_abelian_scheme_morphisms} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.function_field_local_representability ψ f h V) (hf' : A.function_field_local_representability ψ f' h' V) :
    A.function_field_local_representability ψ (f + f') (h + h') V :=
  hf.converges_at_binary_op A ψ hf' (fun _ => (· + ·)) (· + ·) (· + ·) (fun _ _ _ _ => map_add _ _ _)
    fun _ P hP s s' => scheme_eval_additive P hP s s'

theorem function_field_local_representability.mul {f f' : A.functionField_abelian_scheme_morphisms} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.function_field_local_representability ψ f h V) (hf' : A.function_field_local_representability ψ f' h' V) :
    A.function_field_local_representability ψ (f * f') (h * h') V :=
  hf.converges_at_binary_op A ψ hf' (fun _ => (· * ·)) (· * ·) (· * ·) (fun _ _ _ _ => map_mul _ _ _)
    fun _ P hP s s' => scheme_eval_multiplicative P hP s s'

theorem converges_at_algebra_map (k : F) (V : Set (Fin n → ℂ)) :
    A.function_field_local_representability ψ (algebraMap F A.functionField_abelian_scheme_morphisms k) (fun _ => σ k) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv k), rfl,
    fun z _ => ⟨fun _ _ => trivial, ?_⟩⟩
  have hw : (Additive.toMul (ψ z)).left ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ) :=
    Over.w (Additive.toMul (ψ z))
  have htop : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [evaluate_section, dif_pos htop]
  have key : ∀ (Q : Spec (.of ℂ) ⟶ Spec (.of F)) (e : ⊤ ≤ Q ⁻¹ᵁ ⊤),
      Q = Spec.map (CommRingCat.ofHom σ) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (Q.appLE ⊤ ⊤ e ((Scheme.ΓSpecIso (.of F)).inv k)) = σ k := by
    rintro Q e rfl
    rw [show (Spec.map (CommRingCat.ofHom σ)).appLE ⊤ ⊤ e =
      (Spec.map (CommRingCat.ofHom σ)).appTop from Scheme.Hom.appLE_eq_app _]
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp
  show σ k = _
  rw [← key _ (fun _ _ => trivial) hw]
  congr 1

theorem function_field_local_representability.unique_2 {f : A.functionField_abelian_scheme_morphisms} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.function_field_local_representability ψ f h V) (hf' : A.function_field_local_representability ψ f h' V) : ∀ z ∈ V, h z = h' z := by
  obtain ⟨U, hU, s, hs, boolean_component_weight⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  intro z hz
  obtain ⟨x⟩ := A.nonempty_inf_of_nonempty hU hU'
  have inj := @Scheme.germToFunctionField_injective _ _ (U ⊓ U') ⟨⟨x.1, x.2⟩⟩
  have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
    fun y hy => ⟨(boolean_component_weight z hz).1 hy, (hv' z hz).1 hy⟩
  have hres : A.toOver.left.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op s =
      A.toOver.left.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op s' := by
    apply inj
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
    exact hs.trans hs'.symm
  rw [(boolean_component_weight z hz).2, (hv' z hz).2, ← restriction_compat _ inf_le_left s h3,
    ← restriction_compat _ inf_le_right s' h3, hres]

theorem function_field_local_representability.congr {f : A.functionField_abelian_scheme_morphisms} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.function_field_local_representability ψ f h V) (hh : ∀ z ∈ V, h z = h' z) : A.function_field_local_representability ψ f h' V := by
  obtain ⟨U, hU, s, hs, boolean_component_weight⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => ⟨(boolean_component_weight z hz).1, (hh z hz).symm.trans (boolean_component_weight z hz).2⟩⟩

theorem analytic_linear_combination_identity {m : ℕ} (c : Fin m → F) (f : Fin m → A.functionField_abelian_scheme_morphisms)
    (h : Fin m → (Fin n → ℂ) → ℂ) {V : Set (Fin n → ℂ)}
    (hf : ∀ k, A.function_field_local_representability ψ (f k) (h k) V) :
    A.function_field_local_representability ψ (∑ k, algebraMap F A.functionField_abelian_scheme_morphisms (c k) * f k)
      (fun z => ∑ k, σ (c k) * h k z) V := by
  suffices ∀ s : Finset (Fin m), A.function_field_local_representability ψ (∑ k ∈ s, algebraMap F A.functionField_abelian_scheme_morphisms (c k) * f k)
      (fun z => ∑ k ∈ s, σ (c k) * h k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using A.converges_at_algebra_map ψ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((A.converges_at_algebra_map ψ (c k) V).mul A ψ (hf k)).add A ψ ih).congr A ψ ?_
    intro z _
    simp [Finset.sum_insert hk]

end geometrically_integral_proper_over_spec

section h_section_33

variable {L : Type} [Field L]

def eval_multivariate_polynomial_gaussian_theta_transformations (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) : ℂ :=
  eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (map i P)

variable {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

@[simp] theorem eval_multivariate_polynomial_mul (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    eval_multivariate_polynomial_gaussian_theta_transformations i τ M (P * Q) z = eval_multivariate_polynomial_gaussian_theta_transformations i τ M P z * eval_multivariate_polynomial_gaussian_theta_transformations i τ M Q z := by
  simp [eval_multivariate_polynomial_gaussian_theta_transformations]

@[simp] theorem eval_multivariate_polynomial_add (P Q : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    eval_multivariate_polynomial_gaussian_theta_transformations i τ M (P + Q) z = eval_multivariate_polynomial_gaussian_theta_transformations i τ M P z + eval_multivariate_polynomial_gaussian_theta_transformations i τ M Q z := by
  simp [eval_multivariate_polynomial_gaussian_theta_transformations]

@[simp] theorem eval_multivariate_polynomial_const (a : L) (z : Fin g → ℂ) :
    eval_multivariate_polynomial_gaussian_theta_transformations i τ M (C a : MvPolynomial (derivation_rank_kernel_structure g M) L) z = i a := by
  simp [eval_multivariate_polynomial_gaussian_theta_transformations]

@[simp] theorem eval_multivariate_polynomial_one (z : Fin g → ℂ) :
    eval_multivariate_polynomial_gaussian_theta_transformations i τ M (1 : MvPolynomial (derivation_rank_kernel_structure g M) L) z = 1 := by
  simp [eval_multivariate_polynomial_gaussian_theta_transformations]

@[simp] theorem eval_multivariate_polynomial_var (c : derivation_rank_kernel_structure g M) (z : Fin g → ℂ) :
    eval_multivariate_polynomial_gaussian_theta_transformations i τ M (X c : MvPolynomial (derivation_rank_kernel_structure g M) L) z = theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
  simp [eval_multivariate_polynomial_gaussian_theta_transformations]

variable [(extended_vanishing_ideal L i τ M).IsPrime]

theorem ker_specialization_map :
    RingHom.ker (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ) = extended_vanishing_ideal L i τ M :=
  fraction_ring_satisfies_property M L i τ

theorem nonvanishing_specialization_implies_nonzero_poly {Q : MvPolynomial (derivation_rank_kernel_structure g M) L} {z : Fin g → ℂ}
    (hz : eval_multivariate_polynomial_gaussian_theta_transformations i τ M Q z ≠ 0) : quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ Q ≠ 0 := by
  intro h0
  have hmem : Q ∈ extended_vanishing_ideal L i τ M := by
    rw [← ker_specialization_map]
    exact RingHom.mem_ker.2 h0
  exact hz ((ideal_membership_iff_vanishing_gaussian_theta_transformations_6 i τ Q).1 hmem z)

private lemma equal_specialization_implies_equal_evaluation {P Q : MvPolynomial (derivation_rank_kernel_structure g M) L}
    (h : quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ P = quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ Q) (z : Fin g → ℂ) :
    eval_multivariate_polynomial_gaussian_theta_transformations i τ M P z = eval_multivariate_polynomial_gaussian_theta_transformations i τ M Q z := by
  have hmem : P - Q ∈ extended_vanishing_ideal L i τ M := by
    rw [← ker_specialization_map, RingHom.mem_ker, map_sub, h, sub_self]
  have := (ideal_membership_iff_vanishing_gaussian_theta_transformations_6 i τ _).1 hmem z
  rw [map_sub, eval_sub, sub_eq_zero] at this
  exact this

variable (i τ M) in
def represents_as_rational_function (x : fraction_ring_of_prime_ideal M L i τ) (w : (Fin g → ℂ) → ℂ) (V : Set (Fin g → ℂ)) :
    Prop :=
  ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L,
    x = quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ P / quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ Q ∧
      ∀ z ∈ V, eval_multivariate_polynomial_gaussian_theta_transformations i τ M Q z ≠ 0 ∧ w z = eval_multivariate_polynomial_gaussian_theta_transformations i τ M P z / eval_multivariate_polynomial_gaussian_theta_transformations i τ M Q z

variable {x x' : fraction_ring_of_prime_ideal M L i τ} {w w' : (Fin g → ℂ) → ℂ} {V V' : Set (Fin g → ℂ)}

theorem represents_as_rational_function.mono (hx : represents_as_rational_function M i τ x w V) (h : V' ⊆ V) :
    represents_as_rational_function M i τ x w V' := by
  obtain ⟨P, Q, hx, boolean_component_weight⟩ := hx
  exact ⟨P, Q, hx, fun z hz => boolean_component_weight z (h hz)⟩

theorem represents_as_rational_function.congr (hx : represents_as_rational_function M i τ x w V) (h : ∀ z ∈ V, w z = w' z) :
    represents_as_rational_function M i τ x w' V := by
  obtain ⟨P, Q, hx, boolean_component_weight⟩ := hx
  exact ⟨P, Q, hx, fun z hz => ⟨(boolean_component_weight z hz).1, (h z hz).symm.trans (boolean_component_weight z hz).2⟩⟩

theorem represents_as_rational_function.eq (has_deriv_at_smul_single : differentiability_of_periodic_function) (hτ : symmetric_positive_definite_imag τ) (hV : IsOpen V)
    (kernel_nonzero : V.Nonempty) (hx : represents_as_rational_function M i τ x w V) (hx' : represents_as_rational_function M i τ x' w V) :
    x = x' := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := kernel_nonzero
  have hQ := nonvanishing_specialization_implies_nonzero_poly (hPQ z₀ hz₀).1
  have hQ' := nonvanishing_specialization_implies_nonzero_poly (hPQ' z₀ hz₀).1
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul]
  refine eval_agreement_implies_image_equality M L i τ has_deriv_at_smul_single hτ _ _ hV ⟨z₀, hz₀⟩ fun z hz => ?_
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_coeff_eq_9, h2'⟩ := hPQ' z hz
  have := h2.symm.trans h2'
  rw [div_eq_div_iff h1 h_coeff_eq_9] at this
  simpa [eval_multivariate_polynomial_gaussian_theta_transformations] using this

theorem represents_as_rational_function.represents_as_rational_function_function_unique (hx : represents_as_rational_function M i τ x w V)
    (hx' : represents_as_rational_function M i τ x w' V) : ∀ z ∈ V, w z = w' z := by
  obtain ⟨P, Q, hx, hPQ⟩ := hx
  obtain ⟨P', Q', hx', hPQ'⟩ := hx'
  intro z hz
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_coeff_eq_9, h2'⟩ := hPQ' z hz
  have hQ := nonvanishing_specialization_implies_nonzero_poly h1
  have hQ' := nonvanishing_specialization_implies_nonzero_poly h_coeff_eq_9
  have heq : quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ (P * Q') = quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ (P' * Q) := by
    rw [map_mul, map_mul, ← div_eq_div_iff hQ hQ', ← hx, ← hx']
  have := equal_specialization_implies_equal_evaluation heq z
  rw [eval_multivariate_polynomial_mul, eval_multivariate_polynomial_mul] at this
  rw [h2, h2', div_eq_div_iff h1 h_coeff_eq_9, this]

variable (i τ M) in
theorem algebra_map_represents_constant (a : L) (V : Set (Fin g → ℂ)) :
    represents_as_rational_function M i τ (algebraMap L _ a) (fun _ => i a) V :=
  ⟨C a, 1, by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes],
    fun z _ => by simp⟩

theorem represents_as_rational_function.add (kernel_nonzero : V.Nonempty) (hx : represents_as_rational_function M i τ x w V)
    (hx' : represents_as_rational_function M i τ x' w' V) : represents_as_rational_function M i τ (x + x') (w + w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := kernel_nonzero
  have hQ := nonvanishing_specialization_implies_nonzero_poly (hPQ z₀ hz₀).1
  have hQ' := nonvanishing_specialization_implies_nonzero_poly (hPQ' z₀ hz₀).1
  refine ⟨P * Q' + Q * P', Q * Q', by rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul],
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_coeff_eq_9, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h_coeff_eq_9], ?_⟩
  rw [Pi.add_apply, h2, h2', div_add_div _ _ h1 h_coeff_eq_9]
  simp

theorem represents_as_rational_function.mul (hx : represents_as_rational_function M i τ x w V)
    (hx' : represents_as_rational_function M i τ x' w' V) : represents_as_rational_function M i τ (x * x') (w * w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  refine ⟨P * P', Q * Q', by rw [div_mul_div_comm, map_mul, map_mul], fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_coeff_eq_9, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h_coeff_eq_9], ?_⟩
  rw [Pi.mul_apply, h2, h2', div_mul_div_comm]
  simp

theorem represents_as_rational_function_linear_combination (kernel_nonzero : V.Nonempty) {m : ℕ} (a : Fin m → L)
    (x : Fin m → fraction_ring_of_prime_ideal M L i τ) (w : Fin m → (Fin g → ℂ) → ℂ)
    (hx : ∀ k, represents_as_rational_function M i τ (x k) (w k) V) :
    represents_as_rational_function M i τ (∑ k, algebraMap L _ (a k) * x k) (fun z => ∑ k, i (a k) * w k z) V := by
  suffices ∀ s : Finset (Fin m), represents_as_rational_function M i τ (∑ k ∈ s, algebraMap L _ (a k) * x k)
      (fun z => ∑ k ∈ s, i (a k) * w k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using algebra_map_represents_constant M i τ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((algebra_map_represents_constant M i τ (a k) V).mul (hx k)).add kernel_nonzero ih).congr ?_
    intro z _
    simp [Finset.sum_insert hk]

end h_section_33

end bounded_height_framework.gaussian_theta_transformations
