module
public import Proofs.abelian_height_morphism
public import Proofs.theta_ratio_transcendence
public import Proofs.gauss_summability_theta_2
public import Proofs.gaussian_theta_summability_4

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace geometrically_integral_proper_over_spec

variable {F : Type} [Field F] (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.morphism_group σ)

private lemma restriction_compat {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    evaluate_section P U' (Y.presheaf.map (homOfLE hle).op s) = evaluate_section P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  unfold evaluate_section
  simp only [h, h', ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma scheme_eval_multiplicative {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    evaluate_section P U (s * s') = evaluate_section P U s * evaluate_section P U s' := by
  unfold evaluate_section
  split_ifs <;> simp

private lemma scheme_eval_additive {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    evaluate_section P U (s + s') = evaluate_section P U s + evaluate_section P U s' := by
  unfold evaluate_section
  split_ifs <;> simp

private lemma scheme_eval_zero {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) : evaluate_section P U 0 = 0 := by
  unfold evaluate_section
  split_ifs <;> simp

private lemma nonempty_inf_of_nonempty (U U' : A.toOver.left.Opens) [hU : Nonempty U] [hU' : Nonempty U'] :
    Nonempty (U ⊓ U' : A.toOver.left.Opens) := by
  obtain ⟨x, -, hx, hx'⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := A.toOver.left))
    U U' U.isOpen U'.isOpen ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hU'.some.1, trivial, hU'.some.2⟩
  exact ⟨⟨x, hx, hx'⟩⟩

private lemma bounded_function_product_abelian_scheme_morphisms {f f' : A.functionField_abelian_scheme_morphisms} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.function_field_local_representability ψ f h V) (hf' : A.function_field_local_representability ψ f' h' V) :
    A.function_field_local_representability ψ (f * f') (fun z => h z * h' z) V := by
  obtain ⟨U, hU, s, hs, boolean_component_weight⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.nonempty_inf_of_nonempty U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s *
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_mul, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(boolean_component_weight z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z * h' z = _
    rw [scheme_eval_multiplicative, restriction_compat _ _ _ hle, restriction_compat _ _ _ hle, (boolean_component_weight z hz).2,
      (hv' z hz).2]

private lemma bounded_function_sum {f f' : A.functionField_abelian_scheme_morphisms} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.function_field_local_representability ψ f h V) (hf' : A.function_field_local_representability ψ f' h' V) :
    A.function_field_local_representability ψ (f + f') (fun z => h z + h' z) V := by
  obtain ⟨U, hU, s, hs, boolean_component_weight⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.nonempty_inf_of_nonempty U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s +
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_add, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(boolean_component_weight z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z + h' z = _
    rw [scheme_eval_additive, restriction_compat _ _ _ hle, restriction_compat _ _ _ hle, (boolean_component_weight z hz).2,
      (hv' z hz).2]

private lemma scheme_eval_compatibility_with_sigma (P : Spec (.of ℂ) ⟶ A.toOver.left)
    (hP : P ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ)) (a : F) :
    evaluate_section P ⊤ (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)) = σ a := by
  have ht : ⊤ ≤ P ⁻¹ᵁ ⊤ := by simp
  unfold evaluate_section
  simp only [ht, ↓reduceDIte]
  have e : P.appLE ⊤ ⊤ ht = P.appTop := P.appLE_eq_app
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫ P.appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = CommRingCat.ofHom σ := by
    rw [← Category.assoc A.toOver.hom.appTop, ← Scheme.Hom.comp_appTop, hP,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [e]
  have := congrArg (fun φ => φ.hom a) key
  simpa using this

private lemma converges_at_algebra_map (a : F) (V : Set (Fin n → ℂ)) :
    A.function_field_local_representability ψ (algebraMap F A.functionField_abelian_scheme_morphisms a) (fun _ => σ a) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a), rfl,
    fun z _ => ⟨le_top, ?_⟩⟩
  exact (A.scheme_eval_compatibility_with_sigma _ (Over.w (Additive.toMul (ψ z))) a).symm

private lemma function_field_local_representability.maps_to_zero {h : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.function_field_local_representability ψ 0 h V) : ∀ z ∈ V, h z = 0 := by
  obtain ⟨U, hU, s, hs, boolean_component_weight⟩ := hf
  have hs0 : s = 0 := A.toOver.left.germToFunctionField_injective U (by rw [hs, map_zero])
  intro z hz
  rw [(boolean_component_weight z hz).2, hs0, scheme_eval_zero]

end geometrically_integral_proper_over_spec

section Combination

variable {F : Type} [Field F] (A : geometrically_integral_proper_over_spec F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.morphism_group σ) {L : Type} [Field L] [Algebra F L] (i : L →+* ℂ) {d : ℕ}
  (b : Module.Basis (Fin d) F L) (V : Set (Fin n → ℂ))

private def is_representable_as_sum (φ : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (f : Fin d → A.functionField_abelian_scheme_morphisms) (h : Fin d → (Fin n → ℂ) → ℂ),
    (∀ l, A.function_field_local_representability ψ (f l) (h l) V) ∧ ∀ z ∈ V, φ z = ∑ l, i (b l) * h l z

variable {A ψ i b V}

private lemma is_representable_as_sum.congr {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : is_representable_as_sum A ψ i b V φ) (he : ∀ z ∈ V, φ z = φ' z) :
    is_representable_as_sum A ψ i b V φ' := by
  obtain ⟨f, h, hf, hφ⟩ := hφ
  exact ⟨f, h, hf, fun z hz => (he z hz).symm.trans (hφ z hz)⟩

private lemma scalar_multiple_representable (hσ : i.comp (algebraMap F L) = σ) {f : A.functionField_abelian_scheme_morphisms}
    {h : (Fin n → ℂ) → ℂ} (hf : A.function_field_local_representability ψ f h V) (a : L) :
    is_representable_as_sum A ψ i b V fun z => i a * h z := by
  refine ⟨fun l => algebraMap F _ (b.repr a l) * f, fun l z => σ (b.repr a l) * h z,
    fun l => A.bounded_function_product_abelian_scheme_morphisms ψ (A.converges_at_algebra_map ψ _ V) hf, fun z _ => ?_⟩
  dsimp only
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, map_mul, ← hσ, RingHom.comp_apply]
  ring

private lemma is_representable_as_sum.add {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : is_representable_as_sum A ψ i b V φ) (hφ' : is_representable_as_sum A ψ i b V φ') :
    is_representable_as_sum A ψ i b V fun z => φ z + φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', coroot_commutes_with_other_e⟩ := hφ'
  refine ⟨fun l => f l + f' l, fun l z => h l z + h' l z,
    fun l => A.bounded_function_sum ψ (hf l) (hf' l), fun z hz => ?_⟩
  dsimp only
  rw [he z hz, coroot_commutes_with_other_e z hz, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma zero_representable : is_representable_as_sum A ψ i b V fun _ => 0 := by
  have h0 := A.converges_at_algebra_map ψ (0 : F) V
  rw [map_zero, map_zero] at h0
  exact ⟨fun _ => 0, fun _ _ => 0, fun _ => h0, fun z _ => by simp⟩

private lemma representable_finset_sum {ι : Type} (s : Finset ι) {φ : ι → (Fin n → ℂ) → ℂ}
    (hφ : ∀ k ∈ s, is_representable_as_sum A ψ i b V (φ k)) :
    is_representable_as_sum A ψ i b V fun z => ∑ k ∈ s, φ k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_representable
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hφ k (Finset.mem_insert_of_mem hk))

private lemma is_representable_as_sum.mul (hσ : i.comp (algebraMap F L) = σ)
    {φ φ' : (Fin n → ℂ) → ℂ} (hφ : is_representable_as_sum A ψ i b V φ)
    (hφ' : is_representable_as_sum A ψ i b V φ') :
    is_representable_as_sum A ψ i b V fun z => φ z * φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', coroot_commutes_with_other_e⟩ := hφ'
  have hs : is_representable_as_sum A ψ i b V
      fun z => ∑ l, ∑ l', i (b l * b l') * (h l z * h' l' z) :=
    representable_finset_sum _ fun l _ => representable_finset_sum _ fun l' _ =>
      scalar_multiple_representable hσ (A.bounded_function_product_abelian_scheme_morphisms ψ (hf l) (hf' l')) _
  refine hs.congr fun z hz => ?_
  rw [he z hz, coroot_commutes_with_other_e z hz, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by rw [map_mul]; ring

private lemma special_function_representable (hσ : i.comp (algebraMap F L) = σ)
    {f : A.functionField_abelian_scheme_morphisms} {h : (Fin n → ℂ) → ℂ} (hf : A.function_field_local_representability ψ f h V) :
    is_representable_as_sum A ψ i b V h :=
  (scalar_multiple_representable hσ hf 1).congr fun z _ => by simp

private lemma constant_representable (hσ : i.comp (algebraMap F L) = σ) (a : L) :
    is_representable_as_sum A ψ i b V fun _ => i a := by
  have h1 := A.converges_at_algebra_map ψ (1 : F) V
  rw [map_one, map_one] at h1
  exact (scalar_multiple_representable hσ h1 a).congr fun z _ => by simp

private lemma mv_polynomial_eval_representable (hσ : i.comp (algebraMap F L) = σ) {ι : Type}
    {r : ι → (Fin n → ℂ) → ℂ} (hr : ∀ c, is_representable_as_sum A ψ i b V (r c))
    (Q : MvPolynomial ι L) :
    is_representable_as_sum A ψ i b V fun z => eval₂ i (fun c => r c z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using constant_representable hσ a
  | add p q hp hq => simpa [eval₂_add] using hp.add hq
  | mul_X p c hp => simpa [eval₂_mul] using hp.mul hσ (hr c)

end Combination

section Theta

variable {g M : ℕ}

private lemma eval2_hom_comp {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P z =
      eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P := by
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P
  exact h

private lemma ideal_membership_iff_vanishing_gaussian_theta_transformations_6 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    P ∈ extended_vanishing_ideal L i τ M ↔ ∀ z, eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
  rw [extended_vanishing_ideal, RingHom.mem_ker, funext_iff]
  simp only [eval2_hom_comp, Pi.zero_apply]

private lemma eval2_differentiable {ι L : Type} [Field L] (i : L →+* ℂ) {r : ι → ℂ → ℂ}
    (hr : ∀ c, Differentiable ℂ (r c)) (Q : MvPolynomial ι L) :
    Differentiable ℂ fun t => eval₂ i (fun c => r c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact differentiable_const (i a)
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hr c)

private lemma vanishing_on_open_implies_everywhere_gaussian_theta_transformations_3 (has_deriv_at_smul_single : differentiability_of_periodic_function) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ)
    (Q : MvPolynomial (derivation_rank_kernel_structure g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V) {z₀ : Fin g → ℂ}
    (hz₀ : z₀ ∈ V) (h0 : ∀ z ∈ V, eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q = 0)
    (w : Fin g → ℂ) : eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) Q = 0 := by
  set φ : ℂ → ℂ := fun t => eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z₀ + t • (w - z₀)) c) Q
  have hφ : Differentiable ℂ φ :=
    eval2_differentiable i (fun c => has_deriv_at_smul_single g M τ hτ c z₀ (w - z₀)) Q
  have tendsto_line_to_z0 : Filter.Tendsto (fun t : ℂ => z₀ + t • (w - z₀)) (nhds 0) (nhds z₀) := by
    have hc : Continuous fun t : ℂ => z₀ + t • (w - z₀) := by fun_prop
    simpa using hc.tendsto 0
  have homogeneous_form_eval_diophantine_approximation_main_2 : φ =ᶠ[nhds 0] 0 :=
    (tendsto_line_to_z0.eventually (hV.mem_nhds hz₀)).mono fun t ht => h0 _ ht
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hφ.analyticAt t
  have hon := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) homogeneous_form_eval_diophantine_approximation_main_2 (Set.mem_univ 1)
  simpa [φ] using hon

private lemma homogeneous_eval2_scaling {ι L : Type} [Field L] (i : L →+* ℂ)
    {Q : MvPolynomial ι L} {e : ℕ} (hQ : Q.IsHomogeneous e) (a : ℂ) (x : ι → ℂ) :
    eval₂ i (fun c => a * x c) Q = a ^ e * eval₂ i x Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : ∑ c ∈ m.support, m c = e := by
    have := hQ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl fun c _ => mul_pow a (x c) (m c), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private lemma eval_one_when_dim_zero (hg : g = 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) : theta_series_with_shift_gaussian_theta_transformations_3 M τ z c = 1 := by
  subst hg
  simp [theta_series_with_shift_gaussian_theta_transformations_3, dotProduct, tsum_fintype]

end Theta

private lemma polynomial_linear_indep_decomposition {ι L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (Q : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L c) ∧
      (∀ k α, (Q k).coeff α ≠ 0 → P.coeff α ≠ 0) ∧ P = ∑ k, C (c k) * map i (Q k) := by
  classical
  let _ := i.toAlgebra
  set W : Submodule L ℂ := Submodule.span L ((fun α => P.coeff α) '' (↑P.support : Set (ι →₀ ℕ)))
  have : FiniteDimensional L W :=
    FiniteDimensional.span_of_finite L (P.support.finite_toSet.image _)
  have hmem : ∀ α, P.coeff α ∈ W := by
    intro α
    by_cases h : P.coeff α = 0
    · rw [h]; exact W.zero_mem
    · exact Submodule.subset_span ⟨α, by simpa [mem_support_iff] using h, rfl⟩
  set c := Module.finBasis L W
  set κ : (ι →₀ ℕ) → Fin (Module.finrank L W) → L := fun α => c.repr ⟨P.coeff α, hmem α⟩
  have hκ : ∀ α k, κ α k ≠ 0 → P.coeff α ≠ 0 := by
    intro α k h hc
    apply h
    have h0 : (⟨P.coeff α, hmem α⟩ : W) = 0 := Subtype.ext hc
    simp [κ, h0]
  set Q : Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun k => ∑ α ∈ P.support, monomial α (κ α k)
  have hQ : ∀ k β, (Q k).coeff β = κ β k := by
    intro k β
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hκ β k (Ne.symm h'))
  refine ⟨Module.finrank L W, fun k => c k, Q, ?_, ?_, ?_⟩
  · exact c.linearIndependent.map' W.subtype W.ker_subtype
  · intro k α h
    rw [hQ] at h
    exact hκ α k h
  · ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map]
    have hs := congrArg Subtype.val (c.sum_repr ⟨P.coeff α, hmem α⟩)
    rw [Submodule.coe_sum] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm, hQ]

private lemma linear_independence_transfer_gaussian_theta_transformations {F L : Type} [Field F] [Field L] [Algebra F L]
    (i : L →+* ℂ) {σ : F →+* ℂ} (hσ : i.comp (algebraMap F L) = σ) {d m : ℕ}
    (b : Module.Basis (Fin d) F L) {c : Fin m → ℂ}
    (hc : letI := i.toAlgebra; LinearIndependent L c) :
    letI := σ.toAlgebra; LinearIndependent F fun p : Fin d × Fin m => i (b p.1) * c p.2 := by
  let _ := i.toAlgebra
  let _ := σ.toAlgebra
  have : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [RingHom.algebraMap_toAlgebra, ← hσ, RingHom.comp_apply]
  have h := linearIndependent_smul b.linearIndependent hc
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h

private lemma geometrically_integral_proper_over_spec.function_field_local_representability.mono {F : Type} [Field F] {A : geometrically_integral_proper_over_spec F}
    {σ : F →+* ℂ} {n : ℕ} {ψ : (Fin n → ℂ) → A.morphism_group σ} {f : A.functionField_abelian_scheme_morphisms}
    {h : (Fin n → ℂ) → ℂ} {V W : Set (Fin n → ℂ)} (hf : A.function_field_local_representability ψ f h V) (hW : W ⊆ V) :
    A.function_field_local_representability ψ f h W := by
  obtain ⟨U, hU, s, hs, boolean_component_weight⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => boolean_component_weight z (hW hz)⟩

private lemma common_open_subset_exists {ι E : Type} [TopologicalSpace E] [Finite ι]
    (D : ι → Set E → Prop) (hmono : ∀ c V W, W ⊆ V → D c V → D c W)
    (hex : ∀ c V₀, IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ D c V)
    {V₀ : Set E} (v_bound : IsOpen V₀) (kernel_nonzero : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c, D c V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c ∈ s, D c V by
    obtain ⟨V, h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨V, h1, h2, h3, fun c => h4 c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨V₀, subset_rfl, v_bound, kernel_nonzero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨V, hV, hVo, h_cover_6, hD⟩ := ih
    obtain ⟨W, hW, h_is_open_w, term_unhnmm, algebra_map_prod⟩ := hex a V hVo h_cover_6
    refine ⟨W, hW.trans hV, h_is_open_w, term_unhnmm, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact algebra_map_prod
    · exact hmono c V W hW (hD c hc)

private lemma polynomial_ideal_membership_via_w_function {F : Type} [Field F] {A : geometrically_integral_proper_over_spec F} {σ : F →+* ℂ}
    {ψ : (Fin A.dim → ℂ) → A.morphism_group σ} {L : Type} [Field L] [Algebra F L] {i : L →+* ℂ}
    (hσ : i.comp (algebraMap F L) = σ) {d : ℕ} {b : Module.Basis (Fin d) F L} {M : ℕ}
    (hM : 0 < M) {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ} (sym_implies : symmetric_positive_definite_imag Ω)
    (has_deriv_at_smul_single : differentiability_of_periodic_function)
    (hdisj : ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField_abelian_scheme_morphisms)
      (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) → (∀ k, A.function_field_local_representability ψ (f k) (h k) V) →
      (∀ z ∈ V, ∑ k, c k * h k z = 0) → ∀ k, f k = 0)
    {V : Set (Fin A.dim → ℂ)} (hVo : IsOpen V) (h_cover_6 : V.Nonempty)
    (hr : ∀ c, is_representable_as_sum A ψ i b V fun z => normalized_theta_ratio_gaussian_theta_transformations hM Ω c z)
    {P : MvPolynomial (derivation_rank_kernel_structure A.dim M) ℂ} (hP : P ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) Ω M)
    (w : (Fin A.dim → ℂ) → ℂ) (hw : ∀ z ∈ V, w z ≠ 0)
    (homogeneous_scaling_identity : ∀ Q : MvPolynomial (derivation_rank_kernel_structure A.dim M) L, (∀ α, Q.coeff α ≠ 0 → P.coeff α ≠ 0) →
      ∀ z ∈ V, eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) Q =
        w z * eval₂ i (fun c => normalized_theta_ratio_gaussian_theta_transformations hM Ω c z) Q) :
    P ∈ Ideal.map (MvPolynomial.map i) (extended_vanishing_ideal L i Ω M) := by
  obtain ⟨m, c, Q, hc, hsupp, h_poly_decomp_2⟩ := polynomial_linear_indep_decomposition i P
  have derivation_comb_zero : ∀ k, is_representable_as_sum A ψ i b V
      fun z => eval₂ i (fun c => normalized_theta_ratio_gaussian_theta_transformations hM Ω c z) (Q k) :=
    fun k => mv_polynomial_eval_representable hσ hr (Q k)
  choose G H hGH h_nonneg_13 using derivation_comb_zero
  have h_nonneg_13 : ∀ k, ∀ z ∈ V, eval₂ i (fun c => normalized_theta_ratio_gaussian_theta_transformations hM Ω c z) (Q k) =
      ∑ l, i (b l) * H k l z := h_nonneg_13
  have hrel : ∀ z, ∑ k, c k * eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) (Q k) = 0 := by
    intro z
    have h := (ideal_membership_iff_vanishing_gaussian_theta_transformations_6 _ _ _).1 hP z
    rw [h_poly_decomp_2] at h
    simpa [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map] using h
  have hsum : ∀ z ∈ V, ∑ p : Fin d × Fin m, i (b p.1) * c p.2 * H p.2 p.1 z = 0 := by
    intro z hz
    have h1 : ∑ k, c k * (w z * ∑ l, i (b l) * H k l z) = 0 := by
      rw [← hrel z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [homogeneous_scaling_identity (Q k) (hsupp k) z hz, h_nonneg_13 k z hz]
    have h2 : w z * ∑ k, c k * ∑ l, i (b l) * H k l z = 0 := by
      rw [Finset.mul_sum, ← h1]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := (mul_eq_zero.mp h2).resolve_left (hw z hz)
    rw [← h3, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ k l, G k l = 0 := by
    intro k l
    let _ := σ.toAlgebra
    have h_linear_map_3 := (linear_independence_transfer_gaussian_theta_transformations i hσ b hc).comp _ finProdFinEquiv.symm.injective
    have := hdisj (d * m) (fun j => i (b (finProdFinEquiv.symm j).1) * c (finProdFinEquiv.symm j).2)
      (fun j => G (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)
      (fun j => H (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1) V hVo h_cover_6 h_linear_map_3
      (fun j => hGH _ _)
      (fun z hz => (finProdFinEquiv.symm.sum_comp
        (fun p => i (b p.1) * c p.2 * H p.2 p.1 z)).trans (hsum z hz))
      (finProdFinEquiv (l, k))
    simpa using this
  have h_homogeneous_in_set : ∀ k, ∀ z ∈ V, eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z c) (Q k) = 0 := by
    intro k z hz
    rw [homogeneous_scaling_identity (Q k) (hsupp k) z hz, h_nonneg_13 k z hz]
    have hH : ∀ l, H k l z = 0 := fun l =>
      geometrically_integral_proper_over_spec.function_field_local_representability.maps_to_zero A ψ (house_zero_eq_zero_house_function_and_theta_polynomials k l ▸ hGH k l) z hz
    simp [hH]
  obtain ⟨z₀, hz₀⟩ := h_cover_6
  have hQ : ∀ k, Q k ∈ extended_vanishing_ideal L i Ω M := fun k =>
    (ideal_membership_iff_vanishing_gaussian_theta_transformations_6 _ _ _).2 (vanishing_on_open_implies_everywhere_gaussian_theta_transformations_3 has_deriv_at_smul_single i sym_implies (Q k) hVo hz₀ (h_homogeneous_in_set k))
  rw [h_poly_decomp_2]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hQ k))

public theorem main_implication_chain_two_gaussian_theta_transformations_2 : main_implication_chain_two_gaussian_theta_transformations_3 := by
  intro has_deriv_at_smul_single hhom h_intro_var_30 log_height_rational_bound _ M hM z_sub_x_ne_zero K _ A σ Ω U t u N sym_implies hA L _ _ _ j i y hσ hy h_g_d_c
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap, ideal_membership_iff_vanishing_gaussian_theta_transformations_6]
    rw [ideal_membership_iff_vanishing_gaussian_theta_transformations_6] at hP
    intro z
    simpa [eval₂_map] using hP z
  · intro P hP
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have hcont : Continuous fun z => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z (zero_cocycle hM) :=
      (gaussian_integral_analysis.differentiability_of_complex_matrix_function sym_implies.2 _).continuous
    obtain ⟨z₁, hz₁⟩ := nonvanishing_of_period_matrix_gaussian_theta_transformations_3 A.dim M Ω sym_implies (zero_cocycle hM)
    have v_bound : IsOpen {z | theta_series_with_shift_gaussian_theta_transformations_3 M Ω z (zero_cocycle hM) ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    obtain ⟨V, h_v_mem, hVo, h_cover_6, hD⟩ := common_open_subset_exists
      (fun c V => ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField_abelian_scheme_morphisms)
        (h : Fin n → (Fin A.dim → ℂ) → ℂ), (∀ k, A.function_field_local_representability (A.scaled_period_map u N M) (f k) (h k) V) ∧
        ∀ z ∈ V, normalized_theta_ratio_gaussian_theta_transformations hM Ω c z = ∑ k, i (a k) * h k z)
      (fun c V W hW ⟨n, a, f, h, hf, he⟩ =>
        ⟨n, a, f, h, fun k => (hf k).mono hW, fun z hz => he z (hW hz)⟩)
      (fun c V₀ ho kernel_nonzero => by
        obtain ⟨n, a, f, cubic_diophantine_bound_for_helper_fn⟩ := log_height_rational_bound M hM z_sub_x_ne_zero K A σ Ω U t u N sym_implies hA L j i y hσ hy h_g_d_c c
        obtain ⟨h, V, hV, hVo, h_cover_6, hf, he⟩ := cubic_diophantine_bound_for_helper_fn V₀ ho kernel_nonzero
        exact ⟨V, hV, hVo, h_cover_6, n, a, f, h, hf, he⟩)
      v_bound ⟨z₁, hz₁⟩
    have hr : ∀ c, is_representable_as_sum A (A.scaled_period_map u N M) i (Module.finBasis K L) V
        fun z => normalized_theta_ratio_gaussian_theta_transformations hM Ω c z := by
      intro c
      obtain ⟨n, a, f, h, hf, he⟩ := hD c
      exact (representable_finset_sum Finset.univ fun k _ =>
        scalar_multiple_representable hσ (hf k) (a k)).congr fun z hz => (he z hz).symm
    have hdisj := (h_intro_var_30 _ A σ U t u N M hM hA.1 hA.2.1).2.2
    have hθ : ∀ z ∈ V, theta_series_with_shift_gaussian_theta_transformations_3 M Ω z (zero_cocycle hM) ≠ 0 := fun z hz => h_v_mem hz
    rcases Nat.eq_zero_or_pos A.dim with hg | hg
    · refine polynomial_ideal_membership_via_w_function hσ hM sym_implies has_deriv_at_smul_single hdisj hVo h_cover_6 hr hP (fun _ => 1)
        (fun _ _ => one_ne_zero) fun Q _ z _ => ?_
      simp only [normalized_theta_ratio_gaussian_theta_transformations, eval_one_when_dim_zero hg, div_one, one_mul]
    · rw [← sum_homogeneousComponent P]
      refine Ideal.sum_mem _ fun e _ => ?_
      refine polynomial_ideal_membership_via_w_function hσ hM sym_implies has_deriv_at_smul_single hdisj hVo h_cover_6 hr
        (hhom A.dim M hg ℂ (RingHom.id ℂ) Ω sym_implies P hP e)
        (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M Ω z (zero_cocycle hM) ^ e)
        (fun z hz => pow_ne_zero _ (hθ z hz)) fun Q hQ z hz => ?_
      have log_height_bound_3 : Q.IsHomogeneous e := fun α hα =>
        homogeneousComponent_isHomogeneous e P (hQ α hα)
      rw [← homogeneous_eval2_scaling i log_height_bound_3]
      congr 1
      funext c
      rw [normalized_theta_ratio_gaussian_theta_transformations, mul_div_cancel₀ _ (hθ z hz)]

end bounded_height_framework.gaussian_theta_transformations
