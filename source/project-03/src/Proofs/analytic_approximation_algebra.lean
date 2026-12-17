module
public import Proofs.poly_ideal_vanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

section Matching

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {A : geometrically_integral_proper_over_spec K} {σ : K →+* ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {τ : Matrix (Fin A.dim) (Fin A.dim) ℂ} [(extended_vanishing_ideal L i τ M).IsPrime]
  {ψ : (Fin A.dim → ℂ) → A.morphism_group σ}

variable (M A i τ ψ) in
def analytic_approximation (f : A.functionField_abelian_scheme_morphisms) (x : fraction_ring_of_prime_ideal M L i τ) : Prop :=
  ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
    ∃ h : (Fin A.dim → ℂ) → ℂ, A.function_field_local_representability ψ f h V ∧ represents_as_rational_function M i τ x h V

variable {f f' : A.functionField_abelian_scheme_morphisms} {x x' : fraction_ring_of_prime_ideal M L i τ}

theorem analytic_approximation.eq (has_deriv_at_smul_single : differentiability_of_periodic_function) (hτ : symmetric_positive_definite_imag τ)
    (hx : analytic_approximation M A i τ ψ f x) (hx' : analytic_approximation M A i τ ψ f x') : x = x' := by
  obtain ⟨V, -, hV, kernel_nonzero, h, hf, hc⟩ := hx Set.univ isOpen_univ Set.univ_nonempty
  obtain ⟨V', h_v'_property, hV', hne', h', hf', hc'⟩ := hx' V hV kernel_nonzero
  exact ((hc.mono h_v'_property).congr ((hf.mono A ψ h_v'_property).unique_2 A ψ hf')).eq has_deriv_at_smul_single hτ hV' hne' hc'

theorem analytic_approximation.add (hx : analytic_approximation M A i τ ψ f x) (hx' : analytic_approximation M A i τ ψ f' x') :
    analytic_approximation M A i τ ψ (f + f') (x + x') := by
  intro V₀ v_bound h_t0_bound
  obtain ⟨V, h_v_mem, hV, kernel_nonzero, h, hf, hc⟩ := hx V₀ v_bound h_t0_bound
  obtain ⟨V', h_v'_property, hV', hne', h', hf', hc'⟩ := hx' V hV kernel_nonzero
  exact ⟨V', h_v'_property.trans h_v_mem, hV', hne', h + h', (hf.mono A ψ h_v'_property).add A ψ hf',
    (hc.mono h_v'_property).add hne' hc'⟩

theorem analytic_approximation.mul (hx : analytic_approximation M A i τ ψ f x) (hx' : analytic_approximation M A i τ ψ f' x') :
    analytic_approximation M A i τ ψ (f * f') (x * x') := by
  intro V₀ v_bound h_t0_bound
  obtain ⟨V, h_v_mem, hV, kernel_nonzero, h, hf, hc⟩ := hx V₀ v_bound h_t0_bound
  obtain ⟨V', h_v'_property, hV', hne', h', hf', hc'⟩ := hx' V hV kernel_nonzero
  exact ⟨V', h_v'_property.trans h_v_mem, hV', hne', h * h', (hf.mono A ψ h_v'_property).mul A ψ hf',
    (hc.mono h_v'_property).mul hc'⟩

theorem analytic_approximation_algebra_map [Algebra K L] (h_comp_eq : i.comp (algebraMap K L) = σ) (k : K) :
    analytic_approximation M A i τ ψ (algebraMap K A.functionField_abelian_scheme_morphisms k) (algebraMap L _ (algebraMap K L k)) :=
  fun V₀ v_bound h_t0_bound => ⟨V₀, subset_rfl, v_bound, h_t0_bound, fun _ => σ k, A.converges_at_algebra_map ψ k V₀,
    (algebra_map_represents_constant M i τ (algebraMap K L k) V₀).congr fun z _ => by rw [← h_comp_eq]; rfl⟩

theorem analytic_approximation.loc_finite_support : ∀ (m : ℕ) (f : Fin m → A.functionField_abelian_scheme_morphisms)
    (x : Fin m → fraction_ring_of_prime_ideal M L i τ), (∀ k, analytic_approximation M A i τ ψ (f k) (x k)) →
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin m → (Fin A.dim → ℂ) → ℂ,
        ∀ k, A.function_field_local_representability ψ (f k) (h k) V ∧ represents_as_rational_function M i τ (x k) (h k) V := by
  intro m
  induction m with
  | zero =>
    intro f x _ V₀ v_bound h_t0_bound
    exact ⟨V₀, subset_rfl, v_bound, h_t0_bound, fun _ _ => 0, fun k => k.elim0⟩
  | succ m ih =>
    intro f x hx V₀ v_bound h_t0_bound
    obtain ⟨V, h_v_mem, hV, kernel_nonzero, h, hh⟩ :=
      ih (fun k => f k.castSucc) (fun k => x k.castSucc) (fun k => hx _) V₀ v_bound h_t0_bound
    obtain ⟨V', h_v'_property, hV', hne', h', hf', hc'⟩ := hx (Fin.last m) V hV kernel_nonzero
    refine ⟨V', h_v'_property.trans h_v_mem, hV', hne', Fin.lastCases h' h, fun k => ?_⟩
    induction k using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using ⟨hf', hc'⟩
    | cast k =>
      simpa only [Fin.lastCases_castSucc] using ⟨(hh k).1.mono A ψ h_v'_property, (hh k).2.mono h_v'_property⟩

variable (M A i τ ψ) in
def representable_by_analytic_approximation (x : fraction_ring_of_prime_ideal M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField_abelian_scheme_morphisms),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.function_field_local_representability ψ (f k) (h k) V) ∧
        represents_as_rational_function M i τ x (fun z => ∑ k, i (a k) * h k z) V

theorem algebra_map_is_representable (ℓ : L) : representable_by_analytic_approximation M A i τ ψ (algebraMap L _ ℓ) :=
  ⟨1, fun _ => ℓ, fun _ => 1, fun V₀ v_bound h_t0_bound => ⟨V₀, subset_rfl, v_bound, h_t0_bound, fun _ _ => 1,
    fun _ => by simpa using A.converges_at_algebra_map ψ (1 : K) V₀,
    (algebra_map_represents_constant M i τ ℓ V₀).congr fun z _ => by simp⟩⟩

theorem representable_by_analytic_approximation.add (hx : representable_by_analytic_approximation M A i τ ψ x) (hx' : representable_by_analytic_approximation M A i τ ψ x') :
    representable_by_analytic_approximation M A i τ ψ (x + x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  refine ⟨n + m, Fin.append a a', Fin.append f f', fun V₀ v_bound h_t0_bound => ?_⟩
  obtain ⟨V, h_v_mem, hV, kernel_nonzero, h, hh, hc⟩ := hf V₀ v_bound h_t0_bound
  obtain ⟨V', h_v'_property, hV', hne', h', hh', hc'⟩ := hf' V hV kernel_nonzero
  refine ⟨V', h_v'_property.trans h_v_mem, hV', hne', Fin.append h h', fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left k => simpa using (hh k).mono A ψ h_v'_property
    | right k => simpa using hh' k
  · refine ((hc.mono h_v'_property).add hne' hc').congr fun z _ => ?_
    simp [Fin.sum_univ_add]

theorem representable_by_analytic_approximation.mul (hx : representable_by_analytic_approximation M A i τ ψ x) (hx' : representable_by_analytic_approximation M A i τ ψ x') :
    representable_by_analytic_approximation M A i τ ψ (x * x') := by
  obtain ⟨n, a, f, hf⟩ := hx
  obtain ⟨m, a', f', hf'⟩ := hx'
  let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  refine ⟨n * m, fun q => a (e.symm q).1 * a' (e.symm q).2,
    fun q => f (e.symm q).1 * f' (e.symm q).2, fun V₀ v_bound h_t0_bound => ?_⟩
  obtain ⟨V, h_v_mem, hV, kernel_nonzero, h, hh, hc⟩ := hf V₀ v_bound h_t0_bound
  obtain ⟨V', h_v'_property, hV', hne', h', hh', hc'⟩ := hf' V hV kernel_nonzero
  refine ⟨V', h_v'_property.trans h_v_mem, hV', hne', fun q z => h (e.symm q).1 z * h' (e.symm q).2 z,
    fun q => ((hh _).mono A ψ h_v'_property).mul A ψ (hh' _), ?_⟩
  refine ((hc.mono h_v'_property).mul hc').congr fun z _ => ?_
  show (∑ k, i (a k) * h k z) * (∑ l, i (a' l) * h' l z) =
    ∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)
  rw [show (∑ q, i (a (e.symm q).1 * a' (e.symm q).2) * (h (e.symm q).1 z * h' (e.symm q).2 z)) =
      ∑ p : Fin n × Fin m, i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z) from
    e.symm.sum_comp (fun p : Fin n × Fin m => i (a p.1 * a' p.2) * (h p.1 z * h' p.2 z)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring

theorem representable_multivariate_polynomial_eval {r : derivation_rank_kernel_structure A.dim M → fraction_ring_of_prime_ideal M L i τ}
    (hr : ∀ c, representable_by_analytic_approximation M A i τ ψ (r c)) (P : MvPolynomial (derivation_rank_kernel_structure A.dim M) L) :
    representable_by_analytic_approximation M A i τ ψ (aeval r P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using algebra_map_is_representable (M := M) (A := A) (i := i) (τ := τ) (ψ := ψ) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p c hp => simpa using hp.mul (hr c)

omit [(extended_vanishing_ideal L i τ M).IsPrime] in
theorem nonzero_on_open_set (has_deriv_at_smul_single : differentiability_of_periodic_function) (hτ : symmetric_positive_definite_imag τ)
    {Q : MvPolynomial (derivation_rank_kernel_structure A.dim M) L} (hQ : Q ∉ extended_vanishing_ideal L i τ M)
    {V₀ : Set (Fin A.dim → ℂ)} (v_bound : IsOpen V₀) (h_t0_bound : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, eval_multivariate_polynomial_gaussian_theta_transformations i τ M Q z ≠ 0 := by
  have hcont : Continuous (eval_multivariate_polynomial_gaussian_theta_transformations i τ M Q) :=
    (differentiable_mv_polynomial_eval (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)
      (fun c => gaussian_integral_analysis.differentiability_of_complex_matrix_function hτ.2 c) (map i Q)).continuous
  refine ⟨V₀ ∩ {z | eval_multivariate_polynomial_gaussian_theta_transformations i τ M Q z ≠ 0}, Set.inter_subset_left,
    v_bound.inter (isOpen_ne_fun hcont continuous_const), ?_, fun z hz => hz.2⟩
  by_contra hcon
  apply hQ
  refine ideal_membership_from_open_vanishing has_deriv_at_smul_single i hτ Q v_bound h_t0_bound fun z hz => ?_
  by_contra hz'
  exact hcon ⟨z, hz, hz'⟩

theorem quotient_of_representable_is_representable (has_deriv_at_smul_single : differentiability_of_periodic_function) (hτ : symmetric_positive_definite_imag τ) (hM : 0 < M)
    (h_ideal_membership_4 : X (zero_cocycle hM) ∉ extended_vanishing_ideal L i τ M) {c : derivation_rank_kernel_structure A.dim M}
    (weighted_monomial_function : ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField_abelian_scheme_morphisms),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
        ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧
          V.Nonempty ∧ (∀ k, A.function_field_local_representability ψ (f k) (h k) V) ∧
          ∀ z ∈ V, normalized_theta_ratio_gaussian_theta_transformations hM τ c z = ∑ k, i (a k) * h k z) :
    representable_by_analytic_approximation M A i τ ψ
      (quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ (X c) / quotient_to_fraction_ring_alg_hom_gaussian_theta_transformations_2 M L i τ (X (zero_cocycle hM))) := by
  obtain ⟨n, a, f, weighted_monomial_function⟩ := weighted_monomial_function
  refine ⟨n, a, f, fun V₀ v_bound h_t0_bound => ?_⟩
  obtain ⟨W, hw_nonzero_2, hW, hw_nonzero, h_w_nonneg⟩ := nonzero_on_open_set (A := A) has_deriv_at_smul_single hτ h_ideal_membership_4 v_bound h_t0_bound
  obtain ⟨h, V, hVW, hV, kernel_nonzero, hf, hrel⟩ := weighted_monomial_function W hW hw_nonzero
  refine ⟨V, hVW.trans hw_nonzero_2, hV, kernel_nonzero, h, hf, X c, X (zero_cocycle hM), rfl,
    fun z hz => ⟨h_w_nonneg z (hVW hz), ?_⟩⟩
  show ∑ k, i (a k) * h k z = _
  rw [← hrel z hz]
  simp [normalized_theta_ratio_gaussian_theta_transformations]

variable (M A i τ ψ) in
def simultaneous_analytic_representation {m : ℕ} (x : Fin m → fraction_ring_of_prime_ideal M L i τ) : Prop :=
  ∃ (n : ℕ) (a : Fin m → Fin n → L) (f : Fin n → A.functionField_abelian_scheme_morphisms),
    ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧
      ∃ h : Fin n → (Fin A.dim → ℂ) → ℂ, (∀ k, A.function_field_local_representability ψ (f k) (h k) V) ∧
        ∀ j, represents_as_rational_function M i τ (x j) (fun z => ∑ k, i (a j k) * h k z) V

theorem pointwise_eval_implies_global_bound : ∀ (m : ℕ) (x : Fin m → fraction_ring_of_prime_ideal M L i τ),
    (∀ j, representable_by_analytic_approximation M A i τ ψ (x j)) → simultaneous_analytic_representation M A i τ ψ x := by
  intro m
  induction m with
  | zero =>
    intro x _
    exact ⟨0, fun j => j.elim0, Fin.elim0, fun V₀ v_bound h_t0_bound =>
      ⟨V₀, subset_rfl, v_bound, h_t0_bound, Fin.elim0, fun k => k.elim0, fun j => j.elim0⟩⟩
  | succ m ih =>
    intro x hx
    obtain ⟨n, a, f, hf⟩ := ih (fun j => x j.castSucc) (fun j => hx _)
    obtain ⟨n', a', f', hf'⟩ := hx (Fin.last m)
    refine ⟨n + n', Fin.lastCases (Fin.append 0 a') (fun j => Fin.append (a j) 0),
      Fin.append f f', fun V₀ v_bound h_t0_bound => ?_⟩
    obtain ⟨V, h_v_mem, hV, kernel_nonzero, h, hh, hc⟩ := hf V₀ v_bound h_t0_bound
    obtain ⟨V', h_v'_property, hV', hne', h', hh', hc'⟩ := hf' V hV kernel_nonzero
    refine ⟨V', h_v'_property.trans h_v_mem, hV', hne', Fin.append h h', fun k => ?_, fun j => ?_⟩
    · induction k using Fin.addCases with
      | left k => simpa using (hh k).mono A ψ h_v'_property
      | right k => simpa using hh' k
    · induction j using Fin.lastCases with
      | last => exact hc'.congr fun z _ => by simp [Fin.sum_univ_add]
      | cast j => exact ((hc j).mono h_v'_property).congr fun z _ => by simp [Fin.sum_univ_add]

end Matching

theorem homogeneous_alg_eval_normalized {ι R F : Type} [Field R] [Field F] [Algebra R F]
    (ρ : MvPolynomial ι R →ₐ[R] F) {c₀ : ι} (h₀ : ρ (X c₀) ≠ 0) {P : MvPolynomial ι R} {e : ℕ}
    (hP : P.IsHomogeneous e) : ρ P / ρ (X c₀) ^ e = aeval (fun c => ρ (X c) / ρ (X c₀)) P := by
  have hρ : ρ P = aeval (fun c => ρ (X c)) P := by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  rw [hρ, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ k ∈ d.support, d k = e := by
    have := hP (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]

theorem simultaneous_linear_independent_decomposition {ι L : Type} [Field L] (i : L →+* ℂ) (P Q : MvPolynomial ι ℂ) {e : ℕ}
    (hP : P.IsHomogeneous e) (hQ : Q.IsHomogeneous e) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (good_pair_structure_good_pair_approximation good_poly : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L w) ∧ (∀ j, (good_pair_structure_good_pair_approximation j).IsHomogeneous e) ∧
      (∀ j, (good_poly j).IsHomogeneous e) ∧ (∀ x : ι → ℂ, eval x P = ∑ j, w j * eval x (map i (good_pair_structure_good_pair_approximation j))) ∧
      ∀ x : ι → ℂ, eval x Q = ∑ j, w j * eval x (map i (good_poly j)) := by
  letI := i.toAlgebra
  classical
  let S : Finset ℂ := P.support.image (fun s => P.coeff s) ∪
    Q.support.image (fun s => Q.coeff s)
  let W := Submodule.span L (S : Set ℂ)
  let place_log_bound := Module.finBasis L W
  let cf : ℂ → Fin (Module.finrank L W) → L := fun γ j => if hγ : γ ∈ W then place_log_bound.repr ⟨γ, hγ⟩ j else 0
  have hcf : ∀ γ ∈ W, γ = ∑ j, i (cf γ j) * (place_log_bound j : ℂ) := by
    intro γ hγ
    have := congrArg Subtype.val (place_log_bound.sum_repr ⟨γ, hγ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra] at this
    simp only [cf, dif_pos hγ]
    exact this.symm
  let mk : MvPolynomial ι ℂ → Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun R j => ∑ s ∈ R.support, monomial s (cf (R.coeff s) j)
  have main_conjunction_third_group_holds : ∀ R : MvPolynomial ι ℂ, R.IsHomogeneous e → ∀ j, (mk R j).IsHomogeneous e := by
    intro R hR j
    refine IsHomogeneous.sum _ _ _ fun s hs => ?_
    refine isHomogeneous_monomial _ ?_
    have := hR (mem_support_iff.1 hs)
    have h2 : ∑ k ∈ s.support, s k = e := by simpa [Finsupp.weight_apply, Finsupp.sum] using this
    exact h2
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ R : MvPolynomial ι ℂ, (∀ s ∈ R.support, R.coeff s ∈ W) →
      ∀ x : ι → ℂ, eval x R = ∑ j, (place_log_bound j : ℂ) * eval x (map i (mk R j)) := by
    intro R hR x
    simp only [mk, map_sum, map_monomial, eval_monomial, Finset.mul_sum]
    rw [Finset.sum_comm, eval_eq]
    refine Finset.sum_congr rfl fun s hs => ?_
    nth_rewrite 1 [hcf _ (hR s hs)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finsupp.prod]
    ring
  refine ⟨_, fun j => place_log_bound j, mk P, mk Q,
    place_log_bound.linearIndependent.map' W.subtype (Submodule.ker_subtype W), main_conjunction_third_group_holds P hP, main_conjunction_third_group_holds Q hQ,
    homogeneous_form_eval_diophantine_approximation_main_2 P fun s hs => Submodule.subset_span ?_, homogeneous_form_eval_diophantine_approximation_main_2 Q fun s hs => Submodule.subset_span ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)

theorem basis_repr_sum_exchange {K L : Type} [Field K] [Field L] [Algebra K L] {d : ℕ}
    (tower_function_growth_tower_construction : Module.Basis (Fin d) K L) (σ : K →+* ℂ) (i : L →+* ℂ)
    (h_comp_eq : i.comp (algebraMap K L) = σ) {n : ℕ} (a : Fin n → L) (H : Fin n → ℂ) :
    ∑ l, i (tower_function_growth_tower_construction l) * ∑ k, σ (tower_function_growth_tower_construction.repr (a k) l) * H k = ∑ k, i (a k) * H k := by
  have hig : ∀ k, i (a k) = ∑ l, σ (tower_function_growth_tower_construction.repr (a k) l) * i (tower_function_growth_tower_construction l) := by
    intro k
    conv_lhs => rw [← tower_function_growth_tower_construction.sum_repr (a k)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, ← h_comp_eq]
    rfl
  simp only [hig, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem linear_independent_of_coeff_vanishing {R N ι : Type} [Ring R] [AddCommGroup N]
    {_m : Module R N} [Fintype ι] {v : ι → N}
    (h : ∀ g : ι → R, ∑ k, g k • v k = 0 → ∀ k, g k = 0) : LinearIndependent R v :=
  (Fintype.linearIndependent_iff (R := R) (v := v)).2 h


end bounded_height_framework.gaussian_theta_transformations
