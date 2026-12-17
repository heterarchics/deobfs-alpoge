import Proofs.witt_vector_filtration_5

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

variable {p : ℕ} [Fact p.Prime]

private theorem witt_truncate_eq_iff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  refine ⟨fun h j hj => ?_, fun h => TruncatedWittVector.ext fun i => ?_⟩
  · simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  · simpa only [WittVector.coeff_truncate] using h i i.2

private theorem map_rename_eq_rename_map {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]) (by rintro (v | v) <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous])
  exact RingHom.congr_fun h P

private theorem witt_vector_truncate_of_witt_poly {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P) = WittVector.truncate n (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x' P) :=
        by
  have e : (WittVector.truncate n).comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) =
      (WittVector.truncate n).comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x') :=
    MvPolynomial.ringHom_ext
        (fun a => by simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]) (by rintro (v | v) <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, h])
  exact RingHom.congr_fun e P

private theorem witt_vector_division_truncation {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (iterated_deriv_eq : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  apply ((WittVector.isUnit_of_coeff_zero_ne_zero d hd).map (WittVector.truncate n)).mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, iterated_deriv_eq]

private theorem witt_vector_map_algebra_compat {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_vector_poly_map_algebra_compat {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
        (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [map_rename_eq_rename_map]
  simp only [witt_vector_map_algebra_compat]

private theorem witt_poly_degree_zero_coeff {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    polynomial_eval_via_hom c x 0 a = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (a.coeff 0) := by
  rw [polynomial_eval_via_hom, Polynomial.eval₂_at_zero]

omit [Fact p.Prime] in
private theorem ev_witt_truncation_invariant {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : witt_vector_family p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : computable_with_exp_bound K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : tree_node_tree_pullback_submodule dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem ev_witt_map_commutes {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : witt_vector_family p ι B) (Q : computable_with_exp_bound K dep) :
    ev K dep (witt_vector_family.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, witt_vector_family.map, WittVector.map_coeff]

omit [Fact p.Prime] in
private theorem ev_witt_X_is_coeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : witt_vector_family p ι S) (v : tree_node_tree_pullback_submodule dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
private theorem ev_teichmuller_id {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : computable_with_exp_bound K dep) :
    ev K dep (teichm_ller_lift p dep K) Q = Q := by
  have h : (fun v : tree_node_tree_pullback_submodule dep => (teichm_ller_lift p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [teichm_ller_lift, v.2]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_witt_map_eval_commute {γ ι : Type} (n : ℕ)
    (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {S : Type} [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (x : witt_vector_family p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) x : _ →+* S)
        (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map
            (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n)) (c g))
          (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) P)) := by
  rw [witt_vector_poly_map_algebra_compat]
  refine witt_vector_truncate_of_witt_poly n _ (fun l => witt_truncate_eq_iff.2 fun j hj => ?_) P
  simpa [WittVector.map_coeff, teichm_ller_lift, hj] using
    (ev_witt_X_is_coeff (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem eval_map_with_constants : jacobian_valuation_substitution := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨entrywise_differentiability_quadratic_form_factorization, hdU⟩ : ∃ d : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n),
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map
          (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ ⊕ ν => n)) (c g))
        (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (σ ⊕ ν) S) :
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
          (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x entrywise_differentiability_quadratic_form_factorization := by
    rw [witt_truncate_eq_iff.1 (truncate_witt_map_eval_commute n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : entrywise_differentiability_quadratic_form_factorization = 0
  · refine ⟨0, Submodule.zero_mem _, fun S _ _ _ x Θ β Z hD => absurd ?_ hD⟩
    rw [hD0 S x, h0, map_zero]
  have house_pow_le_pow_house := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away entrywise_differentiability_quadratic_form_factorization) := IsLocalization.isDomain_localization house_pow_le_pow_house
  have : CharP (Localization.Away entrywise_differentiability_quadratic_form_factorization) p :=
    charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away entrywise_differentiability_quadratic_form_factorization)).injective p
  let i₀ := IsScalarTower.toAlgHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ ⊕ ν => n)
    (Localization.Away entrywise_differentiability_quadratic_form_factorization)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away entrywise_differentiability_quadratic_form_factorization) house_pow_le_pow_house
  let x₀ : witt_vector_family p (σ ⊕ ν) (Localization.Away entrywise_differentiability_quadratic_form_factorization) :=
    witt_vector_family.map (i₀ : _ →+* _) (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  let c₀ := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away entrywise_differentiability_quadratic_form_factorization)) (c g)
  have coeff_zero_eq_2 : (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ 𝒜.D).coeff 0 = i₀ entrywise_differentiability_quadratic_form_factorization := by
    have e := congrArg (WittVector.coeff · 0)
      (witt_vector_poly_map_algebra_compat i₀ c (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜.D)
    simp only [WittVector.map_coeff, hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ entrywise_differentiability_quadratic_form_factorization) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away entrywise_differentiability_quadratic_form_factorization) entrywise_differentiability_quadratic_form_factorization
  let u := WittVector.mkUnit (a := hu.unit) (A := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ 𝒜.D)
    (by rw [coeff_zero_eq_2, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away entrywise_differentiability_quadratic_form_factorization)) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ 𝒜.D :=
    WittVector.coe_mkUnit _
  let Z₀ : witt_vector_family p ζ (Localization.Away entrywise_differentiability_quadratic_form_factorization) := fun i =>
    ↑u⁻¹ * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away entrywise_differentiability_quadratic_form_factorization) :=
    ↑u⁻¹ * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((𝒜.β f).coeff 0)
  have zero_set_exists (i : ζ) : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ 𝒜.D * Z₀ i = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((𝒜.z f i).coeff 0) :=
      by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ 𝒜.D * β₀ = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization))
  let ι₀ : Localization.Away entrywise_differentiability_quadratic_form_factorization →+* Ω₀ :=
    (algebraMap (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)) Ω₀).comp
      (algebraMap (Localization.Away entrywise_differentiability_quadratic_form_factorization) (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)))
  have h_injective_3 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away entrywise_differentiability_quadratic_form_factorization) (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)))
  let alg : Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω₀ :=
    (ι₀.comp (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away entrywise_differentiability_quadratic_form_factorization))).toAlgebra
  let j₀ : Localization.Away entrywise_differentiability_quadratic_form_factorization →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω₀ :=
    { ι₀ with commutes' := fun _ => rfl }
  have eval_split_vars_hom_map (P) : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω₀) (c g))
      (witt_vector_family.map (j₀ : _ →+* Ω₀) x₀) P =
        WittVector.map (j₀ : _ →+* Ω₀) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ P) :=
    (witt_vector_poly_map_algebra_compat j₀ c x₀ P).symm
  have homogeneous_form_eval_diophantine_approximation_main_2 (Q) :
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) (witt_vector_family.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    rw [ev_witt_map_commutes]
    change j₀ (ev _ _ (witt_vector_family.map (i₀ : _ →+* _) (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) Q) =
      _
    rw [ev_witt_map_commutes, ev_teichmuller_id]
  have hinj : Function.Injective
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) (witt_vector_family.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (h_injective_3 ((homogeneous_form_eval_diophantine_approximation_main_2 a).symm.trans (hab.trans (homogeneous_form_eval_diophantine_approximation_main_2 b))))
  have h_image_subset : (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω₀) (c g))
      (witt_vector_family.map (j₀ : _ →+* Ω₀) x₀) 𝒜.D).coeff 0 ≠ 0 := by
    rw [eval_split_vars_hom_map, WittVector.map_coeff, coeff_zero_eq_2]
    exact fun h => hu.ne_zero (h_injective_3 (h.trans (map_zero ι₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (witt_vector_family.map (j₀ : _ →+* Ω₀) x₀)
    (WittVector.map (j₀ : _ →+* Ω₀) β₀) (witt_vector_family.map (j₀ : _ →+* Ω₀) Z₀) hinj h_image_subset
    (fun i => by rw [witt_poly_degree_zero_coeff, eval_split_vars_hom_map, eval_split_vars_hom_map, ← zero_set_exists i, map_mul]; rfl)
    (by rw [witt_poly_degree_zero_coeff, eval_split_vars_hom_map, eval_split_vars_hom_map, ← hβ₀, ← map_mul])
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ => n) Z₀ R := by
    apply (show Function.Injective j₀ from h_injective_3)
    have e₁ := ev_witt_map_commutes (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := ev_witt_map_commutes (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, fun S _ _ _ x Θ β Z hD h_root_exist morphism_evaluation_at_points hβ => ?_⟩
  rw [hW, polynomial_eval_via_hom, Polynomial.eval₂_X] at h_root_exist
  subst h_root_exist
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  let eval_prob_indep := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x
  have hφ : eval_prob_indep entrywise_differentiability_quadratic_form_factorization ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away entrywise_differentiability_quadratic_form_factorization →+* S :=
    IsLocalization.lift (M := Submonoid.powers entrywise_differentiability_quadratic_form_factorization) (g := (eval_prob_indep : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ (a) : ψ (algebraMap _ (Localization.Away entrywise_differentiability_quadratic_form_factorization) a) = eval_prob_indep a := IsLocalization.lift_eq _ a
  let psi_def : Localization.Away entrywise_differentiability_quadratic_form_factorization →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S :=
    { ψ with
      commutes' := fun r => by
        change ψ (algebraMap _ _ r) = _
        rw [IsScalarTower.algebraMap_apply (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ ⊕ ν => n), hψ]
        exact eval_prob_indep.commutes r }
  have hx (l) :
      WittVector.truncate n (x l) = WittVector.truncate n (witt_vector_family.map (psi_def : _ →+* S) x₀ l) := by
    refine witt_truncate_eq_iff.2 fun j hj => ?_
    have huni : (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [teichm_ller_lift, hj]
    change _ = psi_def (i₀ ((teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j))
    rw [huni]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ev_witt_X_is_coeff (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have pred_trace (P) : WittVector.truncate n
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (psi_def : _ →+* S) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ P)) := by
    rw [witt_vector_poly_map_algebra_compat]
    exact witt_vector_truncate_of_witt_poly n _ hx P
  have hZS (i) : WittVector.truncate n (Z i) =
      WittVector.truncate n (WittVector.map (psi_def : _ →+* S) (Z₀ i)) :=
    witt_vector_division_truncation n hD (pred_trace 𝒜.D) (pred_trace _) ((morphism_evaluation_at_points i).trans (witt_poly_degree_zero_coeff _ _ _))
      (by rw [← map_mul, zero_set_exists i])
  have analytic_section_result :
      WittVector.truncate n β = WittVector.truncate n (WittVector.map (psi_def : _ →+* S) β₀) :=
    witt_vector_division_truncation n hD (pred_trace 𝒜.D) (pred_trace _) (hβ.trans (witt_poly_degree_zero_coeff _ _ _))
      (by rw [← map_mul, hβ₀])
  have e := congrArg psi_def hE
  rw [map_mul, map_pow, ← ev_witt_map_commutes (fun _ : σ => n) psi_def, ← ev_witt_map_commutes (fun _ : ζ => n) psi_def] at e
  rw [witt_truncate_eq_iff.1 analytic_section_result 0 hn,
    ev_witt_truncation_invariant (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l j hj => witt_truncate_eq_iff.1 (hx (.inl l)) j hj),
    ev_witt_truncation_invariant (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i j hj => witt_truncate_eq_iff.1 (hZS i) j hj)]
  exact e

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
