import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Proofs.homogeneous_polynomial_vanishing

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.witt_vector_poly_eval
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

def witt_sum_inl_inr {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : witt_vector_family p ι S) (Z : φ → witt_vector_family p ζ S)
    (β : φ → WittVector p S) : witt_vector_family p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)

variable {p : ℕ} [Fact p.Prime]

private theorem witt_truncate_eq_iff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem map_rename_eq_rename_map {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
    · intro v
      cases v <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  exact RingHom.congr_fun h P

private theorem witt_vector_truncate_of_witt_poly {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P) = WittVector.truncate n (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x' P) :=
        by
  have e : (WittVector.truncate n).comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) =
      (WittVector.truncate n).comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
    · intro v
      cases v <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, h]
  exact RingHom.congr_fun e P

private theorem witt_vector_division_truncation {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (iterated_deriv_eq : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, iterated_deriv_eq]

private theorem witt_vector_map_algebra_compat {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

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
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : polynomial_eval_via_hom c x 0 a = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x
        (a.coeff 0) := by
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
    simp only [teichm_ller_lift, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_witt_map_eval_commute {γ ι : Type} (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    {S : Type} [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) x : _ →+* S)
        (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
          (fun g => WittVector.map
            (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n)) (c g))
          (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) P)) := by
  rw [witt_vector_poly_map_algebra_compat]
  apply witt_vector_truncate_of_witt_poly
  intro l
  rw [witt_truncate_eq_iff]
  intro j hj
  simp only [teichm_ller_lift, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (ev_witt_X_is_coeff (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

private theorem wit_vec_construction_map_commutes {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : witt_vector_family p ι A) (Z : φ → witt_vector_family p ζ A) (β : φ → WittVector p A) :
    witt_vector_family.map g (witt_sum_inl_inr x Z β) =
      witt_sum_inl_inr (witt_vector_family.map g x) (fun f => witt_vector_family.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl

theorem main_dichotomy_or_existence {γ σ ν ζ φ : Type} (ℬ : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (hW : ℬ.W =
    Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (σ ⊕ ν) S),
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
          (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω)
      (x₀ : witt_vector_family p (σ ⊕ ν) Ω) (Z₀ : φ → witt_vector_family p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
          (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
          (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        polynomial_eval_via_hom (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        polynomial_eval_via_hom
            (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_sum_inl_inr x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
          (x : witt_vector_family p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → witt_vector_family p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
          (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x ℬ.D).coeff 0 ≠ 0 → polynomial_eval_via_hom c' x Θ ℬ.W = 0 →
          (∀ f i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x ℬ.D * Z f i = polynomial_eval_via_hom c' x Θ (ℬ.z f i)) →
          (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x ℬ.D * β f = polynomial_eval_via_hom c' x Θ (ℬ.β f)) →
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_sum_inl_inr x Z β) G = 0 := by
  classical
  obtain ⟨entrywise_differentiability_quadratic_form_factorization, hdU⟩ : ∃ d : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n),
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
        (fun g => WittVector.map
          (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ ⊕ ν => n)) (c g))
        (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (σ ⊕ ν) S),
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
          (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x ℬ.D).coeff 0 =
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x entrywise_differentiability_quadratic_form_factorization := by
    intro S _ _ x
    rw [witt_truncate_eq_iff.1 (truncate_witt_map_eval_commute n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : entrywise_differentiability_quadratic_form_factorization = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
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
  have coeff_zero_eq_2 : (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ℬ.D).coeff 0 = i₀ entrywise_differentiability_quadratic_form_factorization := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (witt_vector_poly_map_algebra_compat i₀ c (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ entrywise_differentiability_quadratic_form_factorization) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away entrywise_differentiability_quadratic_form_factorization) entrywise_differentiability_quadratic_form_factorization
  let u := WittVector.mkUnit (a := hu.unit) (A := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ℬ.D)
    (by rw [coeff_zero_eq_2, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away entrywise_differentiability_quadratic_form_factorization)) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → witt_vector_family p ζ (Localization.Away entrywise_differentiability_quadratic_form_factorization) := fun f i =>
    ↑u⁻¹ * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away entrywise_differentiability_quadratic_form_factorization) := fun f =>
    ↑u⁻¹ * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((ℬ.β f).coeff 0)
  have zero_set_exists : ∀ f i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ℬ.D * Z₀ f i = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((ℬ.z f i).coeff 0) :=
      fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ℬ.D * β₀ f = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((ℬ.β f).coeff 0) :=
      fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization))
  let ι₀ : Localization.Away entrywise_differentiability_quadratic_form_factorization →+* Ω₀ := (algebraMap (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)) Ω₀).comp
    (algebraMap (Localization.Away entrywise_differentiability_quadratic_form_factorization) (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)))
  have h_injective_3 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away entrywise_differentiability_quadratic_form_factorization) (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)))
  let alg : Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω₀ :=
    (ι₀.comp (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away entrywise_differentiability_quadratic_form_factorization))).toAlgebra
  let j₀ : Localization.Away entrywise_differentiability_quadratic_form_factorization →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have sieve_bound : Function.Injective j₀ := h_injective_3
  have eval_split_vars_hom_map : ∀ P, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω₀) (c g))
      (witt_vector_family.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ P) :=
    fun P => (witt_vector_poly_map_algebra_compat j₀ c x₀ P).symm
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Q, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) (witt_vector_family.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [ev_witt_map_commutes]
    change j₀ (ev _ _ (witt_vector_family.map (i₀ : _ →+* _) (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) Q) = _
    rw [ev_witt_map_commutes, ev_teichmuller_id]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, witt_vector_family.map (j₀ : _ →+* Ω₀) x₀,
    fun f => witt_vector_family.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (sieve_bound ((homogeneous_form_eval_diophantine_approximation_main_2 a).symm.trans (hab.trans (homogeneous_form_eval_diophantine_approximation_main_2 b))))
  · rw [eval_split_vars_hom_map, WittVector.map_coeff, coeff_zero_eq_2]
    intro h
    exact hu.ne_zero (sieve_bound (h.trans (map_zero j₀).symm))
  · intro f i
    rw [witt_poly_degree_zero_coeff, eval_split_vars_hom_map, eval_split_vars_hom_map, ← zero_set_exists f i, map_mul]
    rfl
  · intro f
    rw [witt_poly_degree_zero_coeff, eval_split_vars_hom_map, eval_split_vars_hom_map, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_sum_inl_inr x₀ Z₀ β₀) G = 0 := by
    apply sieve_bound
    rw [map_zero, ← ev_witt_map_commutes, wit_vec_construction_map_commutes]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD h_root_exist morphism_evaluation_at_points hβ
  have hΘ : Θ = 0 := by rwa [hW, polynomial_eval_via_hom, Polynomial.eval₂_X] at h_root_exist
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  let eval_prob_indep := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x
  have hφ : eval_prob_indep entrywise_differentiability_quadratic_form_factorization ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away entrywise_differentiability_quadratic_form_factorization →+* S :=
    IsLocalization.lift (M := Submonoid.powers entrywise_differentiability_quadratic_form_factorization) (g := (eval_prob_indep : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away entrywise_differentiability_quadratic_form_factorization) a) = eval_prob_indep a := fun a =>
    IsLocalization.lift_eq _ a
  have h_compact_support : ∀ r, ψ (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away entrywise_differentiability_quadratic_form_factorization) r) =
      algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ ⊕ ν => n),
      hψ]
    exact eval_prob_indep.commutes r
  let psi_def : Localization.Away entrywise_differentiability_quadratic_form_factorization →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S := { ψ with commutes' := h_compact_support }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (witt_vector_family.map (psi_def : _ →+* S) x₀ l) := by
    intro l
    rw [witt_truncate_eq_iff]
    intro j hj
    have hu : (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [teichm_ller_lift, hj]
    change _ = psi_def (i₀ ((teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ev_witt_X_is_coeff (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have h_proj_in_span : ∀ P, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g))
      (witt_vector_family.map (psi_def : _ →+* S) x₀) P = WittVector.map (psi_def : _ →+* S) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ P) :=
    fun P => (witt_vector_poly_map_algebra_compat psi_def c x₀ P).symm
  have pred_trace : ∀ P, WittVector.truncate n
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (psi_def : _ →+* S) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ P)) := by
    intro P
    rw [← h_proj_in_span]
    exact witt_vector_truncate_of_witt_poly n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (psi_def : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (psi_def : _ →+* S) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ℬ.D) *
        WittVector.map (psi_def : _ →+* S) (Z₀ f i) =
        WittVector.map (psi_def : _ →+* S) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, zero_set_exists f i]
    exact witt_vector_division_truncation n hD (pred_trace ℬ.D) (pred_trace _) ((morphism_evaluation_at_points f i).trans (witt_poly_degree_zero_coeff _ _ _)) h'
  have analytic_section_result : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (psi_def : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (psi_def : _ →+* S) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ℬ.D) *
        WittVector.map (psi_def : _ →+* S) (β₀ f) =
        WittVector.map (psi_def : _ →+* S) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact witt_vector_division_truncation n hD (pred_trace ℬ.D) (pred_trace _) ((hβ f).trans (witt_poly_degree_zero_coeff _ _ _)) h'
  have e := congrArg psi_def hE
  rw [map_zero, ← ev_witt_map_commutes, wit_vec_construction_map_commutes] at e
  rw [← e]
  refine ev_witt_truncation_invariant (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact witt_truncate_eq_iff.1 (hx l) j hj
  · exact witt_truncate_eq_iff.1 (hZS f i) j hj
  · exact witt_truncate_eq_iff.1 (analytic_section_result f) j hj

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.witt_vector_poly_eval
