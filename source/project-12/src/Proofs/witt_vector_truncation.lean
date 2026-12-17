module
public import Proofs.witt_filtration_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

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

private theorem mv_eval_map_commutes {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : γ → WittVector p A)
    (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (ring_hom_from_pq c x P) =
      ring_hom_from_pq (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (ring_hom_from_pq c x) =
      ring_hom_from_pq (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ring_hom_from_pq]
    · intro v
      cases v <;> simp [ring_hom_from_pq]
  exact RingHom.congr_fun h P

private theorem witt_polynomial_truncation_dependent {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S} (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (ring_hom_from_pq c x P) = WittVector.truncate n (ring_hom_from_pq c x' P) := by
  have e : (WittVector.truncate n).comp (ring_hom_from_pq c x) = (WittVector.truncate n).comp (ring_hom_from_pq c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ring_hom_from_pq]
    · intro v
      cases v <;> simp [ring_hom_from_pq, h]
  exact RingHom.congr_fun e P

private theorem witt_vector_division_truncation_unique {S : Type} [Field S] [CharP S p] (n : ℕ) {d d' a a' b b' : WittVector p S}
    (hd : d.coeff 0 ≠ 0) (iterated_deriv_eq : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, iterated_deriv_eq]

private theorem witt_vector_map_algebra_map_compatibility {K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) = WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem witt_polynomial_map_algebra_compat {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (c : γ → WittVector p K) (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (ring_hom_from_pq (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      ring_hom_from_pq (fun g => WittVector.map (algebraMap K C) (c g)) (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [mv_eval_map_commutes]
  simp only [witt_vector_map_algebra_map_compatibility]

private theorem wit_vec_poly_eval_zero_coeff {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : poly_eval_via_split_hom c x 0 a = ring_hom_from_pq c x (a.coeff 0) := by
  rw [poly_eval_via_split_hom, Polynomial.eval₂_at_zero]

private theorem ev_truncate_congruence {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) {z z' : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S}
    (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : computable_with_exp_bound K dep) : ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : tree_node_tree_pullback_submodule dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem ev_map_commutes_with_ring_hom {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (dep : ι → ℕ) (f : B →ₐ[K] C) (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι B) (Q : computable_with_exp_bound K dep) :
    ev K dep (main_hypothesis_structure_valuation_geometric_conditions_2.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, main_hypothesis_structure_valuation_geometric_conditions_2.map, WittVector.map_coeff]

private theorem ev_X_eq_coeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (v : tree_node_tree_pullback_submodule dep) :
    ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

private theorem ev_teichmuller_id {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : computable_with_exp_bound K dep) : ev K dep (teichm_ller_lift p dep K) Q = Q := by
  have h : (fun v : tree_node_tree_pullback_submodule dep => (teichm_ller_lift p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [teichm_ller_lift, v.2]
    try rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_commutes_with_polynomial_evaluation {γ ι : Type} (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {S : Type}
    [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (ring_hom_from_pq (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) x : _ →+* S)
        (ring_hom_from_pq (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n)) (c g))
          (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) P)) := by
  rw [witt_polynomial_map_algebra_compat]
  apply witt_polynomial_truncation_dependent
  intro l
  rw [witt_truncate_eq_iff]
  intro j hj
  simp [WittVector.map_coeff, teichm_ller_lift, hj]
  exact (ev_X_eq_coeff (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem filtration_transfer_main_public : filtration_transfer_main := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨entrywise_differentiability_quadratic_form_factorization, hdU⟩ : ∃ d : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n),
      (ring_hom_from_pq (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ ⊕ ν => n)) (c g))
        (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (σ ⊕ ν) S),
      (ring_hom_from_pq (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x entrywise_differentiability_quadratic_form_factorization := by
    intro S _ _ x
    rw [witt_truncate_eq_iff.1 (truncate_commutes_with_polynomial_evaluation n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  have hΘ : ∀ (S : Type) [CommRing S] (c' : γ → WittVector p S) (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (σ ⊕ ν) S) (Θ : WittVector p S),
      poly_eval_via_split_hom c' x Θ 𝒜.W = 0 → Θ = 0 := by
    intro S _ c' x Θ h
    rwa [hW, poly_eval_via_split_hom, Polynomial.eval₂_X] at h
  by_cases h0 : entrywise_differentiability_quadratic_form_factorization = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro S _ _ _ x Θ β Z
    dsimp only
    intro hD
    exact absurd (by rw [hD0 S x, h0, map_zero]) hD
  have house_pow_le_pow_house := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  haveI : IsDomain (Localization.Away entrywise_differentiability_quadratic_form_factorization) := IsLocalization.isDomain_localization house_pow_le_pow_house
  haveI : CharP (Localization.Away entrywise_differentiability_quadratic_form_factorization) p :=
    charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away entrywise_differentiability_quadratic_form_factorization)).injective p
  let i₀ := IsScalarTower.toAlgHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ ⊕ ν => n) (Localization.Away entrywise_differentiability_quadratic_form_factorization)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using IsLocalization.injective (Localization.Away entrywise_differentiability_quadratic_form_factorization) house_pow_le_pow_house
  let x₀ : main_hypothesis_structure_valuation_geometric_conditions_2 p (σ ⊕ ν) (Localization.Away entrywise_differentiability_quadratic_form_factorization) := main_hypothesis_structure_valuation_geometric_conditions_2.map (i₀ : _ →+* _) (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  let c₀ := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away entrywise_differentiability_quadratic_form_factorization)) (c g)
  have coeff_zero_eq_2 : (ring_hom_from_pq c₀ x₀ 𝒜.D).coeff 0 = i₀ entrywise_differentiability_quadratic_form_factorization := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (witt_polynomial_map_algebra_compat i₀ c (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ entrywise_differentiability_quadratic_form_factorization) := by
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away entrywise_differentiability_quadratic_form_factorization) entrywise_differentiability_quadratic_form_factorization
  let u := WittVector.mkUnit (a := hu.unit) (A := ring_hom_from_pq c₀ x₀ 𝒜.D) (by rw [coeff_zero_eq_2, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away entrywise_differentiability_quadratic_form_factorization)) = ring_hom_from_pq c₀ x₀ 𝒜.D := WittVector.coe_mkUnit _
  let Z₀ : main_hypothesis_structure_valuation_geometric_conditions_2 p ζ (Localization.Away entrywise_differentiability_quadratic_form_factorization) := fun i => ↑u⁻¹ * ring_hom_from_pq c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away entrywise_differentiability_quadratic_form_factorization) := ↑u⁻¹ * ring_hom_from_pq c₀ x₀ ((𝒜.β f).coeff 0)
  have zero_set_exists : ∀ i, ring_hom_from_pq c₀ x₀ 𝒜.D * Z₀ i = ring_hom_from_pq c₀ x₀ ((𝒜.z f i).coeff 0) := fun i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ring_hom_from_pq c₀ x₀ 𝒜.D * β₀ = ring_hom_from_pq c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization))
  let ι₀ : Localization.Away entrywise_differentiability_quadratic_form_factorization →+* Ω₀ := (algebraMap (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)) Ω₀).comp
    (algebraMap (Localization.Away entrywise_differentiability_quadratic_form_factorization) (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)))
  have h_injective_2 : Function.Injective ι₀ := (algebraMap (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)) Ω₀).injective.comp
    (IsFractionRing.injective (Localization.Away entrywise_differentiability_quadratic_form_factorization) (FractionRing (Localization.Away entrywise_differentiability_quadratic_form_factorization)))
  letI alg : Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω₀ := (ι₀.comp (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away entrywise_differentiability_quadratic_form_factorization))).toAlgebra
  let j₀ : Localization.Away entrywise_differentiability_quadratic_form_factorization →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have sieve_bound : Function.Injective j₀ := h_injective_2
  have eval_split_vars_hom_map : ∀ P, ring_hom_from_pq (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω₀) (c g))
      (main_hypothesis_structure_valuation_geometric_conditions_2.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (ring_hom_from_pq c₀ x₀ P) :=
    fun P => (witt_polynomial_map_algebra_compat j₀ c x₀ P).symm
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Q, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) (main_hypothesis_structure_valuation_geometric_conditions_2.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    intro Q
    rw [ev_map_commutes_with_ring_hom]
    show j₀ (ev _ _ (main_hypothesis_structure_valuation_geometric_conditions_2.map (i₀ : _ →+* _) (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) Q) = _
    rw [ev_map_commutes_with_ring_hom, ev_teichmuller_id]
  have hinj : Function.Injective (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) (main_hypothesis_structure_valuation_geometric_conditions_2.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (sieve_bound ((homogeneous_form_eval_diophantine_approximation_main_2 a).symm.trans (hab.trans (homogeneous_form_eval_diophantine_approximation_main_2 b))))
  have h_image_subset : (ring_hom_from_pq (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω₀) (c g)) (main_hypothesis_structure_valuation_geometric_conditions_2.map (j₀ : _ →+* Ω₀) x₀)
      𝒜.D).coeff 0 ≠ 0 := by
    rw [eval_split_vars_hom_map, WittVector.map_coeff, coeff_zero_eq_2]
    intro h
    exact hu.ne_zero (sieve_bound (h.trans (map_zero j₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (main_hypothesis_structure_valuation_geometric_conditions_2.map (j₀ : _ →+* Ω₀) x₀) (WittVector.map (j₀ : _ →+* Ω₀) β₀)
    (main_hypothesis_structure_valuation_geometric_conditions_2.map (j₀ : _ →+* Ω₀) Z₀) hinj h_image_subset
    (fun i => by (rw [wit_vec_poly_eval_zero_coeff, eval_split_vars_hom_map, eval_split_vars_hom_map, ← zero_set_exists i, map_mul]) <;> rfl)
    (by (rw [wit_vec_poly_eval_zero_coeff, eval_split_vars_hom_map, eval_split_vars_hom_map, ← hβ₀, ← map_mul]) <;> rfl)
  unfold witt_filter_submodule at hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ => n) Z₀ R := by
    apply sieve_bound
    have e₁ := ev_map_commutes_with_ring_hom (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := ev_map_commutes_with_ring_hom (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, ?_⟩
  intro S _ _ _ x Θ β Z
  dsimp only
  intro hD h_root_exist morphism_evaluation_at_points hβ
  obtain rfl := hΘ S _ x Θ h_root_exist
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  let eval_prob_indep := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x
  have hφ : eval_prob_indep entrywise_differentiability_quadratic_form_factorization ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away entrywise_differentiability_quadratic_form_factorization →+* S := IsLocalization.lift (M := Submonoid.powers entrywise_differentiability_quadratic_form_factorization) (g := (eval_prob_indep : _ →+* S))
    fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away entrywise_differentiability_quadratic_form_factorization) a) = eval_prob_indep a := fun a => IsLocalization.lift_eq _ a
  have h_compact_support : ∀ r, ψ (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Localization.Away entrywise_differentiability_quadratic_form_factorization) r) = algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ ⊕ ν => n), hψ]
    exact eval_prob_indep.commutes r
  let psi_def : Localization.Away entrywise_differentiability_quadratic_form_factorization →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S := { ψ with commutes' := h_compact_support }
  have hx : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (main_hypothesis_structure_valuation_geometric_conditions_2.map (psi_def : _ →+* S) x₀ l) := by
    intro l
    rw [witt_truncate_eq_iff]
    intro j hj
    have hu : (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [teichm_ller_lift, hj]
    show _ = psi_def (i₀ ((teichm_ller_lift p (fun _ : σ ⊕ ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ev_X_eq_coeff (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have h_proj_in_span : ∀ P, ring_hom_from_pq (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g))
      (main_hypothesis_structure_valuation_geometric_conditions_2.map (psi_def : _ →+* S) x₀) P = WittVector.map (psi_def : _ →+* S) (ring_hom_from_pq c₀ x₀ P) :=
    fun P => (witt_polynomial_map_algebra_compat psi_def c x₀ P).symm
  have pred_trace : ∀ P, WittVector.truncate n (ring_hom_from_pq (fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (psi_def : _ →+* S) (ring_hom_from_pq c₀ x₀ P)) := by
    intro P
    rw [← h_proj_in_span]
    exact witt_polynomial_truncation_dependent n _ hx P
  have hZS : ∀ i, WittVector.truncate n (Z i) = WittVector.truncate n (WittVector.map (psi_def : _ →+* S) (Z₀ i)) := by
    intro i
    have h' : WittVector.map (psi_def : _ →+* S) (ring_hom_from_pq c₀ x₀ 𝒜.D) * WittVector.map (psi_def : _ →+* S) (Z₀ i) =
        WittVector.map (psi_def : _ →+* S) (ring_hom_from_pq c₀ x₀ ((𝒜.z f i).coeff 0)) := by
      rw [← map_mul, zero_set_exists i]
    exact witt_vector_division_truncation_unique n hD (pred_trace 𝒜.D) (pred_trace _) ((morphism_evaluation_at_points i).trans (wit_vec_poly_eval_zero_coeff _ _ _)) h'
  have analytic_section_result : WittVector.truncate n β = WittVector.truncate n (WittVector.map (psi_def : _ →+* S) β₀) := by
    have h' : WittVector.map (psi_def : _ →+* S) (ring_hom_from_pq c₀ x₀ 𝒜.D) * WittVector.map (psi_def : _ →+* S) β₀ =
        WittVector.map (psi_def : _ →+* S) (ring_hom_from_pq c₀ x₀ ((𝒜.β f).coeff 0)) := by
      rw [← map_mul, hβ₀]
    exact witt_vector_division_truncation_unique n hD (pred_trace 𝒜.D) (pred_trace _) (hβ.trans (wit_vec_poly_eval_zero_coeff _ _ _)) h'
  have e := congrArg psi_def hE
  rw [map_mul, map_pow, ← ev_map_commutes_with_ring_hom (fun _ : σ => n) psi_def, ← ev_map_commutes_with_ring_hom (fun _ : ζ => n) psi_def] at e
  rw [witt_truncate_eq_iff.1 analytic_section_result 0 hn,
    ev_truncate_congruence (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l j hj => witt_truncate_eq_iff.1 (hx (.inl l)) j hj),
    ev_truncate_congruence (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i j hj => witt_truncate_eq_iff.1 (hZS i) j hj)]
  exact e

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
