import Proofs.witt_vector_filtration_7
import Proofs.witt_vector_char_zero

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

variable {p : ℕ} [Fact p.Prime]

private theorem scaled_eval2_homogeneous_poly {A S σ : Type} [CommRing A] [CommRing S] (g : A →+* S)
    (Δ : A) (u : S) (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ A) (hP : P.totalDegree ≤ e)
    (Y : σ → S) : u ^ e * eval₂ g Y (homogenize_from_univariate Δ e P) = eval₂ g (fun l => u * Y l) P := by
  conv_rhs => rw [P.as_sum]
  rw [homogenize_from_univariate, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((le_totalDegree hm).trans hP)
  have nonvanishing_on_closed_ball : u ^ r * g Δ ^ r = 1 := by rw [← mul_pow, hu, one_pow]
  have hum : (m.prod fun _ t => u ^ t) = u ^ m.sum fun _ t => t := Finset.prod_pow_eq_pow_sum _ _ _
  simp only [eval₂_monomial, map_mul, map_pow, mul_pow, Finsupp.prod_mul, hum, hr,
    Nat.add_sub_cancel_left, pow_add]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * nonvanishing_on_closed_ball

private theorem scaled_eval2_relation_identity {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A)
    (Δ : ℤ) (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A) (g : A →+* S)
    (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (homogenize_from_univariate (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  rw [← scaled_eval2_homogeneous_poly g (Δ : A) u (by rwa [map_intCast]) (k + 1) P (hP.trans k.le_succ)]
  have h := congrArg (eval₂Hom g U) hrel
  simp only [map_sum, map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def, hom_eval₂,
    MvPolynomial.algebraMap_eq, eval₂Hom_comp_C, eval₂Hom_X'] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  exact Subsingleton.elim _ _

private theorem witt_vector_map_C_compat {K σ : Type} [CommRing K]
    (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map C :=
  RingHom.ext fun x => WittVector.ext fun m => by simp

private theorem witt_truncate_eval2_congruence {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ)
    (g : A →+* WittVector p R) (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g)
    (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l))
    (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂, hφ, hom_eval₂, hom_eval₂]
  exact congrArg (eval₂ _ · P) (funext hxy)

private theorem witt_truncate_matrix_linear_combination (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (witt_vector_endomorphism p K ι d n c).toRingHom
        (teichm_ller_lift p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d,
        WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c q a) *
          teichm_ller_lift p (fun _ : ι × Fin d => n) K (l, a)) :=
  truncate_map_ev_teichmuller (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' => ∑ a : Fin d, WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      teichm_ller_lift p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)

private theorem truncate_determines_coeff {R : Type} [CommRing R] {n j : ℕ} {x y : WittVector p R}
    (h : WittVector.truncate n x = WittVector.truncate n y) (hj : j < n) :
    x.coeff j = y.coeff j := by
  simpa using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem witt_coeff_eval2_expansion {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type}
    (n k : ℕ) (θ : 𝓞 F) (Δ : ℤ) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (hp : ¬ (p : ℤ) ∣ Δ)
    (total_coeff_degree : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenize_from_univariate (Δ : 𝓞 F) (k + 1) (ρ i)))
    (i : κ) (q : Fin d) (j : ℕ) (hj : j < n) :
    (WittVector.map (witt_vector_endomorphism p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ι d n
        (fun q a => Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * σ q (θ ^ (a : ℕ)))).toRingHom
      (eval₂ ((WittVector.map C).comp (σ q))
        (fun l => teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q)) (ρ i))).coeff j =
    (∑ b : Fin d,
      WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
      aeval (teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ' (i, b))).coeff j := by
  have hunit := multivariate_polynomial_homogeneous.witt_vector_arithmetic.witt_vector_unit_criterion p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Δ hp
  have hu : WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) * (Δ : WittVector p _) = 1 := by
    rw [← map_intCast (WittVector.map (p := p)
      (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))) Δ, ← map_mul,
      Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := scaled_eval2_relation_identity θ Δ (fun b => ρ' (i, b)) (ρ i) ((WittVector.map C).comp (σ q))
    (teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) _ hu (total_coeff_degree i) (hrel i)
  simp only [RingHom.comp_apply, map_mul, map_pow, mul_assoc, ← Finset.mul_sum] at hE ⊢
  rw [← hE]
  refine truncate_determines_coeff ?_ hj
  refine witt_truncate_eval2_congruence n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, witt_vector_map_C_compat]
  · rw [witt_truncate_matrix_linear_combination, Finset.mul_sum]
    simp only [map_mul, map_pow, mul_assoc]

theorem norm_product_witt_polynomial_identity {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F)
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (nf_exists : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf := by
  have := multivariate_polynomial_homogeneous.witt_vector_arithmetic.witt_vector_char_zero_witt_vector_arithmetic p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  refine funext_set (fun _ => Set.range ((↑) : ℤ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_
  choose m hm using fun a => hx a (Set.mem_univ a)
  obtain rfl : x = fun a => (m a : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := funext fun a => (hm a).symm
  have h := hσ (∑ a : Fin d, m a • θ ^ (a : ℕ))
  rw [← nf_exists] at h
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, eval_map]
  refine (?_ : _ = ((eval m Nf : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).trans
    (hom_eval₂ Nf (RingHom.id ℤ) (Int.castRingHom (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) m)
  rw [← h]
  simp only [mul_comm]

end multivariate_polynomial_homogeneous.number_field_height_witt
