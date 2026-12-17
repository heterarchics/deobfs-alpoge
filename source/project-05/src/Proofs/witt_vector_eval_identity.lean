module
public import Proofs.witt_frobenius_endomorphism
public import Proofs.witt_vector_evaluation_2
public import Proofs.witt_vector_variables

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
namespace witt_vector_truncation_scaling
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField

theorem scaled_eval2_identity {A S σ' : Type} [CommRing A] [CommRing S] (g : A →+* S) (Δ : A) (u : S)
    (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ' A) (hP : P.totalDegree ≤ e) (Y : σ' → S) :
    u ^ e * eval₂ g Y (double_variable_polynomial_map Δ e P) = eval₂ g (fun l => u * Y l) P := by
  unfold double_variable_polynomial_map
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow]
  have hs : (m.sum fun _ t => t) ≤ e := (le_totalDegree hm).trans hP
  have H_product_rule : (m.prod fun l t => (u * Y l) ^ t) = u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t := by
    simp only [mul_pow]
    rw [Finsupp.prod_mul]
    congr 1
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.prod_pow_eq_pow_sum]
  rw [H_product_rule]
  have he : u ^ e = u ^ (m.sum fun _ t => t) * u ^ (e - m.sum fun _ t => t) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]
  have h1 : u ^ (e - m.sum fun _ t => t) * g Δ ^ (e - m.sum fun _ t => t) = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [he]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * h1

theorem generalized_scaled_eval2_identity {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A) (Δ : ℤ)
    (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A)
    (g : A →+* S) (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (double_variable_polynomial_map (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  have hu' : u * g (Δ : A) = 1 := by rw [map_intCast]; exact hu
  have h := congrArg (eval₂Hom g U) hrel
  have hL : eval₂Hom g U (∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b)) =
      ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 2
    exact Subsingleton.elim _ _
  have hR : eval₂Hom g U (aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (double_variable_polynomial_map (Δ : A) (k + 1) P)) =
      eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (double_variable_polynomial_map (Δ : A) (k + 1) P) := by
    rw [aeval_def, hom_eval₂, MvPolynomial.algebraMap_eq, eval₂Hom_comp_C]
    congr 1
    funext l
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  rw [hL, hR] at h
  calc eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P
      = u ^ (k + 1) * eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (double_variable_polynomial_map (Δ : A) (k + 1) P) :=
        (scaled_eval2_identity g (Δ : A) u hu' (k + 1) P (hP.trans (Nat.le_succ k)) _).symm
    _ = u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by rw [h]

variable {p : ℕ} [Fact p.Prime]

theorem unit_witt_vector_from_coprime (Δ : ℤ) (h : ¬ (p : ℤ) ∣ Δ) : IsUnit (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 = (Δ : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
    have := map_intCast (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) Δ
    rwa [WittVector.constantCoeff_apply] at this
  rw [h0]
  intro hz
  exact h ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p Δ).1 hz)

theorem witt_vector_map_constants_commutes {K σ' : Type} [CommRing K] (ψ : MvPolynomial σ' K →ₐ[K] MvPolynomial σ' K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ' K)) =
      WittVector.map C := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff]
  have := ψ.commutes (x.coeff m)
  rw [MvPolynomial.algebraMap_eq] at this
  exact this

theorem truncate_eval2_congruence {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ) (g : A →+* WittVector p R)
    (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g) (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l)) (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂ P g φ x, hφ, hom_eval₂, hom_eval₂]
  congr 1
  funext l
  exact hxy l

theorem truncate_witt_vector_frobenius_expansion (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (witt_frobenius_endomorphism p K ι d n c).toRingHom (teichm_ller_lift p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d, WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c q a) *
        teichm_ller_lift p (fun _ : ι × Fin d => n) K (l, a)) :=
by
  have h := truncate_map_ev_teichmuller (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' : ι × Fin d => ∑ a : Fin d, WittVector.map (C : K →+* computable_with_exp_bound K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      teichm_ller_lift p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)
  unfold witt_frobenius_endomorphism
  exact h

end witt_vector_truncation_scaling

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField witt_vector_truncation_scaling in
theorem number_field_witt_coefficient_identity_holds : number_field_witt_coefficient_identity := by
  intro F _ _ d ι κ n k θ f Δ co ρ' ρ p _ σ _hT h_coeff_degree total_coeff_degree hrel i q j hj
  have hunit := unit_witt_vector_from_coprime (p := p) Δ h_coeff_degree
  have hu : WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) *
      (Δ : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))) = 1 := by
    rw [← map_intCast (WittVector.map (p := p) (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))) Δ,
      ← map_mul, Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := generalized_scaled_eval2_identity θ Δ (fun b => ρ' (i, b)) (ρ i)
    ((WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))).comp (σ q))
    (teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) _ hu (total_coeff_degree i) (hrel i)
  beta_reduce at hE
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 ?_ j hj
  have hR : (∑ b : Fin d, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ' (i, b))) =
      WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) ^ (k + 1) *
        ∑ b : Fin d, ((WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι × Fin d => n))).comp
          (σ q)) (θ ^ (b : ℕ)) * aeval (teichm_ller_lift p (fun _ : ι × Fin d => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ' (i, b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_pow, RingHom.comp_apply, mul_assoc]
  rw [hR, ← hE]
  refine truncate_eval2_congruence n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, witt_vector_map_constants_commutes]
  · rw [truncate_witt_vector_frobenius_expansion]
    refine congrArg (WittVector.truncate (p := p) n) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, RingHom.comp_apply, mul_assoc]

end bounded_height_framework
