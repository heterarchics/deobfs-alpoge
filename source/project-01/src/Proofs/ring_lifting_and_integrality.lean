import Proofs.ideal_saturation_main_2
set_option autoImplicit false

open MvPolynomial

namespace ideal_saturation_main_theorems.E.homogeneous_comap_ideal
variable {N : ℕ} {A L J V : Type} [CommRing A] [Field L] {ι : A →+* L} {Z : Set L}

theorem lift (morphism_evaluation_at_points : Z ⊆ Set.range ι) {q : MvPolynomial V L} (h : ∀ α, q.coeff α ∈ Z) : ∃ q₀, map ι q₀ = q := by
  choose a ha using fun α => morphism_evaluation_at_points (h α)
  refine ⟨∑ α ∈ q.support, monomial α (a α), ?_⟩
  simp only [map_sum, map_monomial, ha]
  exact q.as_sum.symm

theorem alg_indep_elim [Fintype J] (i : Function.Injective ι) (morphism_evaluation_at_points : Z ⊆ Set.range ι) {H : J → exponential_map_posdef N L} {f : exponential_map_posdef N L} {b : ℕ}
    (h : ∃ q : J → exponential_map_posdef N L, (∀ j, (q j).totalDegree ≤ b ∧ ∀ α, (q j).coeff α ∈ Z) ∧ f = ∑ j, q j * H j) {H₀ : J → exponential_map_posdef N A}
    {f₀ : exponential_map_posdef N A} (hH : ∀ j, map ι (H₀ j) = H j) (hf : map ι f₀ = f) : f₀ ∈ gen H₀ := by
  obtain ⟨q, hq, e⟩ := h
  choose q₀ h₀ using fun j => lift morphism_evaluation_at_points (hq j).2
  rw [map_injective ι i (show map ι f₀ = map ι (∑ j, q₀ j * H₀ j) by simp only [map_sum, map_mul, h₀, hH, hf, e])]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem map_commutes_with_selection {c : ℕ} (G : J → exponential_map_posdef N A) (a : Fin c → J) (κ : Fin c → Fin N) : map ι (det_update_col_def G a κ) = det_update_col_def (span_2 ι G) a κ := by
  rw [det_update_col_def, det_update_col_def, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map.symm)

theorem vanishing_lifting {k : Type} [Field k] {φ : A →+* k} {x : Fin N → k} {H : J → exponential_map_posdef N A} (h : ∀ j, eval₂ φ x (H j) = 0) :
    ∀ f ∈ gen H, eval₂ φ x f = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (Set.range_subset_iff.2 h)

theorem int [Algebra A L] (morphism_evaluation_at_points : Z ⊆ Set.range (algebraMap A L)) {e : ℕ} {t : L}
    (h : ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ Z) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)) : IsIntegral A t := by
  obtain ⟨a, ha, q⟩ := h
  choose b hb using fun k => morphism_evaluation_at_points (ha k)
  refine ⟨_, Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b), ?_⟩
  simp [Polynomial.eval₂_finsetSum, hb, q]

theorem finite_rank_spanning_set [Algebra A L] {G : J → exponential_map_posdef N A} {P P' : Matrix (Fin N) (Fin N) L} (e : P * P' = 1)
    (h : ∀ i, (∀ j, eval (P i) (span_2 (algebraMap A L) G j) = 0) ∧ ∀ j, IsIntegral A (P i j) ∧ IsIntegral A (P' i j))
    {k : Type} [Field k] {φ : A →+* k} (ψ : integralClosure A L →+* k) (hψ : ψ.comp (algebraMap A _) = φ) (l : Fin N → k)
    (hl : ∀ x, is_pull_family (gen G) φ x → ∑ i, l i * x i = 0) : l = 0 := by
  let Q : Matrix (Fin N) (Fin N) (integralClosure A L) := Matrix.of fun i j => ⟨P i j, ((h i).2 j).1⟩
  let Q' : Matrix (Fin N) (Fin N) (integralClosure A L) := Matrix.of fun i j => ⟨P' i j, ((h i).2 j).2⟩
  let s := (integralClosure A L).val.toRingHom
  have e1 : Q * Q' = 1 := Matrix.map_injective (f := s) Subtype.val_injective
    ((map_mul s.mapMatrix Q Q').trans (e.trans (map_one s.mapMatrix).symm))
  have e2 : ψ.mapMatrix Q * ψ.mapMatrix Q' = 1 := by rw [← map_mul, e1, map_one]
  refine Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_ne_zero_of_right_inverse e2) (_root_.funext fun i => ?_)
  refine Eq.trans (dotProduct_comm _ _) (hl (ψ.mapMatrix Q i) ⟨fun z => ?_, vanishing_lifting fun j => ?_⟩)
  · exact Matrix.det_ne_zero_of_right_inverse e2 (Matrix.det_eq_zero_of_row_eq_zero i (congrFun z))
  · have : eval₂ (algebraMap A _) (Q i) (G j) = 0 := Subtype.val_injective
      ((eval₂_comp_left s _ _ _).trans ((eval_map _ _ _).symm.trans ((h i).1 j)))
    rw [← hψ, ← map_zero ψ, ← this, eval₂_comp_left]
    rfl

end ideal_saturation_main_theorems.E.homogeneous_comap_ideal
