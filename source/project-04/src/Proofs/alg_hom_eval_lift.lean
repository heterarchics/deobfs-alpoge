import Proofs.ideal_sheaf_implication_chain
import Proofs.poly_evaluation_maps
import Proofs.multivariable_valuation_integral
import Proofs.polynomial_homogenization_evaluation

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.homogenization_evaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem alg_hom_commutes_with_aeval_homogenization_evaluation {R L : Type} [CommRing R] [Algebra k R] [CommRing L] [Algebra k L] (φ : R →ₐ[k]
    L)
    {N : ℕ} (S : Fin N → R) (P : MvPolynomial (Fin N) k) : φ (aeval S P) = aeval (fun i => φ (S i))
        P := by
  rw [← AlgHom.comp_apply, comp_aeval]

def eval_at_alg_hom (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] K :=
  { mv_eval_at_point ξ t with
    commutes' := fun c => by
      change mv_eval_at_point ξ t (algebraMap k _ c) = _
      rw [Polynomial.algebraMap_apply, eval_poly_over_mv_poly_eq_alt, eval_poly_over_mv_poly_on_C]
      exact AlgHom.commutes _ _ }

theorem eval_at_alg_hom_eq_underlying (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    eval_at_alg_hom ξ t S = mv_eval_at_point ξ t S := rfl

theorem eval_const_eq_aeval (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    mv_eval_at_point ξ t (Polynomial.C h) = aeval ξ h := eval_poly_over_mv_poly_on_C ξ t h

def lift {ι : Type} (a : Fin n → ι) (b : ι) (S : Polynomial (MvPolynomial (Fin n) k)) : MvPolynomial
    ι k :=
  S.eval₂ (rename a).toRingHom (X b)

theorem lift_aeval_commutes {ι L : Type} [CommRing L] [Algebra k L] (f : ι → L) (a : Fin n → ι) (b : ι)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    aeval f (lift a b S) = S.eval₂ (aeval (f ∘ a)).toRingHom (f b) := by
  change (aeval f).toRingHom (S.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun q => by simp [aeval_rename]
  · simp

variable [Algebra k ℂ]

def complex_eval_alg_hom (p : complex_vector_main_multivariable_approximation n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] ℂ :=
  { point_map_additive p with
    commutes' := fun c => by
      change point_map_additive p (algebraMap k _ c) = _
      simp [point_map_additive, Polynomial.algebraMap_apply] }

theorem complex_eval_alg_hom_eq_underlying (p : complex_vector_main_multivariable_approximation n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    complex_eval_alg_hom p S = point_map_additive p S := rfl

theorem complex_eval_poly_constant (p : complex_vector_main_multivariable_approximation n × ℂ) (h : MvPolynomial (Fin n) k) :
    point_map_additive p (Polynomial.C h) = aeval p.1 h := by
  simp [point_map_additive]

theorem eval_map_eq_aeval_algebraic_evaluation_inductive_step {N : ℕ} (y : complex_vector_main_multivariable_approximation N) (P : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) P) = aeval y P := by
  rw [eval_map, aeval_def]

theorem aeval_delta_nonzero_homogenization_evaluation {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n}
    (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) : aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, hdvd⟩, -⟩ := morphism_evaluation_at_points
  intro h0
  have hΔ : Δ ≠ 0 := by
    rintro rfl
    exact Z.period_pair_discriminant_nonzero (by rw [hdisc, map_zero])
  have hd : P ∣ Polynomial.C Δ := (hdvd _).1 (by rw [eval_poly_over_mv_poly_on_C]; exact h0)
  have total_coeff_degree : P.natDegree = Z.eqn.natDegree := by
    rw [hP, map_polynomial_to_complex, Polynomial.natDegree_map_eq_of_injective
      (MvPolynomial.map_injective _ (algebraMap k ℂ).injective)]
  have h := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr hΔ)
  rw [Polynomial.natDegree_C, total_coeff_degree] at h
  exact Z.degree_pos.ne' (Nat.le_zero.mp h)

section auxiliary_prop_structure

variable {M : ℕ} {C : Cone (M + 1) n} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z :
    implicit_function_data_main_multivariable_approximation n}
  {u : cone_comparison_data C Z} {x : Fin (M + 1) → K} {S : Fin (M + 1) → Polynomial (MvPolynomial (Fin n)
      k)}

omit [Algebra k ℂ] in
theorem eval_S_i_eq_delta_times_xi (hS : ∀ i, eval_poly_at_point_lift_preservation_main_theorems ξ t (S i) = aeval ξ Δ * x i) (i : Fin (M + 1)) :
    mv_eval_at_point ξ t (S i) = aeval ξ Δ * x i := hS i

omit [Algebra k ℂ] in
theorem eval_homogeneous_aeval_S (hS : ∀ i, eval_poly_at_point_lift_preservation_main_theorems ξ t (S i) = aeval ξ Δ * x i) {e : ℕ} {P : MvPolynomial
    (Fin (M + 1)) k}
    (hP : P.IsHomogeneous e) : mv_eval_at_point ξ t (aeval S P) = aeval ξ Δ ^ e * aeval x P := by
  rw [← eval_at_alg_hom_eq_underlying, alg_hom_commutes_with_aeval_homogenization_evaluation]
  simp only [eval_at_alg_hom_eq_underlying, eval_S_i_eq_delta_times_xi hS]
  exact aeval_homogeneous_scaling_homogenization_evaluation hP _ x

theorem eval_S_i_at_point (he : u.e = 1) (hnum : ∀ i, u.num 0 i = map_polynomial_to_complex (S i)) {p : complex_vector_main_multivariable_approximation n × ℂ} (hp :
    p ∈ Z.cone_set)
    (i : Fin (M + 1)) : point_map_additive p (S i) = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds * u.evaluation_2 p i := by
  have h : u.evaluation_2 p i = point_map_additive p (S i) / eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds := by
    simp only [cone_comparison_data.evaluation_2, implicit_function_data_main_multivariable_approximation.ratio_def, he, pow_one, hnum, complex_eval_eq_map_then_eval]
  rw [h, mul_div_cancel₀ _ hp.2]

theorem eval_homogeneous_aeval_S_at_point (he : u.e = 1) (hnum : ∀ i, u.num 0 i = map_polynomial_to_complex (S i)) {p : complex_vector_main_multivariable_approximation n × ℂ}
    (hp : p ∈ Z.cone_set) {e : ℕ} {P : MvPolynomial (Fin (M + 1)) k} (hP : P.IsHomogeneous e) :
    point_map_additive p (aeval S P) = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval (u.evaluation_2 p) (map (algebraMap k ℂ) P) := by
  rw [← complex_eval_alg_hom_eq_underlying, alg_hom_commutes_with_aeval_homogenization_evaluation]
  simp only [complex_eval_alg_hom_eq_underlying, eval_S_i_at_point he hnum hp, eval_map_eq_aeval_algebraic_evaluation_inductive_step]
  exact aeval_homogeneous_scaling_homogenization_evaluation hP _ _

end auxiliary_prop_structure

theorem bounded_point_existence (Y : presentation_data_descent_data_frobenius_lifting k K) {C : Cone (Y.M + 1) n} {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n} {u : cone_comparison_data C Z} (hC : cone_membership_condition_main_multivariable_approximation (k := k) Y.x
        C.cone_set)
    (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
                                   k))
    (hnum : ∀ i, u.num 0 i = map_polynomial_to_complex (S i)) (hS : ∀ i, eval_poly_at_point_lift_preservation_main_theorems ξ t (S i) = aeval ξ Δ * Y.x i)
    {e : ℕ} {B : MvPolynomial (Fin (Y.M + 1)) k} {F : Fin n ⊕ Fin 3 → MvPolynomial (Fin (Y.M + 1))
        k}
    (hB : B.IsHomogeneous e) (hF : ∀ l, (F l).IsHomogeneous (e + 1)) (hb_ne_zero : aeval Y.x B ≠ 0)
    (hξ : ∀ i, ξ i * aeval Y.x B = aeval Y.x (F (.inl i))) (ht : t * aeval Y.x B = aeval Y.x (F
        (.inr 0)))
    (hd : (aeval ξ Δ)⁻¹ * aeval Y.x B = aeval Y.x (F (.inr 1))) (y : complex_vector_main_multivariable_approximation (Y.M + 1)) (hy : y ∈
        C.cone_set)
    (eval_ne_zero : eval y (map (algebraMap k ℂ) (X 0 * B)) ≠ 0) : ∃ p ∈ Z.cone_set, y = y 0 • u.evaluation_2 p := by
  rw [eval_map_eq_aeval_algebraic_evaluation_inductive_step] at eval_ne_zero
  have hy0 : y 0 ≠ 0 := fun h => eval_ne_zero (by simp [h])
  have h_aeval_ne_zero_4 : aeval y B ≠ 0 := fun h => eval_ne_zero (by simp [h])
  have h_aeval_simp : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  let G : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := Sum.elim F fun i => X
      i * B
  have hG : ∀ l, (G l).IsHomogeneous (e + 1) := by
    rintro (l | i)
    · exact hF l
    · simpa [G, add_comm] using (isHomogeneous_X k i).mul hB
  let w : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → K := fun l => aeval Y.x (G l) / aeval Y.x (X 0 * B)
  let w' : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → ℂ := fun l => aeval y (G l) / aeval y (X 0 * B)
  have tr : ∀ Q₁ Q₂ : MvPolynomial ((Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1)) k,
      aeval w Q₁ = aeval w Q₂ → aeval w' Q₁ = aeval w' Q₂ := by
    intro Q₁ Q₂ h
    have h' := homogenization_vanishing_transfer (Q₁ - Q₂) hG hB1 hC hy (by rw [h_aeval_simp]; exact hb_ne_zero) eval_ne_zero
      (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rwa [map_sub, sub_eq_zero] at h'
  let a : Fin n → (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := fun i => .inl (.inl i)
  let b : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 0)
  let d : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 1)
  let p : complex_vector_main_multivariable_approximation n × ℂ := (w' ∘ a, w' b)
  have hwa : w ∘ a = ξ := by
    funext i
    change aeval Y.x (F (.inl i)) / aeval Y.x (X 0 * B) = ξ i
    rw [h_aeval_simp, ← hξ i, mul_div_cancel_right₀ _ hb_ne_zero]
  have hwb : w b = t := by
    change aeval Y.x (F (.inr 0)) / aeval Y.x (X 0 * B) = t
    rw [h_aeval_simp, ← ht, mul_div_cancel_right₀ _ hb_ne_zero]
  have h_wd_eq : w d = (aeval ξ Δ)⁻¹ := by
    change aeval Y.x (F (.inr 1)) / aeval Y.x (X 0 * B) = _
    rw [h_aeval_simp, ← hd, mul_div_cancel_right₀ _ hb_ne_zero]
  have complex_sign_to_zmod2 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w (lift a b P) = eval_poly_at_point_lift_preservation_main_theorems ξ t P := fun
      P => by rw [lift_aeval_commutes, hwa, hwb]; rfl
  have existence_special_eigenvector : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w' (lift a b P) = point_map_additive p P := fun
      P => by rw [lift_aeval_commutes]; rfl
  obtain ⟨P, hP, -, hdvd⟩ := morphism_evaluation_at_points.2.1
  have hD := aeval_delta_nonzero_homogenization_evaluation morphism_evaluation_at_points
  have ha : point_map_additive p P = 0 := by
    have h := tr (lift a b P) 0 (by rw [complex_sign_to_zmod2, map_zero]; exact (hdvd P).2 dvd_rfl)
    rwa [map_zero, existence_special_eigenvector] at h
  have hb' : point_map_additive p (Polynomial.C Δ) * w' d = 1 := by
    have h := tr (lift a b (Polynomial.C Δ) * X d) 1
      (by rw [map_mul, complex_sign_to_zmod2, aeval_X, h_wd_eq, eval_poly_over_mv_poly_on_C, map_one, mul_inv_cancel₀ hD])
    rwa [map_mul, existence_special_eigenvector, aeval_X, map_one] at h
  have hdisc : eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 := by
    rw [← morphism_evaluation_at_points.complex_eval_of_constant_delta]
    exact left_ne_zero_of_mul_eq_one hb'
  have hc : ∀ i, point_map_additive p (S i) = point_map_additive p (Polynomial.C Δ) * (y i / y 0) := by
    intro i
    have hwx : w (.inr i) = Y.x i := by
      change aeval Y.x (X i * B) / aeval Y.x (X 0 * B) = _
      rw [h_aeval_simp, map_mul, aeval_X, mul_div_cancel_right₀ _ hb_ne_zero]
    have h_w_prime_inr : w' (.inr i) = y i / y 0 := by
      change aeval y (X i * B) / aeval y (X 0 * B) = _
      simp only [map_mul, aeval_X]
      exact mul_div_mul_right _ _ h_aeval_ne_zero_4
    have h := tr (lift a b (S i)) (lift a b (Polynomial.C Δ) * X (.inr i))
      (by rw [complex_sign_to_zmod2, map_mul, complex_sign_to_zmod2, aeval_X, hwx, eval_poly_over_mv_poly_on_C, hS i])
    rwa [existence_special_eigenvector, map_mul, existence_special_eigenvector, aeval_X, h_w_prime_inr] at h
  refine ⟨p, ?_, ?_⟩
  · change ring_hom_from_pq Z.eqn p = 0 ∧ eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0
    exact ⟨by rw [hP, ← complex_eval_eq_map_then_eval]; exact ha, hdisc⟩
  · funext i
    have hu : u.evaluation_2 p i = y i / y 0 := by
      simp only [cone_comparison_data.evaluation_2, implicit_function_data_main_multivariable_approximation.ratio_def, he, pow_one, hnum, ← complex_eval_eq_map_then_eval, ←
          morphism_evaluation_at_points.complex_eval_of_constant_delta]
      rw [hc i, mul_div_cancel_left₀ _ (by rwa [morphism_evaluation_at_points.complex_eval_of_constant_delta])]
    rw [Pi.smul_apply, smul_eq_mul, hu, mul_div_cancel₀ _ hy0]

theorem cons_one_sq_norm_bound (z : complex_vector_main_multivariable_approximation n) (i : Fin (n + 1)) :
    ‖(Fin.cons 1 z : Fin (n + 1) → ℂ) i‖ ^ 2 ≤ 1 + squared_norm_sum_main_multivariable_approximation z := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa using h0
  · have h := Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
    simp only [Fin.cons_succ]
    exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem inverse_bounded (hBD : bounded_ratio_of_polynomial_evaluations) (Y : presentation_data_descent_data_frobenius_lifting k K) {C : Cone (Y.M + 1) n}
    {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n} {u : cone_comparison_data C Z}
    (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
                                   k))
    (hnum : ∀ i, u.num 0 i = map_polynomial_to_complex (S i)) (hS : ∀ i, eval_poly_at_point_lift_preservation_main_theorems ξ t (S i) = aeval ξ Δ * Y.x i)
    {E j e : ℕ} {s : K} (cone_witt_cond : bounded_degree_polynomial_family k Y.x ξ E j s) {A B : MvPolynomial (Fin (Y.M + 1)) k}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hsA : s * aeval Y.x B = aeval Y.x A) :
    ∃ c : ℝ, ∀ p ∈ Z.cone_set, ‖eval (u.evaluation_2 p) (map (algebraMap k ℂ) A)‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) ^ E ≤
      c * ‖eval (u.evaluation_2 p) (map (algebraMap k ℂ) B)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := by
  classical
  let x_cons_one_vars : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 fun l => X l
  let galois_lattice_torsion : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k) := fun b => aeval S A * S b ^ E
  let G : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) k) :=
    fun i => aeval S B * Polynomial.C (Δ ^ E * x_cons_one_vars i ^ j)
  have hcons : ∀ i, aeval ξ (x_cons_one_vars i) = (Fin.cons 1 ξ : Fin (n + 1) → K) i := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [x_cons_one_vars]
  have h_aeval_cons : ∀ (z : complex_vector_main_multivariable_approximation n) i, aeval z (x_cons_one_vars i) = (Fin.cons 1 z : Fin (n + 1) → ℂ) i := by
    intro z i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [x_cons_one_vars]
  have hdom : ∀ b, valuation_dominance_condition_main_multivariable_approximation k (fun i => mv_eval_at_point ξ t (G i)) (mv_eval_at_point ξ t (galois_lattice_torsion b)) := by
    intro b
    have h := (cone_witt_cond b).le_mul_left_mono (aeval ξ Δ ^ (e + E) * aeval Y.x B)
    convert h using 1
    · funext i
      simp only [G, map_mul, eval_homogeneous_aeval_S hS hB, eval_const_eq_aeval, map_pow, hcons]
      ring
    · simp only [galois_lattice_torsion, map_mul, map_pow, eval_homogeneous_aeval_S hS hA, eval_S_i_eq_delta_times_xi hS, ← hsA]
      ring
  choose c hc using fun b => hBD k K (Fin (n + 1)) n ξ t Δ Z (galois_lattice_torsion b) G morphism_evaluation_at_points (hdom b)
  refine ⟨(Y.M + 1 : ℝ) ^ E * (n + 1) * ∑ b, |c b|, fun p hp => ?_⟩
  have hD : eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 := hp.2
  have h_aeval_eq_eval : aeval p.1 Δ = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds := by rw [morphism_evaluation_at_points.1, eval_map_eq_aeval_algebraic_evaluation_inductive_step]
  have h_point_map_additive : ∀ b, point_map_additive p (galois_lattice_torsion b) = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval (u.evaluation_2 p) (map (algebraMap k ℂ)
      A) *
      (eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds * u.evaluation_2 p b) ^ E := by
    intro b
    simp only [galois_lattice_torsion, map_mul, map_pow, eval_homogeneous_aeval_S_at_point he hnum hp hA, eval_S_i_at_point he hnum hp]
  have point_map_eval : ∀ i, point_map_additive p (G i) = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval (u.evaluation_2 p) (map (algebraMap k ℂ) B)
      *
      (eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j) := by
    intro i
    simp only [G, map_mul, eval_homogeneous_aeval_S_at_point he hnum hp hB, complex_eval_poly_constant, map_pow, h_aeval_cons, h_aeval_eq_eval]
  obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun b => ‖u.evaluation_2 p b‖ ^ 2)
      Finset.univ_nonempty
  have h_sum_nonneg_5 : 0 ≤ squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) ≤ (Y.M + 1 : ℝ) * ‖u.evaluation_2 p b‖ ^ 2 := by
    calc squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) ≤ ∑ _i : Fin (Y.M + 1), ‖u.evaluation_2 p b‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hbmax i (Finset.mem_univ i)
      _ = _ := by simp
  set a := ‖eval (u.evaluation_2 p) (map (algebraMap k ℂ) A)‖ ^ 2
  set β := ‖eval (u.evaluation_2 p) (map (algebraMap k ℂ) B)‖ ^ 2
  set W := ∑ i, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i‖ ^ 2) ^ j
  have h1 := hc b p hp
  simp only [← complex_eval_eq_map_then_eval, h_point_map_additive, point_map_eval, squared_norm_sum_main_multivariable_approximation] at h1
  have hX : ‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval (u.evaluation_2 p) (map (algebraMap k ℂ) A) * (eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds *
      u.evaluation_2 p b) ^ E‖ ^ 2
      = (‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ 2) ^ (e + E) * (a * (‖u.evaluation_2 p b‖ ^ 2) ^ E) := by
    simp only [a, norm_mul, norm_pow]; ring
  have hY : ∑ i, ‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval (u.evaluation_2 p) (map (algebraMap k ℂ) B) *
      (eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j)‖ ^ 2 =
        (‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ 2) ^ (e + E) * (β * W) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, norm_mul, norm_pow]; ring
  rw [hX, hY] at h1
  have hpos : 0 < (‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ 2) ^ (e + E) := by positivity
  have h2 : a * (‖u.evaluation_2 p b‖ ^ 2) ^ E ≤ c b * (β * W) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ c b * ((‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ 2) ^ (e + E) * (β * W)) := h1
      _ = _ := by ring
  have hW : W ≤ (n + 1) * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := by
    calc W ≤ ∑ _i : Fin (n + 1), (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (cons_one_sq_norm_bound p.1 i) j
      _ = _ := by simp
  have hβ : 0 ≤ β := sq_nonneg _
  have h_w_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  have hcb : |c b| ≤ ∑ b, |c b| := Finset.single_le_sum (f := fun b => |c b|) (fun _ _ => abs_nonneg
      _)
    (Finset.mem_univ b)
  have h3 : c b * (β * W) ≤ |c b| * (β * ((n + 1) * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hβ h_w_nonneg)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hβ) (abs_nonneg _))
  have h_sq_norm_nonneg : 0 ≤ squared_norm_sum_main_multivariable_approximation p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnp : 0 ≤ (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := pow_nonneg (by linarith) _
  calc a * squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) ^ E ≤ a * ((Y.M + 1 : ℝ) * ‖u.evaluation_2 p b‖ ^ 2) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_sum_nonneg_5 analytic_at_squared_norm E) (sq_nonneg _)
    _ = (Y.M + 1 : ℝ) ^ E * (a * (‖u.evaluation_2 p b‖ ^ 2) ^ E) := by rw [mul_pow]; ring
    _ ≤ (Y.M + 1 : ℝ) ^ E * (|c b| * (β * ((n + 1) * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j) * |c b| := by ring
    _ ≤ ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j) * ∑ b, |c b| :=
        mul_le_mul_of_nonneg_left hcb (mul_nonneg (mul_nonneg (by positivity) hβ) hnp)
    _ = _ := by ring

end bounded_height_framework.main_multivariable_approximation.homogenization_evaluation

namespace bounded_height_framework.main_multivariable_approximation

open homogenization_evaluation in
theorem polynomial_ratio_implies_cone_nonvanishing : cone_nonvanishing_existence_from_ratio_bounds := by
  intro hBD h_finrank_le_s k K _ _ _ _ n Y C ξ t Δ Z u m j s δ hC h_special_eigenvector hm hj hs cone_witt_cond
  classical
  obtain ⟨morphism_evaluation_at_points, he, hnum⟩ := h_special_eigenvector
  choose S h_choice_10 hS using hnum
  obtain ⟨e, B, F, hB, hF, hb_ne_zero, hz⟩ := dual_basis_of_independent Y
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, s] : Fin n ⊕ Fin 3 → K)
  have h_aeval_simp : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  have hsA : s * aeval Y.x (X 0 * B) = aeval Y.x (F (.inr 2)) := by
    rw [h_aeval_simp]; simpa using hz (.inr 2)
  obtain ⟨c, hc⟩ := inverse_bounded hBD Y morphism_evaluation_at_points he S h_choice_10 hS cone_witt_cond (hF (.inr 2)) hB1 hsA
  have existence_special_eigenvector := bounded_point_existence Y hC morphism_evaluation_at_points he S h_choice_10 hS hB hF hb_ne_zero (fun i => by simpa using hz (.inl i))
    (by simpa using hz (.inr 0)) (by simpa using hz (.inr 1))
  have hAB : aeval Y.x (F (.inr 2) * (X 0 * B)) ≠ 0 := by
    rw [map_mul, ← hsA, h_aeval_simp]
    exact mul_ne_zero (mul_ne_zero hs hb_ne_zero) hb_ne_zero
  obtain ⟨S₀, h₀, hh₀, h_regulator_bound⟩ := morphism_evaluation_at_points.2.2 (aeval Y.x (F (.inr 2) * (X 0 * B)))⁻¹
  have homogeneous_prod : (F (.inr 2) * (X 0 * B)).IsHomogeneous ((e + 1) + (e + 1)) := (hF _).mul hB1
  refine ⟨map (algebraMap k ℂ) h₀, fun h => hh₀ (map_injective _ (algebraMap k ℂ).injective (by
      simpa using h)),
    fun p hp hph => h_finrank_le_s Y.M n (e + 1) m j C Z u _ _ δ c ((hF _).map _) (hB1.map _) hm hj existence_special_eigenvector hc p hp
        ?_⟩
  have complex_sign_to_zmod2 : mv_eval_at_point ξ t (aeval S (F (.inr 2) * (X 0 * B)) * S₀) =
      mv_eval_at_point ξ t (Polynomial.C (Δ ^ ((e + 1) + (e + 1)) * h₀)) := by
    rw [map_mul, eval_homogeneous_aeval_S hS homogeneous_prod, eval_poly_over_mv_poly_eq_alt ξ t S₀, ← h_regulator_bound, eval_const_eq_aeval, mul_assoc,
      mul_inv_cancel_left₀ hAB, map_mul, map_pow]
  have h_witt_cond := morphism_evaluation_at_points.evaluation_well_defined_on_equivalence_main_multivariable_approximation complex_sign_to_zmod2 hp
  rw [map_mul (point_map_additive p), eval_homogeneous_aeval_S_at_point he h_choice_10 hp homogeneous_prod, complex_eval_poly_constant, map_mul (aeval p.1),
      map_pow (aeval p.1),
    show aeval p.1 Δ = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds by rw [morphism_evaluation_at_points.1, eval_map_eq_aeval_algebraic_evaluation_inductive_step], ← eval_map_eq_aeval_algebraic_evaluation_inductive_step p.1 h₀,
    map_mul (map (algebraMap k ℂ))] at h_witt_cond
  intro h0
  rw [h0, mul_zero, zero_mul] at h_witt_cond
  exact mul_ne_zero (pow_ne_zero _ hp.2) hph h_witt_cond.symm

end bounded_height_framework.main_multivariable_approximation
