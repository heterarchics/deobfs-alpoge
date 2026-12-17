import Proofs.cone_existence_chain
import Proofs.alg_hom_eval_lift

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.homogenization_evaluation

open bounded_height_framework.main_multivariable_approximation.homogenization_evaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} [Algebra k ℂ]

section auxiliary_prop_structure

variable {M : ℕ} {Z : implicit_function_data_main_multivariable_approximation n} {num : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)}
  {S : Fin (M + 1) → Polynomial (MvPolynomial (Fin n) k)}

theorem equals_eval_times_coefficient (hnum : ∀ i, num i = map_polynomial_to_complex (S i)) {p : complex_vector_main_multivariable_approximation n × ℂ} (hp : p ∈ Z.cone_set)
    (i : Fin (M + 1)) : point_map_additive p (S i) = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds * Z.ratio_def num 1 p i := by
  have h : Z.ratio_def num 1 p i = point_map_additive p (S i) / eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds := by
    simp only [implicit_function_data_main_multivariable_approximation.ratio_def, pow_one, hnum, complex_eval_eq_map_then_eval]
  rw [h, mul_div_cancel₀ _ hp.2]

theorem homogeneous_aeval_eval_identity (hnum : ∀ i, num i = map_polynomial_to_complex (S i)) {p : complex_vector_main_multivariable_approximation n × ℂ} (hp : p ∈ Z.cone_set)
    {e : ℕ} {P : MvPolynomial (Fin (M + 1)) k} (hP : P.IsHomogeneous e) :
    point_map_additive p (aeval S P) =
      eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval (Z.ratio_def num 1 p) (map (algebraMap k ℂ) P) := by
  rw [← complex_eval_alg_hom_eq_underlying, alg_hom_commutes_with_aeval_homogenization_evaluation]
  simp only [complex_eval_alg_hom_eq_underlying, equals_eval_times_coefficient hnum hp, eval_map_eq_aeval_algebraic_evaluation_inductive_step]
  exact aeval_homogeneous_scaling_homogenization_evaluation hP _ _

end auxiliary_prop_structure

theorem existence_point_in_Z_set (Y : presentation_data_descent_data_frobenius_lifting k K) {V : Set (complex_vector_main_multivariable_approximation (Y.M + 1))} {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n}
    {num : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hC : cone_membership_condition_main_multivariable_approximation (k := k) Y.x V)
    (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k))
    (hnum : ∀ i, num i = map_polynomial_to_complex (S i)) (hS : ∀ i, eval_poly_at_point_lift_preservation_main_theorems ξ t (S i) = aeval ξ Δ * Y.x i)
    {e : ℕ} {B : MvPolynomial (Fin (Y.M + 1)) k}
    {F : Fin n ⊕ Fin 3 → MvPolynomial (Fin (Y.M + 1)) k}
    (hB : B.IsHomogeneous e) (hF : ∀ l, (F l).IsHomogeneous (e + 1)) (hb_ne_zero : aeval Y.x B ≠ 0)
    (hξ : ∀ i, ξ i * aeval Y.x B = aeval Y.x (F (.inl i)))
    (ht : t * aeval Y.x B = aeval Y.x (F (.inr 0)))
    (hd : (aeval ξ Δ)⁻¹ * aeval Y.x B = aeval Y.x (F (.inr 1))) (y : complex_vector_main_multivariable_approximation (Y.M + 1)) (hy : y ∈ V)
    (eval_ne_zero : eval y (map (algebraMap k ℂ) (X 0 * B)) ≠ 0) :
    ∃ p ∈ Z.cone_set, y = y 0 • Z.ratio_def num 1 p := by
  rw [eval_map_eq_aeval_algebraic_evaluation_inductive_step] at eval_ne_zero
  have hy0 : y 0 ≠ 0 := fun h => eval_ne_zero (by simp [h])
  have h_aeval_ne_zero_4 : aeval y B ≠ 0 := fun h => eval_ne_zero (by simp [h])
  have h_aeval_simp : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  let G : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k :=
    Sum.elim F fun i => X i * B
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
  have complex_sign_to_zmod2 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w (lift a b P) = eval_poly_at_point_lift_preservation_main_theorems ξ t P :=
      fun P => by
    rw [lift_aeval_commutes, hwa, hwb]; rfl
  have existence_special_eigenvector : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w' (lift a b P) = point_map_additive p P :=
      fun P => by
    rw [lift_aeval_commutes]; rfl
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
    have hu : Z.ratio_def num 1 p i = y i / y 0 := by
      simp only [implicit_function_data_main_multivariable_approximation.ratio_def, pow_one, hnum, ← complex_eval_eq_map_then_eval, ← morphism_evaluation_at_points.complex_eval_of_constant_delta]
      rw [hc i, mul_div_cancel_left₀ _ (by rwa [morphism_evaluation_at_points.complex_eval_of_constant_delta])]
    rw [Pi.smul_apply, smul_eq_mul, hu, mul_div_cancel₀ _ hy0]

theorem norm_bound_ratio_polynomials (hBD : bounded_ratio_of_polynomial_evaluations) (Y : presentation_data_descent_data_frobenius_lifting k K) {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n}
    {num : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z)
    (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k))
    (hnum : ∀ i, num i = map_polynomial_to_complex (S i)) (hS : ∀ i, eval_poly_at_point_lift_preservation_main_theorems ξ t (S i) = aeval ξ Δ * Y.x i)
    {E j e : ℕ} {s : K} (cone_witt_cond : bounded_degree_polynomial_family k Y.x ξ E j s) {A B : MvPolynomial (Fin (Y.M + 1)) k}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hsA : s * aeval Y.x B = aeval Y.x A) :
    ∃ c : ℝ, ∀ p ∈ Z.cone_set,
      ‖eval (Z.ratio_def num 1 p) (map (algebraMap k ℂ) A)‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def num 1 p) ^ E ≤
      c * ‖eval (Z.ratio_def num 1 p) (map (algebraMap k ℂ) B)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := by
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
  have h_aeval_eq_eval : aeval p.1 Δ = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds := by rw [morphism_evaluation_at_points.1, eval_map_eq_aeval_algebraic_evaluation_inductive_step]
  set v := Z.ratio_def num 1 p
  have h_point_map_additive : ∀ b, point_map_additive p (galois_lattice_torsion b) = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval v (map (algebraMap k ℂ) A) *
      (eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds * v b) ^ E := by
    intro b
    simp only [galois_lattice_torsion, map_mul, map_pow, homogeneous_aeval_eval_identity hnum hp hA, equals_eval_times_coefficient hnum hp, v]
  have point_map_eval : ∀ i, point_map_additive p (G i) = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval v (map (algebraMap k ℂ) B) *
      (eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j) := by
    intro i
    simp only [G, map_mul, homogeneous_aeval_eval_identity hnum hp hB, complex_eval_poly_constant, map_pow, h_aeval_cons, h_aeval_eq_eval, v]
  obtain ⟨b, -, hbmax⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖v b‖ ^ 2) Finset.univ_nonempty
  have h_sum_nonneg_5 : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation v ≤ (Y.M + 1 : ℝ) * ‖v b‖ ^ 2 := by
    calc squared_norm_sum_main_multivariable_approximation v ≤ ∑ _i : Fin (Y.M + 1), ‖v b‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hbmax i (Finset.mem_univ i)
      _ = _ := by simp
  set a := ‖eval v (map (algebraMap k ℂ) A)‖ ^ 2
  set β := ‖eval v (map (algebraMap k ℂ) B)‖ ^ 2
  set W := ∑ i, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i‖ ^ 2) ^ j
  have h1 := hc b p hp
  simp only [← complex_eval_eq_map_then_eval, h_point_map_additive, point_map_eval, squared_norm_sum_main_multivariable_approximation] at h1
  have hX :
      ‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval v (map (algebraMap k ℂ) A) * (eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds * v b) ^ E‖ ^ 2
      = (‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ 2) ^ (e + E) * (a * (‖v b‖ ^ 2) ^ E) := by
    simp only [a, norm_mul, norm_pow]; ring
  have hY : ∑ i, ‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ e * eval v (map (algebraMap k ℂ) B) *
      (eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j)‖ ^ 2 =
        (‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ 2) ^ (e + E) * (β * W) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, norm_mul, norm_pow]; ring
  rw [hX, hY] at h1
  have hpos : 0 < (‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ 2) ^ (e + E) := by
    have := hp.2
    positivity
  have h2 : a * (‖v b‖ ^ 2) ^ E ≤ c b * (β * W) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ c b * ((‖eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds‖ ^ 2) ^ (e + E) * (β * W)) := h1
      _ = _ := by ring
  have hW : W ≤ (n + 1) * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := by
    calc W ≤ ∑ _i : Fin (n + 1), (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (cons_one_sq_norm_bound p.1 i) j
      _ = _ := by simp
  have hβ : 0 ≤ β := sq_nonneg _
  have h_w_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  have hcb : |c b| ≤ ∑ b, |c b| :=
    Finset.single_le_sum (f := fun b => |c b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have h3 : c b * (β * W) ≤ |c b| * (β * ((n + 1) * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hβ h_w_nonneg)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hβ) (abs_nonneg _))
  have h_sq_norm_nonneg : 0 ≤ squared_norm_sum_main_multivariable_approximation p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnp : 0 ≤ (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := pow_nonneg (by linarith) _
  calc a * squared_norm_sum_main_multivariable_approximation v ^ E ≤ a * ((Y.M + 1 : ℝ) * ‖v b‖ ^ 2) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_sum_nonneg_5 analytic_at_squared_norm E) (sq_nonneg _)
    _ = (Y.M + 1 : ℝ) ^ E * (a * (‖v b‖ ^ 2) ^ E) := by rw [mul_pow]; ring
    _ ≤ (Y.M + 1 : ℝ) ^ E * (|c b| * (β * ((n + 1) * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j) * |c b| := by ring
    _ ≤ ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j) * ∑ b, |c b| :=
        mul_le_mul_of_nonneg_left hcb (mul_nonneg (mul_nonneg (by positivity) hβ) hnp)
    _ = _ := by ring

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.homogenization_evaluation

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

open bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.homogenization_evaluation bounded_height_framework.main_multivariable_approximation.homogenization_evaluation in
theorem polynomial_ratio_implies_cone_nonvanishing : cone_nonvanishing_existence_from_ratio_bounds := by
  intro hBD h_finrank_le_s k K _ _ _ _ n Y C ξ t Δ Z u m j s δ hC h_special_eigenvector hm hj hs cone_witt_cond
  classical
  obtain ⟨morphism_evaluation_at_points, hnum⟩ := h_special_eigenvector
  choose S h_choice_10 hS using hnum
  obtain ⟨e, B, F, hB, hF, hb_ne_zero, hz⟩ := dual_basis_of_independent Y
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, s] : Fin n ⊕ Fin 3 → K)
  have h_aeval_simp : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  have hsA : s * aeval Y.x (X 0 * B) = aeval Y.x (F (.inr 2)) := by
    rw [h_aeval_simp]; simpa using hz (.inr 2)
  obtain ⟨c, hc⟩ := norm_bound_ratio_polynomials hBD Y morphism_evaluation_at_points S h_choice_10 hS cone_witt_cond (hF (.inr 2)) hB1 hsA
  have existence_special_eigenvector := existence_point_in_Z_set Y hC morphism_evaluation_at_points S h_choice_10 hS hB hF hb_ne_zero (fun i => by simpa using hz (.inl i))
    (by simpa using hz (.inr 0)) (by simpa using hz (.inr 1))
  have hAB : aeval Y.x (F (.inr 2) * (X 0 * B)) ≠ 0 := by
    rw [map_mul, ← hsA, h_aeval_simp]
    exact mul_ne_zero (mul_ne_zero hs hb_ne_zero) hb_ne_zero
  obtain ⟨S₀, h₀, hh₀, h_regulator_bound⟩ := morphism_evaluation_at_points.2.2 (aeval Y.x (F (.inr 2) * (X 0 * B)))⁻¹
  have homogeneous_prod : (F (.inr 2) * (X 0 * B)).IsHomogeneous ((e + 1) + (e + 1)) := (hF _).mul hB1
  refine ⟨map (algebraMap k ℂ) h₀,
    fun h => hh₀ (map_injective _ (algebraMap k ℂ).injective (by simpa using h)),
    fun p hp hph => h_finrank_le_s Y.M n (e + 1) m j C Z u _ _ δ c ((hF _).map _) (hB1.map _) hm hj existence_special_eigenvector hc p hp
      ?_⟩
  have complex_sign_to_zmod2 : mv_eval_at_point ξ t (aeval S (F (.inr 2) * (X 0 * B)) * S₀) =
      mv_eval_at_point ξ t (Polynomial.C (Δ ^ ((e + 1) + (e + 1)) * h₀)) := by
    rw [map_mul, eval_homogeneous_aeval_S hS homogeneous_prod, eval_poly_over_mv_poly_eq_alt ξ t S₀, ← h_regulator_bound, eval_const_eq_aeval, mul_assoc,
      mul_inv_cancel_left₀ hAB, map_mul, map_pow]
  have h_witt_cond := morphism_evaluation_at_points.evaluation_well_defined_on_equivalence_main_multivariable_approximation complex_sign_to_zmod2 hp
  rw [map_mul (point_map_additive p), homogeneous_aeval_eval_identity h_choice_10 hp homogeneous_prod, complex_eval_poly_constant, map_mul (aeval p.1),
      map_pow (aeval p.1), show aeval p.1 Δ = eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds by rw [morphism_evaluation_at_points.1, eval_map_eq_aeval_algebraic_evaluation_inductive_step],
    ← eval_map_eq_aeval_algebraic_evaluation_inductive_step p.1 h₀, map_mul (map (algebraMap k ℂ))] at h_witt_cond
  intro h0
  rw [h0, mul_zero, zero_mul] at h_witt_cond
  exact mul_ne_zero (pow_ne_zero _ hp.2) hph h_witt_cond.symm

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
