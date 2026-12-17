import Proofs.integer_solution_bounds
import Proofs.iterated_derivation_flat

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.rho_structure
open Matrix MvPolynomial almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.bounded_integrality
open Finsupp (degree)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (rho_structure integer_matrix_properties)
variable {A S : Type} [CommRing A] [Algebra ℂ A] [CommRing S] {N r j D : ℕ} {R : derivation_eval_structure A N}

theorem eval_expansion_of_power_plus_lower_terms (g : S →+* ℂ) (t : Fin r → A) (y : A) (x : ℕ × (Fin r →₀ ℕ) → S) (w : List (Fin N)) :
    R.cons_vector w ((Polynomial.X ^ D + lo j D x).eval₂ (eval₂Hom ((algebraMap ℂ A).comp g) t) y) =
      R.cons_vector w (y ^ D) + ∑ i ∈ fintype_index r j D, g (x i) * R.cons_vector w (monomial_two_var t i.2 * y ^ i.1) := by
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, lo, Polynomial.eval₂_finsetSum, coincidence, map_add, map_sum, ← coincidence]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.eval₂_monomial, eval₂Hom_monomial, mul_assoc, RingHom.comp_apply, ← Algebra.smul_def, _root_.map_smul, ← coincidence,
    smul_eq_mul]

theorem multinomial_coefficient_norm_bound {z : Fin r → ℂ} {ρ : ℝ} (h : ∀ i, ‖z i‖ ≤ ρ) : ∀ ν, ‖monomial_two_var z ν‖ ≤ ρ ^ degree ν :=
  lift_equiv (by simp) fun ν i k => by
    rw [monomial_product_single_add, degree_single_add, norm_mul, pow_succ]
    exact mul_le_mul k (h i) (norm_nonneg _) ((norm_nonneg _).trans k)

theorem polynomial_coefficient_height_bound_schmidt_subspace_flat_order {x : ℕ × (Fin r →₀ ℕ) → ℤ} {v Y : ℕ} (h : ∀ i ∈ fintype_index r j D, |x i| ≤ 2 ^ v) (l : (fintype_index r j D).card + v ≤ Y)
    (l' : j * D ≤ Y) (e : ℕ) : integer_matrix_properties ((Polynomial.X ^ D + lo j D x).coeff e) Y (2 ^ Y) := fun z ρ h1 h2 => by
  have p : (1 : ℝ) ≤ 2 ^ v * ρ ^ Y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)
  rw [Polynomial.coeff_add, lo, Polynomial.finsetSum_coeff, map_add, map_sum]
  refine (norm_add_le _ _).trans ((add_le_add (le_trans ?_ p) ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _
    (2 ^ v * ρ ^ Y) fun i m => ?_))).trans ?_)
  · rw [Polynomial.coeff_X_pow]
    split_ifs <;> simp
  · rw [Polynomial.coeff_monomial]
    split_ifs
    · rw [aeval_monomial, norm_mul, eq_intCast, Complex.norm_intCast]
      exact mul_le_mul (by exact_mod_cast h i m) ((multinomial_coefficient_norm_bound h2 _).trans (pow_le_pow_right₀ h1 ((graded_index_set_mem.1 m).2.trans_le
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans l')))) (norm_nonneg _) (by positivity)
    · rw [map_zero, norm_zero]
      positivity
  · rw [nsmul_eq_mul, ← one_add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ one_le_two l)) (by positivity)
    rw [pow_add, add_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self) (by positivity)

theorem denominator_clearing_for_multinomial_product {K : vector_field_and_frame_conditions} {M E : ℕ} (p : 0 < E) (d : 2 ^ M ∣ E) {t : Fin r → A} {y : A} (ht : ∀ i, flat_up_to_order R K M (E ^ 1) (t i))
    (hy : flat_up_to_order R K M (E ^ 1) y) (e : ℕ) : ∀ ν, flat_up_to_order R K M (E ^ (2 * e + 2 * degree ν)) (monomial_two_var t ν * y ^ e) :=
  lift_equiv (by simpa using integral_pow_bound p d hy e) fun ν i k => by
    rw [monomial_product_single_add, degree_single_add, mul_right_comm]
    exact (j_cocycle_multiplicative p d k (ht i)).le p (by omega)

theorem galois_descent_polynomial_construction (K : vector_field_and_frame_conditions) [FiniteDimensional ℚ K] {ι : Type} {t : Fin r → A} {f : ι → A} {M : ℕ}
    (h : ∀ a e ν w, w.length ≤ M → R.cons_vector w (monomial_two_var t ν * f a ^ e) ∈ K) {p : Polynomial (MvPolynomial (Fin r) ℂ)} (m : homogeneous_monic_poly j D p)
    (z : ∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) : ∃ P, homogeneous_monic_poly j (Fintype.card (K →ₐ[ℚ] ℂ) * D) P ∧
      (∀ e ν (τ : ℂ ≃+* ℂ), τ ((P.coeff e).coeff ν) = (P.coeff e).coeff ν) ∧
      ∀ a, R.Flat M (P.eval₂ (eval₂Hom ((algebraMap ℂ A).comp (RingHom.id ℂ)) t) (f a)) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have l1 : ∀ x, ∀ y ∈ K, (l (x * y) : ℂ) = l x * y := fun x y k => by
    rw [mul_comm x, mul_comm _ y]; exact congrArg Subtype.val (l.map_smul ⟨y, k⟩ x)
  obtain ⟨q, map_int_poly_to_rat, scale_integer_matrix⟩ : ∃ q : Polynomial (MvPolynomial (Fin r) K), homogeneous_monic_poly j D q ∧
      ∀ a, R.Flat M (q.eval₂ (eval₂Hom ((algebraMap ℂ A).comp (K.val : K →+* ℂ)) t) (f a)) := by
    refine ⟨_, exists_polynomial_x_pow_D_plus_lo fun i => l ((p.coeff i.1).coeff i.2), fun a w k => ?_⟩
    have e := eval_expansion_of_power_plus_lower_terms (R := R) (j := j) (D := D) (RingHom.id ℂ) t (f a) (fun i => (p.coeff i.1).coeff i.2) w
    rw [← m.eq] at e
    have e' := congrArg (fun x => (K.val : K →+* ℂ) (l x)) (e.symm.trans ((congrArg (R.cons_vector w) (z a)).trans ((coincidence R w 0).trans (map_zero _))))
    simp only [map_add, map_sum, map_zero] at e'
    rw [eval_expansion_of_power_plus_lower_terms, ← e']
    exact congrArg₂ (· + ·) (congrArg Subtype.val (LinearMap.congr_fun hl ⟨_, by simpa using h a D 0 w k⟩)).symm
      (Finset.sum_congr rfl fun i _ => (l1 _ _ (h a _ _ w k)).symm)
  refine ⟨_, homogeneous_monic_prod Finset.univ fun σ : K →ₐ[ℚ] ℂ => map_int_poly_to_rat.map (σ : K →+* ℂ), fun e ν τ => ?_, fun a => ?_⟩
  · have k : (∏ σ : K →ₐ[ℚ] ℂ, q.map (MvPolynomial.map (σ : K →+* ℂ))).map (MvPolynomial.map τ.toRingHom) =
        ∏ σ : K →ₐ[ℚ] ℂ, q.map (MvPolynomial.map (σ : K →+* ℂ)) := by
      rw [Polynomial.map_prod]
      refine Eq.trans (Finset.prod_congr rfl fun σ _ => ?_) (Function.Bijective.prod_comp
        (e := fun σ : K →ₐ[ℚ] ℂ => τ.toRingHom.toRatAlgHom.comp σ) (Finite.injective_iff_bijective.1 fun σ σ' c =>
          AlgHom.ext fun x => τ.injective (AlgHom.congr_fun c x)) fun σ => q.map (MvPolynomial.map (σ : K →+* ℂ)))
      rw [Polynomial.map_map]
      exact congrArg (fun g => q.map g) (RingHom.ext fun x => MvPolynomial.map_map _ _ x)
    conv_rhs => rw [← k, Polynomial.coeff_map, coeff_map]
    rfl
  · obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun σ : K →ₐ[ℚ] ℂ => q.map (MvPolynomial.map (σ : K →+* ℂ))) (Finset.mem_univ K.val)
    rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_map, show (eval₂Hom ((algebraMap ℂ A).comp (RingHom.id ℂ)) t).comp
      (MvPolynomial.map (K.val : K →+* ℂ)) = eval₂Hom ((algebraMap ℂ A).comp (K.val : K →+* ℂ)) t from RingHom.ext fun x => eval₂Hom_map_hom _ _ _ x]
    exact flat_mul_right (scale_integer_matrix a) _

theorem rank_condition_gives_homomorphism : integral_lift_result := fun K r _ => by
  obtain ⟨c₀, submatrix_2⟩ := small K
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (K →ₐ[ℚ] ℂ) = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun W => n * W * (W * (n * W) + 1) ^ r := ⟨_, rfl⟩
  have pm : rho_structure m := by
    rw [hm]
    repeat' first | exact .identity_is_polynomial_growth | exact .const _ | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨c, hc⟩ : rho_structure fun W => m W + (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) *
      (n * W + 1) + W * (n * W) + n * W := by
    repeat' first | exact pm | exact .identity_is_polynomial_growth | exact .const _ | apply rho_structure.add | apply rho_structure.mul
  refine ⟨c + n, fun A _ _ N R ι t f j d M H p h p1 p2 two_pow_le_ack_three pow_four_le_two_pow => ?_⟩
  obtain ⟨D₁, zero_pos_def, D1, hD⟩ := integrality_bound_existence h
  have p0 : 0 < D₁ * 2 ^ M := by positivity
  replace hD := fun a m => (hD a m).up ((dvd_mul_right D₁ (2 ^ M)).trans (dvd_pow_self _ one_ne_zero)) (pow_pos p0 1)
  have cons_vector_def := fun a => denominator_clearing_for_multinomial_product (R := R) (t := t) (y := f a) p0 (dvd_mul_left _ _) (fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩))
    fun w l => hD _ (.inr ⟨a, w, l, rfl⟩)
  obtain ⟨P, q_bracket_bound, pm_identity, ev_negation_identity⟩ := galois_descent_polynomial_construction K (fun a e ν w l => (cons_vector_def a e ν w l).1) ⟨p1, rfl, two_pow_le_ack_three⟩ pow_four_le_two_pow
  rw [hn] at q_bracket_bound
  have w_of_WEx_identity : 2 ≤ M + H + j + d + 2 := by omega
  have y := (hc _ w_of_WEx_identity).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c n))
  have d0 := Nat.mul_le_mul (Nat.le_add_left n c) p2
  have d1 : n * p.natDegree ≤ n * (M + H + j + d + 2) := Nat.mul_le_mul_left _ (by omega)
  have d2 := Nat.mul_le_mul (show j ≤ M + H + j + d + 2 by omega) d1
  have e1 : D₁ * 2 ^ M ≤ 2 ^ (3 * (M + H + j + d + 2)) := (Nat.mul_le_mul_right _ D1).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  beta_reduce at y
  generalize n * p.natDegree = D at q_bracket_bound d0 d1 d2
  generalize M + H + j + d + 2 = W at y d1 d2 e1 ⊢
  have c1 : (fintype_index r j D).card ≤ m W := by
    rw [hm]; exact card_equals_ncard.trans (Nat.mul_le_mul d1 (Nat.pow_le_pow_left (Nat.succ_le_succ d2) r))
  obtain ⟨Δ, X, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ := submatrix_2 _ (ι × {w : List (Fin N) // w.length ≤ M}) (fintype_index r j D)
    (fun a i => R.cons_vector a.2 (monomial_two_var t i.2 * f a.1 ^ i.1)) (fun a => R.cons_vector a.2 (f a.1 ^ D)) _ _ _ _ (fun i => (P.coeff i.1).coeff i.2)
    (pow_pos p0 (2 * (n * W) + 2 * (W * (n * W)))) ((Nat.pow_le_pow_left e1 _).trans_eq (pow_mul _ _ _).symm) c1 rfl
    (fun a => ⟨by simpa using (cons_vector_def a.1 D 0 _ a.2.2).le p0 (by rw [map_zero]; omega), fun i k => (cons_vector_def a.1 _ _ _ a.2.2).le p0 (by
      have := (graded_index_set_mem.1 k).2.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have := (graded_index_set_mem.1 k).1
      omega)⟩) (fun i => pm_identity _ _) fun a => by
      have := ev_negation_identity a.1 _ a.2.2
      rw [q_bracket_bound.eq, eval_expansion_of_power_plus_lower_terms] at this
      exact this
  generalize (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) = v at y c0_prime_bound n0_times_c0_cubed_bound
  have k := exists_polynomial_x_pow_D_plus_lo (j := j) (D := D) fun i => (Δ : ℤ) ^ (D - (i.1 + 1)) * X i
  refine ⟨Δ, _, x1, ⟨k.1, k.2.1.trans_le (by omega), polynomial_coefficient_height_bound_schmidt_subspace_flat_order (v := v * (n * W + 1)) (fun i l => ?_) (by omega) (by omega)⟩,
    k.2.1.trans_le d0, k.eval2_scaling_by_power, fun a w l => mul_left_cancel₀ (Nat.cast_ne_zero.2 x1.ne' : (Δ : ℂ) ≠ 0) ?_⟩
  · rw [abs_mul, abs_pow, Nat.abs_cast, pow_mul, pow_succ]
    exact mul_le_mul ((pow_le_pow_left₀ Δ.cast_nonneg (by exact_mod_cast c0_prime_bound) _).trans (pow_le_pow_right₀
      (one_le_pow₀ one_le_two) (by omega))) (n0_times_c0_cubed_bound i l) (abs_nonneg _) (by positivity)
  have s : ∀ (g : A) e, R.cons_vector w (g * ((Δ : A) * f a) ^ e) = Δ ^ e * R.cons_vector w (g * f a ^ e) := fun g e => by
    rw [← map_natCast (algebraMap ℂ A), ← Algebra.smul_def, smul_pow, mul_smul_comm, coincidence, _root_.map_smul, ← coincidence, smul_eq_mul]
  have n_is_positive_choice_cardinality_bounds : Δ * R.cons_vector w (f a ^ D) + ∑ i ∈ fintype_index r j D, X i * R.cons_vector w (monomial_two_var t i.2 * f a ^ i.1) = 0 := delta_le_v0_times_two_pow_T (a, ⟨w, l⟩)
  rw [RingHom.ext_int (Int.castRingHom A) ((algebraMap ℂ A).comp (Int.castRingHom ℂ)), eval_expansion_of_power_plus_lower_terms, mul_zero, ← mul_zero ((Δ : ℂ) ^ D),
    ← n_is_positive_choice_cardinality_bounds, ← one_mul ((_ * f a) ^ D), s, one_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, mul_left_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i k => ?_)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show i.1 + 1 ≤ D from (graded_index_set_mem.1 k).1)
  rw [s, Nat.add_sub_cancel_left, eq_intCast]
  push_cast
  ring

end almost_complex_lattice_automorphic.transcendence_flatness_framework.rho_structure
