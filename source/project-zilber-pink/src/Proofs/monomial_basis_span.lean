import Mathlib
import Proofs.monomial_span_vanishing
import Proofs.abc_approximation_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.polynomial_vanishing_cardinality_bound

open Metric Finset

noncomputable section

variable {n : ℕ}

abbrev bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound (S₀ : Finset (Fin n)) (E : ℕ) : Type := S₀ → Fin (E + 1)

def height_bound_monomial_system (S₀ : Finset (Fin n)) (E : ℕ) : ℕ := Fintype.card (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound S₀ E)

def isomorphism_property_F (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (height_bound_monomial_system S₀ E)) (q : ℂ) : ℂ :=
  ∏ s : S₀, P.φ s q ^ (((Fintype.equivFin (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound S₀ E)).symm k s : ℕ))

theorem monomial_basis_differentiable (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (height_bound_monomial_system S₀ E)) :
    DifferentiableOn ℂ (isomorphism_property_F P S₀ E k) (ball 0 1) := by
  unfold isomorphism_property_F
  exact DifferentiableOn.fun_finsetProd (fun s _ => (P.diff s).pow _)

theorem monomial_basis_indexing (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun q => ∏ s : S₀, P.φ s q ^ d s) =
      isomorphism_property_F P S₀ E (Fintype.equivFin (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound S₀ E) (fun s => ⟨d s, Nat.lt_succ_of_le (hd s)⟩)) := by
  funext q
  simp [isomorphism_property_F]

theorem mv_poly_linear_combination_of_basis (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (height_bound_monomial_system S₀ E) → ℂ, ∀ q, MvPolynomial.eval (fun s : S₀ => P.φ s q) Q =
      ∑ k, w k * isomorphism_property_F P S₀ E k q := by
  have hmem : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) ∈
      Submodule.span ℂ (Set.range (isomorphism_property_F P S₀ E)) := by
    have h : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun q => ∏ s : S₀, P.φ s q ^ d s) := by
      funext q
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    refine Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    rw [monomial_basis_indexing P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))]
    exact Set.mem_range_self _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨c, fun q => ?_⟩
  have h := congrFun hc q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact h.symm

def scaled_basis_function (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (E : ℕ) (integrable_fderiv_smul : Fin (n * E + 1) × Fin (height_bound_monomial_system S₀ E))
    (u : ℂ) : ℂ :=
  u ^ (integrable_fderiv_smul.1 : ℕ) * isomorphism_property_F P S₀ E integrable_fderiv_smul.2 (exp_decay_factor u)

theorem beta_product_in_span (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun u => ∏ s : S₀, P.β u s ^ d s) ∈ Submodule.span ℂ (Set.range (scaled_basis_function P S₀ E)) := by
  classical
  have h : (fun u => ∏ s : S₀, P.β u s ^ d s) =
      ∑ p ∈ Fintype.piFinset (fun s : S₀ => Finset.range (d s + 1)),
        (∏ s : S₀, ((P.e s : ℂ) ^ (p s) * ((d s).choose (p s) : ℂ))) •
          (fun u => u ^ (∑ s, p s) * ∏ s : S₀, P.φ s (exp_decay_factor u) ^ (d s - p s)) := by
    funext u
    simp only [analytic_data_structure.β, add_pow, Finset.prod_univ_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun s _ => ?_)
    ring
  rw [h]
  refine Submodule.sum_mem _ (fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  have hp' : ∀ s, p s ≤ d s := fun s => by
    have := Fintype.mem_piFinset.1 hp s
    simp only [Finset.mem_range] at this
    omega
  have hsum : ∑ s, p s ≤ n * E := by
    calc ∑ s, p s ≤ ∑ _s : S₀, E := Finset.sum_le_sum (fun s _ => (hp' s).trans (hd s))
      _ = S₀.card * E := by simp
      _ ≤ n * E := by
        apply Nat.mul_le_mul_right
        simpa using S₀.card_le_univ
  refine ⟨(⟨∑ s, p s, Nat.lt_succ_of_le hsum⟩,
    Fintype.equivFin (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bound S₀ E) (fun s => ⟨d s - p s, by have := hd s; omega⟩)), ?_⟩
  funext u
  simp [scaled_basis_function, isomorphism_property_F]

theorem beta_mv_poly_evaluation_expansion (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (n * E + 1) → Fin (height_bound_monomial_system S₀ E) → ℂ, ∀ u,
      MvPolynomial.eval (fun s : S₀ => P.β u s) Q = abc_analytic_foundation.A.weighted_polynomial_sum_abc_approximation_bounds (isomorphism_property_F P S₀ E) w u := by
  have hmem : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) ∈
      Submodule.span ℂ (Set.range (scaled_basis_function P S₀ E)) := by
    have h : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun u => ∏ s : S₀, P.β u s ^ d s) := by
      funext u
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (beta_product_in_span P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨fun i k => c (i, k), fun u => ?_⟩
  have h := congrFun hc u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [scaled_basis_function, abc_analytic_foundation.A.weighted_polynomial_sum_abc_approximation_bounds, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem independent_polynomial_nonvanishing (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (Q : MvPolynomial S₀ ℂ)
    (hQ : Q ≠ 0) : ∃ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (fun s : S₀ => P.β u s) Q ≠ 0 := by
  by_contra h
  push Not at h
  exact hQ (hI Q h)

theorem transform_maps_to_unit_ball {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) : exp_decay_factor u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, q_param_norm_formula]
  have : 0 < u.im := hu
  have h : -2 * Real.pi * u.im < 0 := by nlinarith [Real.pi_pos]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 h
    _ = 1 := Real.exp_zero

theorem mobius_in_closed_ball_quarter {u : ℂ} (hu : u ∈ R) : exp_decay_factor u ∈ closedBall (0 : ℂ) (1 / 4) := by
  rw [mem_closedBall_zero_iff, q_param_norm_formula]
  have h1 : 1 ≤ u.im := hu.2.2
  have h2 : Real.exp (-2 * Real.pi * u.im) ≤ Real.exp (-(2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h3 := Real.add_one_le_exp (2 * Real.pi)
  have h4 : Real.exp (-(2 * Real.pi)) * Real.exp (2 * Real.pi) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 := Real.pi_gt_three
  have reduction_coordinate_height_dichotomy := Real.exp_pos (-(2 * Real.pi))
  nlinarith

theorem e_zero_is_one (P : analytic_data_structure n) (k : Fin n) (h : ∃ w : ℂ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, P.β u k = w) : P.e k = 0 := by
  obtain ⟨w, hw⟩ := h
  by_contra kernel_nonzero
  have he : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 kernel_nonzero
  have hB : 0 ≤ P.B := (norm_nonneg _).trans (P.bound k 0 (by simp))
  set t : ℝ := ‖w‖ + P.B + 1 with ht
  have h_t_pos : 0 < t := by positivity
  have hu : ((t : ℂ) * Complex.I) ∈ bounded_coefficient_condition_bounded_growth_radical := by
    show 0 < ((t : ℂ) * Complex.I).im
    simpa using h_t_pos
  have hb := P.bound k _ (transform_maps_to_unit_ball hu)
  have hw' := hw _ hu
  simp only [analytic_data_structure.β] at hw'
  have h1 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ = (P.e k : ℝ) * t := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos h_t_pos, mul_one]
  have h2 : (P.e k : ℂ) * ((t : ℂ) * Complex.I) = w - P.φ k (exp_decay_factor ((t : ℂ) * Complex.I)) := by
    rw [← hw']; ring
  have h3 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ ≤ ‖w‖ + P.B := by
    rw [h2]; exact (norm_sub_le _ _).trans (by linarith)
  rw [h1] at h3
  nlinarith

theorem equal_mobius_image_card_le_three (A : Finset ℂ) (hA : (A : Set ℂ) ⊆ R) (hs : ∀ u ∈ A, ∀ v ∈ A, exp_decay_factor u = exp_decay_factor v) :
    A.card ≤ 3 := by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨u0, hu0⟩
  · simp [h]
  have hsub : A ⊆ {u0 - 1, u0, u0 + 1} := by
    intro v boolean_component_weight
    have he := hs v boolean_component_weight u0 hu0
    unfold exp_decay_factor at he
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (2 * Real.pi * Complex.I : ℂ) * (v - u0 - m) = 0 := by linear_combination hm
    have h3 : v = u0 + m := by
      have := (mul_eq_zero.1 h2).resolve_left hI
      linear_combination this
    have hasFDeriv_re_of_hasDerivAt : v.re = u0.re + m := by rw [h3]; simp
    have hv' := hA boolean_component_weight
    have hu' := hA hu0
    simp only [R, Set.mem_ofPred_eq] at hv' hu'
    have hm1 : (m : ℝ) ≤ 1 := by linarith
    have exponential_inverse_for_level_two : (-1 : ℝ) ≤ m := by linarith
    have h_mul_le_mul_5 : m ≤ 1 := by exact_mod_cast hm1
    have h_mul_le_mul_14 : -1 ≤ m := by exact_mod_cast exponential_inverse_for_level_two
    have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases this with h | h | h <;> subst h <;> simp [h3] <;> ring_nf <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem singleton_index_beta_unique (ring_int_embedding : Fin 8) (d : ℕ) :
    ∀ β ∈ supported_antidiagonal_tuple {ring_int_embedding} d, ∀ β' ∈ supported_antidiagonal_tuple {ring_int_embedding} d, β = β' := by
  have key : ∀ γ ∈ supported_antidiagonal_tuple {ring_int_embedding} d, γ = Pi.single ring_int_embedding d := by
    intro γ hγ
    simp only [supported_antidiagonal_tuple, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_singleton] at hγ
    funext j
    by_cases hj : j = ring_int_embedding
    · subst hj
      rw [← hγ.1, Finset.sum_eq_single j (fun b _ hb => hγ.2 b hb) (by simp)]
      simp
    · rw [hγ.2 j hj]
      simp [hj]
  intro β hβ β' hβ'
  rw [key β hβ, key β' hβ']

theorem log_squared_bound_by_power_polynomial_vanishing_cardinality_bound (T a : ℝ) (hT : 1 ≤ T) (ha : 0 < a) : Real.log T ^ 2 ≤ (2 / a) ^ 2 * T ^ a := by
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ T) (by linarith : 0 < a / 2)
  have h0 := Real.log_nonneg hT
  have h1 : Real.log T ^ 2 ≤ (T ^ (a / 2) / (a / 2)) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h2 : (T ^ (a / 2)) ^ 2 = T ^ a := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by linarith)]
    ring_nf
  calc Real.log T ^ 2 ≤ (T ^ (a / 2) / (a / 2)) ^ 2 := h1
    _ = (2 / a) ^ 2 * (T ^ (a / 2)) ^ 2 := by field_simp
    _ = (2 / a) ^ 2 * T ^ a := by rw [h2]

open scoped Classical in
theorem card_bound_by_covering (pure_shimura_bounds_composite_structure : Finset ℂ) (m : ℕ) (W : Fin m → Set ℂ) (hcov : ∀ u ∈ pure_shimura_bounds_composite_structure, ∃ j, u ∈ W j)
    (B : ℝ) (hB : ∀ j, ((pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j)).card : ℝ) ≤ B) : (pure_shimura_bounds_composite_structure.card : ℝ) ≤ m * B := by
  have hsub : pure_shimura_bounds_composite_structure ⊆ Finset.univ.biUnion (fun j => pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j)) := by
    intro u hu
    obtain ⟨j, hj⟩ := hcov u hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨j, hu, hj⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : (pure_shimura_bounds_composite_structure.card : ℝ) ≤ ∑ j, ((pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j)).card : ℝ) := by exact_mod_cast h1
  calc (pure_shimura_bounds_composite_structure.card : ℝ) ≤ ∑ j, ((pure_shimura_bounds_composite_structure.filter (fun u => u ∈ W j)).card : ℝ) := h2
    _ ≤ ∑ _j : Fin m, B := Finset.sum_le_sum (fun j _ => hB j)
    _ = m * B := by simp

theorem finite_set_ncard_bound_polynomial_vanishing_cardinality_bound (A : Set ℂ) (B : ℝ) (h : ∀ pure_shimura_bounds_composite_structure : Finset ℂ, (pure_shimura_bounds_composite_structure : Set ℂ) ⊆ A → (pure_shimura_bounds_composite_structure.card : ℝ) ≤ B) :
    A.Finite ∧ (A.ncard : ℝ) ≤ B := by
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈B⌉₊ + 1)
    have h1 := h t ht
    rw [hc] at h1
    push_cast at h1
    linarith [Nat.le_ceil B]
  refine ⟨hfin, ?_⟩
  have h1 := h hfin.toFinset (by simp)
  rwa [Set.ncard_eq_toFinset_card A hfin]

def box_theta_transform (P : analytic_data_structure n) {S₀ : Finset (Fin n)} {lifting_with_ring_hom : ℕ} (d : ℕ)
    (Q : size_m_subsets lifting_with_ring_hom → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) :
    (J' : size_m_subsets lifting_with_ring_hom) → ℂ → supported_antidiagonal_subtype J'.1 d → ℂ :=
  fun J' u α => MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α.1)

end

end abc_analytic_foundation.H.polynomial_vanishing_cardinality_bound
