import Mathlib
import Proofs.height_theta_series_approximation
import Proofs.number_field_supplements
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.number_field_height_bounds_2
open NumberField theta_series_lie_algebra.number_field_height_bounds_2.height_arithmetic_supplements

theorem product_ge_one_of_each_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem le_prod_of_one_le_number_field_height_bounds_3 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i)
    {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  exact le_mul_of_one_le_right (by linarith [h a ha])
    (product_ge_one_of_each_ge_one _ _ fun i hi => h i (Finset.mem_of_mem_erase hi))

theorem ceiling_bound_with_powers {K : Type*} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) (w : FinitePlace K) :
    max (w x) 1 ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 := by
  classical
  have hfin : (Function.mulSupport fun v : FinitePlace K => max (v x) 1).Finite :=
    Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v boolean_component_weight => by
      simp only [Function.mem_mulSupport] at boolean_component_weight ⊢
      intro h1
      rw [h1] at boolean_component_weight
      simp at boolean_component_weight
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset ∪ {w}) (by
    intro v boolean_component_weight
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Finset.coe_singleton]
    exact Or.inl boolean_component_weight)]
  exact le_prod_of_one_le_number_field_height_bounds_3 (hfin.toFinset ∪ {w}) (fun v : FinitePlace K => max (v x) 1)
    (fun v _ => le_max_right _ _) (Finset.mem_union_right _ (Finset.mem_singleton_self w))

theorem one_le_finite_product_max {K : Type*} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    1 ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 := by
  apply finprod_induction (fun t : ℝ => 1 ≤ t) le_rfl
  · intro a b ha hb
    exact one_le_mul_of_one_le_of_one_le ha hb
  · intro v
    exact le_max_right _ _

theorem infinite_place_le_product {K : Type*} [Field K] [NumberField K] (x : K) (w : InfinitePlace K) :
    w x ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
  classical
  calc w x ≤ max (w x) 1 := le_max_left _ _
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right _ _) (InfinitePlace.mult_pos).ne'
    _ ≤ _ := le_prod_of_one_le_number_field_height_bounds_3 _ (fun v => max (v x) 1 ^ v.mult)
        (fun v _ => one_le_pow₀ (le_max_right _ _)) (Finset.mem_univ w)

theorem one_le_infinite_product_max {K : Type*} [Field K] [NumberField K] (x : K) :
    1 ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
  product_ge_one_of_each_ge_one _ _ fun v _ => one_le_pow₀ (le_max_right _ _)

theorem abs_le_mul_height_one {K : Type*} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) (φ : K →+* ℂ) :
    ‖φ x‖ ≤ Height.mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply]
  exact (infinite_place_le_product x _).trans (le_mul_of_one_le_right (by linarith [one_le_infinite_product_max x]) (one_le_finite_product_max x hx))

theorem finite_place_le_one_of_small_height {K : Type*} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) (hM : Height.mulHeight₁ x < 2)
    (w : FinitePlace K) : w x ≤ 1 := by
  refine not_lt.1 fun h => ?_
  have h2 := finite_place_value_gap w x h
  have h3 := ceiling_bound_with_powers x hx w
  have h4 : ∏ᶠ v : FinitePlace K, max (v x) 1 ≤ Height.mulHeight₁ x := by
    rw [NumberField.mulHeight₁_eq]
    exact le_mul_of_one_le_left (by linarith [one_le_finite_product_max x hx]) (one_le_infinite_product_max x)
  linarith [le_max_left (w x) 1]

theorem mem_ring_of_int_if_finite_places_le_one {K : Type*} [Field K] [NumberField K] (x : K) (h : ∀ w : FinitePlace K, w x ≤ 1) :
    x ∈ (algebraMap (𝓞 K) K).range := by
  apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro v
  have hw := h (FinitePlace.mk v)
  rw [FinitePlace.mk_apply, FinitePlace.norm_def] at hw
  have boolean_component_weight : Valued.v (FinitePlace.embedding v x) = v.valuation K x :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _
  rw [boolean_component_weight] at hw
  refine to_nnreal_le_one_implies_le_one _ ?_ _ (by exact_mod_cast hw)
  have := HeightOneSpectrum.one_lt_absNorm v
  exact_mod_cast this

theorem torsion_bound_number_field_consequence : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.torsion_bound_number_field := by
  refine ⟨5, ?_⟩
  intro k _ x hx0 hL
  set d := Module.finrank ℚ k with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  have iterated_deriv_eq : 24 * d ^ 2 ≤ (d + 2) ^ 5 := by
    have a1 : 27 ≤ (d + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (d + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have a2 : d ^ 2 ≤ (d + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 24 * d ^ 2 ≤ (d + 2) ^ 3 * (d + 2) ^ 2 := Nat.mul_le_mul (by omega) a2
      _ = (d + 2) ^ 5 := by ring
  have h_poly_ineq : (24 : ℝ) * (d : ℝ) ^ 2 ≤ ((d : ℝ) + 2) ^ 5 := by exact_mod_cast iterated_deriv_eq
  have h_zero_smul : 0 ≤ Height.logHeight₁ x := Height.zero_le_logHeight₁ x
  have good_point_struct : 1 ≤ Height.mulHeight₁ x := by
    rw [NumberField.mulHeight₁_eq]
    exact one_le_mul_of_one_le_of_one_le (one_le_infinite_product_max x) (one_le_finite_product_max x hx0)
  have hM : Height.mulHeight₁ x = Real.exp (Height.logHeight₁ x) := by
    rw [Height.logHeight₁_eq_log_mulHeight₁, Real.exp_log (by linarith)]
  have h_j_bound_2 : ∀ n : ℕ, n ≤ 12 * d ^ 2 → Height.mulHeight₁ x ^ n ≤ Real.exp (1 / 2) := by
    intro n hn
    rw [hM, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hnR : (n : ℝ) ≤ 12 * (d : ℝ) ^ 2 := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hnR h_zero_smul, mul_le_mul_of_nonneg_right h_poly_ineq h_zero_smul]
  have h_exp_half_lt_two : Real.exp (1 / 2) < 2 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  have hM2 : Height.mulHeight₁ x < 2 := by
    have := h_j_bound_2 1 (by nlinarith)
    rw [pow_one] at this
    linarith
  obtain ⟨X, hX⟩ := mem_ring_of_int_if_finite_places_le_one x (finite_place_le_one_of_small_height x hx0 hM2)
  have house : ∀ σ : k →ₐ[ℚ] ℂ, ‖σ x‖ ≤ Height.mulHeight₁ x := fun σ => abs_le_mul_height_one x hx0 σ.toRingHom
  have hT : ∀ n : ℕ, ((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℂ) = ∑ σ : k →ₐ[ℚ] ℂ, σ x ^ n := by
    intro n
    have h1 := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x ^ n)
    have h2 := Algebra.coe_trace_int (X ^ n)
    have h3 : ((X ^ n : 𝓞 k) : k) = x ^ n := by
      rw [← hX, ← map_pow]
    rw [h3] at h2
    rw [← h2, map_intCast] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun σ _ => map_pow σ x n
  have hcard : Fintype.card (k →ₐ[ℚ] ℂ) = d := AlgHom.card ℚ k ℂ
  have h_t_upper : ∀ n : ℕ, n ≤ 12 * d ^ 2 → |((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℝ)| < 2 * d := by
    intro n hn
    have e1 : |((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℝ)| = ‖((Algebra.trace ℤ (𝓞 k) (X ^ n) : ℤ) : ℂ)‖ :=
      (Complex.norm_intCast _).symm
    have lifted_derivation_apply : (1 : ℝ) ≤ d := by exact_mod_cast d1
    rw [e1, hT]
    calc ‖∑ σ : k →ₐ[ℚ] ℂ, σ x ^ n‖ ≤ ∑ σ : k →ₐ[ℚ] ℂ, ‖σ x ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ σ : k →ₐ[ℚ] ℂ, Height.mulHeight₁ x ^ n := Finset.sum_le_sum fun σ _ => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (house σ) n
      _ = d * Height.mulHeight₁ x ^ n := by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      _ ≤ d * Real.exp (1 / 2) := mul_le_mul_of_nonneg_left (h_j_bound_2 n hn) (by linarith)
      _ < 2 * d := by nlinarith
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (6 * d) (by omega)
  haveI := Fact.mk hp
  have heq : ∀ m : ℕ, 1 ≤ m → m ≤ d →
      Algebra.trace ℤ (𝓞 k) (X ^ (m * p)) = Algebra.trace ℤ (𝓞 k) (X ^ m) := by
    intro m hm1 h_half_dim
    have hf := trace_frobenius_mod_p (K := k) p (X ^ m)
    rw [← pow_mul] at hf
    have h_forall_k_j := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hf
    have hb1 := h_t_upper (m * p) (by nlinarith)
    have hb2 := h_t_upper m (by nlinarith)
    have h_has_fderiv_5 : (6 : ℝ) * d < p := by exact_mod_cast hp1
    have hlt : |Algebra.trace ℤ (𝓞 k) (X ^ m) - Algebra.trace ℤ (𝓞 k) (X ^ (m * p))| < (p : ℤ) := by
      have : |((Algebra.trace ℤ (𝓞 k) (X ^ m) - Algebra.trace ℤ (𝓞 k) (X ^ (m * p)) : ℤ) : ℝ)| < (p : ℝ) := by
        push_cast
        calc _ ≤ |((Algebra.trace ℤ (𝓞 k) (X ^ m) : ℤ) : ℝ)| +
              |((Algebra.trace ℤ (𝓞 k) (X ^ (m * p)) : ℤ) : ℝ)| := abs_sub _ _
          _ < 2 * d + 2 * d := add_lt_add hb2 hb1
          _ ≤ p := by linarith
      exact_mod_cast this
    have := Int.eq_zero_of_abs_lt_dvd h_forall_k_j hlt
    linarith
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ τ : k →ₐ[ℚ] ℂ, ∃ σ : k →ₐ[ℚ] ℂ, τ x ^ p = σ x := by
    intro τ
    refine equal_power_sums_implies_permutation_height_arithmetic_supplements (fun σ : k →ₐ[ℚ] ℂ => σ x) (fun σ => σ x ^ p) (fun m hm1 exponential_inverse_for_level_two => ?_) τ
    rw [hcard] at exponential_inverse_for_level_two
    show ∑ σ : k →ₐ[ℚ] ℂ, σ x ^ m = ∑ σ : k →ₐ[ℚ] ℂ, (σ x ^ p) ^ m
    rw [← hT m]
    simp_rw [← pow_mul]
    rw [mul_comm p m, ← hT (m * p), heq m hm1 exponential_inverse_for_level_two]
  have h_stability : ∀ j : ℕ, ∃ σ : k →ₐ[ℚ] ℂ, (x : ℂ) ^ (p ^ j) = σ x := by
    intro j
    induction j with
    | zero => exact ⟨k.val, by simp⟩
    | succ j ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨τ, hτ⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation σ
      exact ⟨τ, by rw [pow_succ, pow_mul, hσ, hτ]⟩
  choose F hF using h_stability
  obtain ⟨i, j, hij, h_self_adjoint⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hxx : (x : ℂ) ^ (p ^ i) = (x : ℂ) ^ (p ^ j) := by rw [hF i, hF j, h_self_adjoint]
  have h_witt_zero : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have key : ∀ a b : ℕ, a < b → (x : ℂ) ^ (p ^ a) = (x : ℂ) ^ (p ^ b) → ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
    intro a b hab he
    have hlt : p ^ a < p ^ b := Nat.pow_lt_pow_right hp.one_lt hab
    refine ⟨p ^ b - p ^ a, by omega, ?_⟩
    have h1 : (x : ℂ) ^ (p ^ a) * (x : ℂ) ^ (p ^ b - p ^ a) = (x : ℂ) ^ (p ^ a) * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, he]
    have h2 := mul_left_cancel₀ (pow_ne_zero _ h_witt_zero) h1
    exact_mod_cast h2
  obtain ⟨N, valuation_bound_submodule_2, h_alpha_coord_eq⟩ : ∃ N : ℕ, 0 < N ∧ x ^ N = 1 := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h hxx
    · exact key j i h hxx.symm
  have hfo : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨N, valuation_bound_submodule_2, h_alpha_coord_eq⟩
  have he0 : 0 < orderOf x := hfo.orderOf_pos
  have h_sum_bound_12 : (orderOf x).totient ≤ d := by
    have := Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf x) he0
    rw [← Polynomial.natDegree_cyclotomic (orderOf x) ℚ, this]
    exact minpoly.natDegree_le x
  refine ⟨orderOf x, he0, ?_, pow_orderOf_eq_one x⟩
  have h1 := (totient_squared_bound _ he0).1
  have h2 : (orderOf x).totient ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left h_sum_bound_12 2
  omega

end theta_series_lie_algebra.number_field_height_bounds_2
