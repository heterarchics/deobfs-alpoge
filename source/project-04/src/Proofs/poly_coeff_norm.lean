import Proofs.transcendence_height_bounds_5

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds_2

open MvPolynomial NumberField Module Height V V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation height_bound_conjectures_2.Cone height_bound_conjectures_2.reduction_axioms

namespace polynomial_norm_transformations

def parameter_q_positive {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem sum_abs_coeffs_add_le_polynomial_norm_transformations {σ : Type} (p q : MvPolynomial σ ℤ) : parameter_q_positive (p + q) ≤ parameter_q_positive p + parameter_q_positive q := by
  classical
  unfold parameter_q_positive
  calc ∑ d ∈ (p + q).support, ((p + q).coeff d).natAbs
      ≤ ∑ d ∈ p.support ∪ q.support, ((p + q).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ d ∈ p.support ∪ q.support, ((p.coeff d).natAbs + (q.coeff d).natAbs) := by
        gcongr with d; simpa using Int.natAbs_add_le (p.coeff d) (q.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm; refine Finset.sum_subset Finset.subset_union_left ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]
        · symm; refine Finset.sum_subset Finset.subset_union_right ?_
          intro d _ hd; simp [notMem_support_iff.mp hd]

theorem sum_abs_coeffs_monomial_le {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : parameter_q_positive (monomial d a) ≤ a.natAbs := by
  classical
  unfold parameter_q_positive
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem sum_abs_coeffs_finset_sum_le_polynomial_norm_transformations {σ α : Type} (s : Finset α) (f : α → σ →₀ ℕ) (a : α → ℤ) :
    parameter_q_positive (∑ x ∈ s, monomial (f x) (a x)) ≤ ∑ x ∈ s, (a x).natAbs := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [parameter_q_positive]
  · intro x s hx ih
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (sum_abs_coeffs_add_le_polynomial_norm_transformations _ _).trans (Nat.add_le_add (sum_abs_coeffs_monomial_le _ _) ih)

theorem sum_abs_coeffs_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : parameter_q_positive (rename f P) ≤ parameter_q_positive P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [rename_monomial]
  exact sum_abs_coeffs_finset_sum_le_polynomial_norm_transformations _ _ _

def dim (M g : ℕ) : ℕ := (M + 1) * (g + 2) - 1

theorem dim_plus_one (M g : ℕ) : dim M g + 1 = (M + 1) * (g + 2) := by
  unfold dim
  have : 0 < (M + 1) * (g + 2) := by positivity
  omega

def top_index (M g : ℕ) (b : Fin (M + 1)) : Fin (M + 1) × Fin (g + 2) ≃ Fin (dim M g + 1) :=
  (Equiv.swap (b, 0) (0, 0)).trans (finProdFinEquiv.trans (finCongr (dim_plus_one M g).symm))

theorem maps_b0_to_zero (M g : ℕ) (b : Fin (M + 1)) : top_index M g b (b, 0) = 0 := by
  ext; simp [top_index]

def mono (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) : Fin (dim M g + 1) →₀ ℕ :=
  Finsupp.single (top_index M g b (c, ⟨min (m none) (g + 1), by omega⟩)) 1 +
    ∑ i, Finsupp.single (top_index M g b (i, 0)) (m (some i))

def trace_and_rank_formula (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    MvPolynomial (Fin (dim M g + 1)) ℤ :=
  ∑ m ∈ P.support, monomial (mono M g b c m) (P.coeff m)

theorem reencode_preserves_coefficient_norm (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    parameter_q_positive (trace_and_rank_formula M g b c P) ≤ parameter_q_positive P :=
  sum_abs_coeffs_finset_sum_le_polynomial_norm_transformations _ _ _

theorem support_degree_bound_option {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {m} (hm : m ∈ P.support) :
    m none + ∑ i, m (some i) ≤ P.totalDegree := by
  refine le_trans (le_of_eq ?_) (le_totalDegree hm)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Finsupp.some_apply]

theorem mono_degree_eq (M g : ℕ) (b c : Fin (M + 1)) (m : Option (Fin (M + 1)) →₀ ℕ) :
    (mono M g b c m).degree = 1 + ∑ i, m (some i) := by
  simp [mono, map_sum]

theorem transformed_poly_total_degree_bound_polynomial_norm_transformations (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    (trace_and_rank_formula M g b c P).totalDegree ≤ P.totalDegree + 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have h1 := support_degree_bound_option P hm
  have h2 : ((mono M g b c m).sum fun _ => id) = (mono M g b c m).degree := rfl
  rw [h2, mono_degree_eq]
  omega

theorem transformed_poly_homogeneous (M g : ℕ) (b c : Fin (M + 1)) (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) :
    (trace_and_rank_formula M g b c P).IsHomogeneous (e + 1) := by
  refine IsHomogeneous.sum _ _ _ fun m hm => isHomogeneous_monomial _ ?_
  rw [mono_degree_eq]
  have := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
  simp [Finsupp.some_apply] at this
  omega

theorem aeval_transformed_poly_eval {R : Type} [CommRing R] (M g : ℕ) (b c : Fin (M + 1))
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (hP : P.totalDegree ≤ g + 1)
    (z : Fin (dim M g + 1) → R) (t : R) (w : Fin (M + 1) → R)
    (hz : ∀ i l, z (top_index M g b (i, l)) = t ^ (l : ℕ) * w i) :
    aeval z (trace_and_rank_formula M g b c P) = w c * extend_eval_to_K t w P := by
  classical
  rw [trace_and_rank_formula, map_sum, extend_eval_to_K]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hl : m none ≤ g + 1 := by have := support_degree_bound_option P hm; omega
  have hL : ((mono M g b c m).prod fun k n => z k ^ n) =
      t ^ m none * w c * ∏ i, w i ^ m (some i) := by
    rw [mono, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index, hz, min_eq_left hl]
    try ring
  have hR : (m.prod fun o n => (o.elim t w) ^ n) = t ^ m none * ∏ i, w i ^ m (some i) := by
    rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Finsupp.some_apply]
  rw [aeval_monomial, aeval_monomial, hL, hR]
  ring

theorem sub_triangle {σ : Type} (p q : MvPolynomial σ ℤ) : parameter_q_positive (p - q) ≤ parameter_q_positive p + parameter_q_positive q := by
  rw [sub_eq_add_neg]
  refine (sum_abs_coeffs_add_le_polynomial_norm_transformations _ _).trans (le_of_eq ?_)
  simp [parameter_q_positive, support_neg]

theorem monomial_bound_polynomial_norm_transformations {σ : Type} (a c : σ) (k l : ℕ) :
    parameter_q_positive (X a ^ k * X c ^ l : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial]
  simpa using sum_abs_coeffs_monomial_le (Finsupp.single a k + Finsupp.single c l) (1 * 1)

def lift {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F) :
    Fin (dim M g + 1) → F :=
  fun k => θ ^ ((top_index M g b).symm k).2.val * ((y b)⁻¹ • y) ((top_index M g b).symm k).1

theorem lift_indexed_eval {F : Type} [Field F] (M g : ℕ) (b : Fin (M + 1)) (θ : F) (y : Fin (M + 1) → F)
    (i l) :
    lift M g b θ y (top_index M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i := by
  simp [lift]

theorem lift_log_height_bound {F : Type} [Field F] [NumberField F] (M g : ℕ) (b : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F) (hb : y b ≠ 0) : logHeight y ≤ logHeight (lift M g b θ y) := by
  have h1 : ((y b)⁻¹ • y) = lift M g b θ y ∘ fun i => top_index M g b (i, 0) := by
    funext i; simp [lift_indexed_eval]
  calc logHeight y = logHeight ((y b)⁻¹ • y) :=
        (logHeight_smul_eq_logHeight _ (inv_ne_zero hb)).symm
    _ = logHeight (lift M g b θ y ∘ fun i => top_index M g b (i, 0)) := by rw [h1]
    _ ≤ _ := logHeight_comp_le _ _

theorem eval_scaled_weighted_homogeneous {R : Type} [CommRing R] {M : ℕ} (P : MvPolynomial (Option (Fin (M + 1))) ℤ)
    {e : ℕ} (hP : P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e) (t c : R)
    (w : Fin (M + 1) → R) :
    extend_eval_to_K t (c • w) P = c ^ e * extend_eval_to_K t w P := by
  classical
  simp only [extend_eval_to_K]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  simp [Finsupp.some_apply] at hw
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.some_apply, ← hw]
  ring

def rel (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) : MvPolynomial (Fin (dim M g + 1)) ℤ :=
  X (top_index M g b (i, l)) ^ 1 * X (top_index M g b (b, 0)) ^ (l : ℕ) -
    X (top_index M g b (b, 1)) ^ (l : ℕ) * X (top_index M g b (i, 0)) ^ 1

theorem rel_degree_bound (M g : ℕ) (b i : Fin (M + 1)) (l : Fin (g + 2)) :
    main_estimates_and_descent (g + 2) (rel M g b i l) := by
  have hl := l.isLt
  constructor
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      refine (totalDegree_mul _ _).trans ?_ <;> simp only [totalDegree_X_pow] <;> omega
  · refine (sub_triangle _ _).trans ?_
    have h1 := monomial_bound_polynomial_norm_transformations (top_index M g b (i, l)) (top_index M g b (b, 0)) 1 l
    have h2 := monomial_bound_polynomial_norm_transformations (top_index M g b (b, 1)) (top_index M g b (i, 0)) l 1
    have h3 : 2 ≤ 2 ^ (g + 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by unfold parameter_q_positive at h1 h2 ⊢; omega) h3

theorem mulHeightBound_le_6912_pow_totalWeight (G G' : ℕ → ℕ) (h : Lift G G') (g d : ℕ) (hd : 1 ≤ d) :
    G ((g + 2) ^ (g + 3) + d) ≤ G' (g + d) := by
  obtain ⟨⟨hmono, cone_satisfaction⟩, is_match_at⟩ := h
  have fiber_product_construction : ∀ x, x ≤ G x := fun x =>
    le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (cone_satisfaction x)
  have h1 : (g + 2) ^ (g + 3) + d ≤ G (g + d) := by
    refine le_trans ?_ (cone_satisfaction (g + d))
    have e1 : (g + 2) ^ (g + 3) + d ^ (g + 3) ≤ (g + 2 + d) ^ (g + 3) :=
      pow_add_pow_le (by positivity) (by positivity) (by omega)
    have e2 : d ≤ d ^ (g + 3) := Nat.le_self_pow (by omega) d
    have eval_rename_sum_inr_eq_aeval_map : (g + 2 + d) ^ (g + 3) ≤ (g + d + 2) ^ (g + d + 2) := by
      rw [show g + 2 + d = g + d + 2 by omega]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_nat_degree_bound_2 := hmono.monotone_iterate_of_le_map (fiber_product_construction (g + d))
  calc G ((g + 2) ^ (g + 3) + d) ≤ G (G (g + d)) := hmono h1
    _ = G^[2] (g + d) := rfl
    _ ≤ G^[99] (g + d) := h_nat_degree_bound_2 (by norm_num)
    _ ≤ G' (g + d) := is_match_at _

theorem aeval_lift_transformed_poly {F : Type} [Field F] (M g : ℕ) (b c : Fin (M + 1)) (θ : F)
    (y : Fin (M + 1) → F)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) {e : ℕ} (hP : separated_uniform_bound g e P) :
    aeval (lift M g b θ y) (trace_and_rank_formula M g b c P) = (y b)⁻¹ * y c * ((y b)⁻¹ ^ e * extend_eval_to_K θ y P) := by
  rw [aeval_transformed_poly_eval M g b c P (by have := hP.2.1; omega) _ θ ((y b)⁻¹ • y)
    (fun i l => lift_indexed_eval M g b θ y i l), eval_scaled_weighted_homogeneous P hP.1]
  simp

theorem finsum_predicate_monotone {α : Type} (P Q : α → Prop) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hQ : {a | Q a}.Finite) (h : ∀ a, P a → Q a) :
    ∑ᶠ (a) (_ : P a), f a ≤ ∑ᶠ (a) (_ : Q a), f a := by
  have hP : {a | P a}.Finite := hQ.subset (fun a ha => h a ha)
  have e1 := finsum_mem_eq_finite_toFinset_sum f hP
  have e2 := finsum_mem_eq_finite_toFinset_sum f hQ
  simp only [Set.mem_ofPred_eq] at e1 e2
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro a; simpa using h a) (fun a _ _ => hf a)

theorem count_scaled {F : Type} [Field F] [NumberField F] {M r : ℕ} (g : ℕ) (θ : 𝓞 F)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hB : ∀ j, separated_uniform_bound g (e j) (B j)) (y : Fin (M + 1) → F) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (hj : ∃ j, extend_eval_to_K (θ : F) y (B j) ≠ 0) :
    fiber_card (fun j : Fin (r * (M + 1)) =>
        trace_and_rank_formula M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (lift M g b (θ : F) y) ≤
        boundary_data (θ : F) B e y := by
  classical
  obtain ⟨ring_int_embedding, hj0⟩ := hj
  unfold fiber_card boundary_data
  refine finsum_predicate_monotone _ _ _ (fun v => Real.log_natCast_nonneg _) ?_ ?_
  · refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F)
      (extend_eval_to_K (θ : F) y (B ring_int_embedding))⁻¹).union (Set.finite_iUnion fun b' =>
        IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 F) (y b'))).subset ?_
    intro v fatou_component
    obtain ⟨b', hb'⟩ := fatou_component ring_int_embedding
    by_contra hc
    simp only [Set.mem_union, Set.mem_iUnion, IsDedekindDomain.HeightOneSpectrum.Support,
      Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hc
    have h1 : 1 ≤ v.valuation F (extend_eval_to_K (θ : F) y (B ring_int_embedding)) := by
      by_contra h; push Not at h
      have := ((v.valuation F).one_lt_val_iff (inv_ne_zero hj0)).mpr (by rwa [inv_inv])
      exact absurd hc.1 (not_le.mpr this)
    have h2 : v.valuation F (y b') ^ e ring_int_embedding ≤ 1 := pow_le_one' (hc.2 b') _
    exact absurd (lt_of_lt_of_le hb' h2) (not_lt.mpr h1)
  · intro v fatou_component j
    set ν := v.valuation F with hν
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun c => ν (y c)) Finset.univ_nonempty
    obtain ⟨k, hk⟩ := fatou_component (finProdFinEquiv (j, c))
    simp only [Equiv.symm_apply_apply] at hk
    rw [aeval_lift_transformed_poly M g b c (θ : F) y (B j) (hB j)] at hk
    refine ⟨c, ?_⟩
    have h_theta_le_bound : ν (θ : F) ≤ 1 := v.valuation_le_one θ
    have hyk : ν (lift M g b (θ : F) y k) ≤ ν ((y b)⁻¹ * y c) := by
      obtain ⟨⟨i, l⟩, rfl⟩ := (top_index M g b).surjective k
      rw [lift_indexed_eval]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow]
      calc ν (θ : F) ^ (l : ℕ) * (ν (y b)⁻¹ * ν (y i)) ≤ 1 * (ν (y b)⁻¹ * ν (y c)) :=
            mul_le_mul' (pow_le_one' h_theta_le_bound _) (mul_le_mul' le_rfl (hc i (Finset.mem_univ _)))
        _ = _ := one_mul _
    have hvb : ν (y b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    have h1 : ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ ^ e j * extend_eval_to_K (θ : F) y (B j)) <
        ν ((y b)⁻¹ * y c) * ν ((y b)⁻¹ * y c) ^ e j := by
      rw [← map_mul, ← pow_succ']
      exact lt_of_lt_of_le hk (pow_le_pow_left' hyk _)
    have morphism_evaluation_at_points : ν ((y b)⁻¹ * y c) ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have h2 := (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr morphism_evaluation_at_points)).mp h1
    have hV : ν (extend_eval_to_K (θ : F) y (B j)) =
        ν (y b) ^ e j * ν ((y b)⁻¹ ^ e j * extend_eval_to_K (θ : F) y (B j)) := by
      rw [← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
    have hyc : ν (y c) = ν (y b) * ν ((y b)⁻¹ * y c) := by
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    rw [hV, hyc, mul_pow]
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero _ hvb))).mpr h2

def pair_shift (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) : complex_vector_main_multivariable_approximation (M + 1) →L[ℂ] complex_vector_main_multivariable_approximation (dim M g + 1) :=
  ContinuousLinearMap.pi fun k =>
    (t ^ ((top_index M g b).symm k).2.val) • ContinuousLinearMap.proj ((top_index M g b).symm k).1

theorem finsupp_of_poly_eval (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : complex_vector_main_multivariable_approximation (M + 1)) (k) :
    pair_shift M g b t w k = t ^ ((top_index M g b).symm k).2.val * w ((top_index M g b).symm k).1 := by
  simp [pair_shift]

def factorial_2 (g : ℕ) (t : ℂ) : ℝ := ∑ l : Fin (g + 2), (‖t‖ ^ (l : ℕ)) ^ 2

theorem norm_power_sum_sq_positive (g : ℕ) (t : ℂ) : 0 < factorial_2 g t := by
  unfold factorial_2
  refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_)
    (Finset.single_le_sum (f := fun l : Fin (g + 2) => (‖t‖ ^ (l : ℕ)) ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ (0 : Fin (g + 2)))))
  simp

theorem scaled_projection_map_norm_identity (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (w : complex_vector_main_multivariable_approximation (M + 1)) :
    squared_norm_sum_main_multivariable_approximation (pair_shift M g b t w) = factorial_2 g t * squared_norm_sum_main_multivariable_approximation w := by
  unfold squared_norm_sum_main_multivariable_approximation factorial_2
  rw [← (top_index M g b).sum_comp, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [finsupp_of_poly_eval, Equiv.symm_apply_apply, Fintype.sum_prod_type, norm_mul, norm_pow, mul_pow]

theorem scaled_projection_map_inner_product (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : complex_vector_main_multivariable_approximation (M + 1)) :
    star (pair_shift M g b t u) ⬝ᵥ pair_shift M g b t V = (factorial_2 g t : ℂ) * (star u ⬝ᵥ V) := by
  unfold factorial_2 dotProduct
  rw [← (top_index M g b).sum_comp, Complex.ofReal_sum, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [finsupp_of_poly_eval, Equiv.symm_apply_apply, Fintype.sum_prod_type, Pi.star_apply, star_mul',
    star_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h : (star t) ^ (l : ℕ) * t ^ (l : ℕ) = ((‖t‖ ^ (l : ℕ)) ^ 2 : ℝ) := by
    rw [← mul_pow, Complex.star_def, Complex.conj_mul']; push_cast; ring
  calc (star t) ^ (l : ℕ) * star (u i) * (t ^ (l : ℕ) * V i)
      = ((star t) ^ (l : ℕ) * t ^ (l : ℕ)) * (star (u i) * V i) := by ring
    _ = _ := by rw [h]

theorem scaled_projection_map_preserves_distance (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (u V : complex_vector_main_multivariable_approximation (M + 1)) :
    normalized_schur_complement (pair_shift M g b t u) (pair_shift M g b t V) = normalized_schur_complement u V := by
  unfold normalized_schur_complement
  rw [scaled_projection_map_norm_identity, scaled_projection_map_norm_identity, scaled_projection_map_inner_product, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (norm_power_sum_sq_positive g t)]
  have h := (norm_power_sum_sq_positive g t).ne'
  rw [show factorial_2 g t * squared_norm_sum_main_multivariable_approximation u * (factorial_2 g t * squared_norm_sum_main_multivariable_approximation V) - (factorial_2 g t * ‖star u ⬝ᵥ V‖) ^ 2 =
      factorial_2 g t ^ 2 * (squared_norm_sum_main_multivariable_approximation u * squared_norm_sum_main_multivariable_approximation V - ‖star u ⬝ᵥ V‖ ^ 2) by ring,
    show (factorial_2 g t * squared_norm_sum_main_multivariable_approximation u) ^ 2 = factorial_2 g t ^ 2 * squared_norm_sum_main_multivariable_approximation u ^ 2 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 h)]

theorem deriv_of_scaled_projection_composition (M g : ℕ) (b : Fin (M + 1)) (t : ℂ) (f : ℂ → complex_vector_main_multivariable_approximation (dim M g + 1))
    (f₀ : ℂ → complex_vector_main_multivariable_approximation (M + 1)) (hf₀ : DifferentiableOn ℂ f₀ (Metric.ball 0 1))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = pair_shift M g b t (f₀ z)) :
    deriv f 0 = pair_shift M g b t (deriv f₀ 0) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hd : HasDerivAt f₀ (deriv f₀ 0) 0 :=
    ((hf₀ 0 (Metric.mem_ball_self one_pos)).differentiableAt h0).hasDerivAt
  have h2 : HasDerivAt (fun z => pair_shift M g b t (f₀ z)) (pair_shift M g b t (deriv f₀ 0)) 0 :=
    (pair_shift M g b t).hasFDerivAt.comp_hasDerivAt 0 hd
  exact (h2.congr_of_eventuallyEq (Filter.eventually_of_mem h0 h)).deriv

theorem root_implies_integral {K : Type} [Field K] [CharZero K] (t : K) (H : MvPolynomial (Fin 1) ℤ)
    (hH : H ≠ 0) (h : aeval (fun _ => t) H = 0) : IsIntegral ℚ t := by
  by_contra hni
  have pred_trace : Transcendental ℤ t := fun halg =>
    hni (halg.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral
  have hind : AlgebraicIndependent ℤ (fun _ : Fin 1 => t) :=
    algebraicIndependent_unique_type_iff.mpr pred_trace
  exact hH (hind (by rw [map_zero]; exact h))

theorem root_transfer_to_minpoly_roots {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (t : K) (θ : F)
    (σ : F →+* ℂ) (hint : IsIntegral ℚ t)
    (h : ∀ P : Polynomial ℤ, Polynomial.aeval t P = 0 → Polynomial.aeval θ P = 0) :
    σ θ ∈ (minpoly ℚ t).aroots ℂ := by
  obtain ⟨c, hc, height_invariance_under_field_embedding⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ t)
  have h1 := h _ (IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ)
    (minpoly ℚ t) (minpoly.aeval ℚ t))
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have h3 : Polynomial.aeval θ (minpoly ℚ t) = 0 := by
    have h2 : Polynomial.aeval θ (c • minpoly ℚ t) = 0 := by
      rw [← height_invariance_under_field_embedding, Polynomial.aeval_map_algebraMap]; exact h1
    rw [map_zsmul, zsmul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hc0)
  refine Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, ?_⟩
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom θ (minpoly ℚ t)
  rw [h3, map_zero] at this
  exact this

theorem auxiliary_relation_transfer_polynomial_norm_transformations {F : Type} [Field F] [NumberField F] {M r s : ℕ} (g g' : ℕ) (hg' : g + 2 ≤ g')
    (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
    (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (e : Fin r → ℕ)
    (hE : ∀ i, separated_uniform_bound g (a i) (E i)) (hB : ∀ j, separated_uniform_bound g (e j) (B j))
    (σ : F →+* ℂ) (θ : F) (hθ : bounded_algebraic_dependence g ![θ]) (height_and_eval_zero : height_bound_algebraic_independence (span_set (σ θ) E B) g)
    (y : Fin (M + 1) → F) (h_y_witness_2 : ∀ i, extend_eval_to_K θ y (E i) = 0) (b : Fin (M + 1)) (hb : y b ≠ 0)
    (X : transcendence_data_transcendence_height_bounds_2 (dim M g)) (homogeneous_submodule_as_span : val_in_adjoin X.x (lift M g b θ y))
    (hrel : ∀ ρ, main_estimates_and_descent g' ρ → aeval (lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    intermediate_field_separation_property X (fun j : Fin (r * (M + 1)) => trace_and_rank_formula M g b (finProdFinEquiv.symm j).2
      (B (finProdFinEquiv.symm j).1)) g' := by
  classical
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (dim M g + 1)) ℤ}, h ≤ g' → main_estimates_and_descent h ρ →
      main_estimates_and_descent g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, lift M g b θ y (top_index M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    lift_indexed_eval M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (top_index M g b (b, 1)) with ht'
  have hx0 : X.x (top_index M g b (b, 0)) = 1 := by rw [maps_b0_to_zero]; exact X.one
  have hx : ∀ i l, X.x (top_index M g b (i, l)) = t' ^ (l : ℕ) * X.x (top_index M g b (i, 0)) := by
    intro i l
    have h := hrel (rel M g b i l) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure hg' (rel_degree_bound M g b i l)) (by
      simp only [rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, h_alg_indep_apply, h_second_component_18, h_exists_h⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => top_index M g b (b, 1)) H)
      (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (by omega) ⟨(totalDegree_rename_le _ _).trans h_second_component_18.1, (sum_abs_coeffs_rename_le _ _).trans h_second_component_18.2⟩) (by
        have hc : (lift M g b θ y ∘ fun _ => top_index M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact h_exists_h)
    rw [aeval_rename] at h
    exact root_implies_integral t' H h_alg_indep_apply h
  have bounded_integral_power_and_root : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine root_transfer_to_minpoly_roots t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (top_index M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (lift M g b θ y))
      (MvPolynomial.X (top_index M g b (b, 1)) : MvPolynomial (Fin (dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := homogeneous_submodule_as_span _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, bounded_integral_power_and_root⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  refine ⟨IntermediateField.adjoin ℚ {t'}, σ'.toRingHom,
    IntermediateField.isAlgebraic_adjoin_simple hint, ?_⟩
  intro f hf hS
  have hcomp :
      (σ'.toRingHom).comp (algebraMap ℤ (IntermediateField.adjoin ℚ {t'})) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  have existence_special_eigenvector : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = pair_shift M g b (σ θ) (fun i => f z (top_index M g b (i, 0))) ∧
        (fun i => f z (top_index M g b (i, 0))) ∈ span_set (σ θ) E B := by
    intro z hz
    obtain ⟨norm_nonneg_z, h_monomial_height_eq, ⟨j', hj'⟩⟩ := hS z hz
    have hypothesis_name : ∀ i l, f z (top_index M g b (i, l)) = (σ θ) ^ (l : ℕ) * f z (top_index M g b (i, 0)) := by
      intro i l
      have h := h_monomial_height_eq (MvPolynomial.X (top_index M g b (i, l)) -
          MvPolynomial.C (IntermediateField.AdjoinSimple.gen ℚ t' ^ (l : ℕ)) *
            MvPolynomial.X (top_index M g b (i, 0))) 1
        ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) (by
          simp only [map_sub, map_mul, aeval_X, aeval_C, map_pow,
            IntermediateField.AdjoinSimple.algebraMap_gen]
          rw [hx i l, sub_self])
      simp only [eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, eval₂_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, map_pow, hσ'] at h
      exact sub_eq_zero.mp h
    have h_next_component : f z = pair_shift M g b (σ θ) (fun i => f z (top_index M g b (i, 0))) := by
      funext k
      obtain ⟨⟨i, l⟩, rfl⟩ := (top_index M g b).surjective k
      rw [finsupp_of_poly_eval, Equiv.symm_apply_apply, hypothesis_name]
    have complex_sign_to_zmod2 : ∀ c (P : MvPolynomial (Option (Fin (M + 1))) ℤ), P.totalDegree ≤ g + 1 →
        aeval (f z) (trace_and_rank_formula M g b c P) =
          f z (top_index M g b (c, 0)) * extend_eval_to_K (σ θ) (fun i => f z (top_index M g b (i, 0))) P :=
      fun c P hP => aeval_transformed_poly_eval M g b c P hP (f z) (σ θ) _ hypothesis_name
    have kernel_nonzero : (fun i => f z (top_index M g b (i, 0))) ≠ 0 := by
      intro h0; apply norm_nonneg_z; rw [h_next_component, h0, map_zero]
    refine ⟨h_next_component, kernel_nonzero, ?_, ?_⟩
    · intro i
      have total_coeff_degree : (E i).totalDegree ≤ g + 1 := by have := (hE i).2.1; omega
      have hX : extend_eval_to_K t' (fun i => X.x (top_index M g b (i, 0))) (E i) = 0 := by
        have h := hrel (trace_and_rank_formula M g b b (E i))
          (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (h := g + 1) (by omega)
            ⟨(transformed_poly_total_degree_bound_polynomial_norm_transformations M g b b (E i)).trans (by have := (hE i).2.1; omega),
              (reencode_preserves_coefficient_norm M g b b (E i)).trans
                ((hE i).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩)
          (by rw [aeval_lift_transformed_poly M g b b θ y (E i) (hE i), h_y_witness_2 i]; simp)
        rw [aeval_transformed_poly_eval M g b b (E i) total_coeff_degree X.x t' _ hx, hx0, one_mul] at h
        exact h
      obtain ⟨c, hc⟩ := Function.ne_iff.mp kernel_nonzero
      have h := h_monomial_height_eq (MvPolynomial.map (algebraMap ℤ (IntermediateField.adjoin ℚ {t'}))
          (trace_and_rank_formula M g b c (E i))) (a i + 1) ((transformed_poly_homogeneous M g b c (E i) (hE i).1).map _) (by
        rw [aeval_map_algebraMap, aeval_transformed_poly_eval M g b c (E i) total_coeff_degree X.x t' _ hx, hX, mul_zero])
      rw [eval₂_map, hcomp, ← aeval_def, complex_sign_to_zmod2 c _ total_coeff_degree] at h
      exact (mul_eq_zero.mp h).resolve_left hc
    · refine ⟨(finProdFinEquiv.symm j').1, ?_⟩
      rw [complex_sign_to_zmod2 _ _ (by have := (hB (finProdFinEquiv.symm j').1).2.1; omega)] at hj'
      exact right_ne_zero_of_mul hj'
  have h0 := existence_special_eigenvector 0 (Metric.mem_ball_self one_pos)
  have rational_in_zmultiples_implies_zero : DifferentiableOn ℂ (fun z => fun i => f z (top_index M g b (i, 0))) (Metric.ball 0 1) :=
    differentiableOn_pi.mpr fun i => differentiableOn_pi.mp hf _
  have h_eigenvector_2 := height_and_eval_zero _ rational_in_zmultiples_implies_zero fun z hz => (existence_special_eigenvector z hz).2
  rw [deriv_of_scaled_projection_composition M g b (σ θ) f _ rational_in_zmultiples_implies_zero fun z hz => (existence_special_eigenvector z hz).1, h0.1, scaled_projection_map_preserves_distance]
  exact h_eigenvector_2.trans (by exact_mod_cast (by omega : g ≤ g'))

theorem support_size_decreases (g M r : ℕ) (h : M + r ≤ g) : dim M g + r * (M + 1) + 0 ≤ (g + 2) ^ (g + 3) := by
  have h1 : dim M g ≤ (M + 1) * (g + 2) := Nat.sub_le _ _
  have h2 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) * (g + 2) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul_right _ (by omega)
  have h4 : r * (M + 1) ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : (g + 2) * (g + 2) + (g + 2) * (g + 2) ≤ (g + 2) ^ 3 := by
    have : 2 ≤ g + 2 := by omega
    calc (g + 2) * (g + 2) + (g + 2) * (g + 2) = 2 * ((g + 2) * (g + 2)) := by ring
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul_right _ this
      _ = (g + 2) ^ 3 := by ring
  calc dim M g + r * (M + 1) + 0 ≤ (g + 2) * (g + 2) + (g + 2) * (g + 2) := by
        rw [add_zero]; exact Nat.add_le_add (h1.trans h3) h4
    _ ≤ _ := h5.trans h2

end polynomial_norm_transformations
theorem polynomial_norm_transformations : lift_transfer_height_bound := by
  intro _ G G' h_inj_result h_extra_29 g M r s E a B e hMr hE hB F _ _ σ θ hθ height_and_eval_zero y hy
  obtain ⟨hy0, h_y_witness_2, h_choose_4⟩ := hy
  obtain ⟨b, corollary_Q⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := corollary_Q
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have matrix_step_data : bounded_degree_polynomial_system ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => polynomial_norm_transformations.trace_and_rank_formula M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun j => e (finProdFinEquiv.symm j).1 + 1) ![] := by
    refine ⟨polynomial_norm_transformations.support_size_decreases g M r hMr, fun j => ⟨polynomial_norm_transformations.transformed_poly_homogeneous _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (polynomial_norm_transformations.transformed_poly_total_degree_bound_polynomial_norm_transformations _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (polynomial_norm_transformations.reencode_preserves_coefficient_norm _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_y_ne_zero_2 : polynomial_norm_transformations.lift M g b (θ : F) y 0 = 1 := by
    rw [← polynomial_norm_transformations.maps_b0_to_zero M g b, polynomial_norm_transformations.lift_indexed_eval]; simp [hb]
  have h_aeval_exists : ∃ j, aeval (polynomial_norm_transformations.lift M g b (θ : F) y)
      (polynomial_norm_transformations.trace_and_rank_formula M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨ring_int_embedding, hj0⟩ := h_choose_4
    refine ⟨finProdFinEquiv (ring_int_embedding, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [polynomial_norm_transformations.aeval_lift_transformed_poly M g b b (θ : F) y (B ring_int_embedding) (hB ring_int_embedding)]
    simp [hb, hj0]
  have key := h_extra_29 ((g + 2) ^ (g + 3)) (polynomial_norm_transformations.dim M g) (r * (M + 1)) _ _ matrix_step_data F
    (polynomial_norm_transformations.lift M g b (θ : F) y) h_y_ne_zero_2 h_aeval_exists fun X _ homogeneous_submodule_as_span hrel =>
      polynomial_norm_transformations.auxiliary_relation_transfer_polynomial_norm_transformations g _ hg2 E a B e hE hB σ (θ : F) hθ height_and_eval_zero y h_y_witness_2 b hb X homogeneous_submodule_as_span hrel
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := polynomial_norm_transformations.mulHeightBound_le_6912_pow_totalWeight G G' h_inj_result g (finrank ℚ F) hd
  have hc := polynomial_norm_transformations.count_scaled g θ B e hB y b hb h_choose_4
  have h_floor_log_nonneg : 0 ≤ fiber_card (fun j : Fin (r * (M + 1)) => polynomial_norm_transformations.trace_and_rank_formula M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun j => e (finProdFinEquiv.symm j).1 + 1) (polynomial_norm_transformations.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (polynomial_norm_transformations.lift M g b (θ : F) y) :=
        polynomial_norm_transformations.lift_log_height_bound M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := mul_le_mul (by exact_mod_cast hG) (by linarith) (by linarith) (by positivity)

end bounded_height_framework.transcendence_height_bounds_2
