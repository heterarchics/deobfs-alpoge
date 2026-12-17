import Proofs.homogeneous_height_lift

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

section Helpers
variable [NumberField F]
open NumberField Height

private lemma height_nonneg_diophantine_height_bounds_3_2 (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma height_submultiplicative_root_height_and_homogeneous_degree (x y : F) : diophantine_approximation_height_bounds.ht (x * y) ≤ diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  unfold diophantine_approximation_height_bounds.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma height_inverse_eq_root_height_and_homogeneous_degree (x : F) : diophantine_approximation_height_bounds.ht x⁻¹ = diophantine_approximation_height_bounds.ht x := by
  unfold diophantine_approximation_height_bounds.ht
  rw [logHeight₁_inv]

private lemma height_pow_root_height_and_homogeneous_degree (x : F) (n : ℕ) : diophantine_approximation_height_bounds.ht (x ^ n) = n * diophantine_approximation_height_bounds.ht x := by
  unfold diophantine_approximation_height_bounds.ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma height_sum_bound_root_height_and_homogeneous_degree_3 {α : Type*} (s : Finset α) (x : α → F) :
    diophantine_approximation_height_bounds.ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, diophantine_approximation_height_bounds.ht (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have level_weight : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [level_weight] at h
  unfold diophantine_approximation_height_bounds.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma log_le_identity (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

private lemma ht_nat_le (n : ℕ) : diophantine_approximation_height_bounds.ht (n : F) ≤ Real.log n := by
  have h := height_sum_bound_root_height_and_homogeneous_degree_3 (Finset.range n) (fun _ => (1 : F))
  have h1 : diophantine_approximation_height_bounds.ht (1 : F) = 0 := by simp [diophantine_approximation_height_bounds.ht]
  simpa [h1] using h

private lemma height_binomial_le_m (m j : ℕ) : diophantine_approximation_height_bounds.ht ((m.choose j : ℕ) : F) ≤ m := by
  refine (ht_nat_le _).trans ?_
  rcases Nat.eq_zero_or_pos (m.choose j) with h | h
  · rw [h]; simp
  · have h2 : ((m.choose j : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m j
    have h3 := Real.log_le_log (by exact_mod_cast h) h2
    rw [Real.log_pow] at h3
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h5 : (m : ℝ) * Real.log 2 ≤ m * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end Helpers

private lemma homogeneous_support_degree_homogeneous_height_bounds {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {m : Fin 3 →₀ ℕ}
    (hm : m ∈ G.support) : m 0 + m 1 + m 2 = N := by
  have h := hH (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp)] at h
  simpa [Fin.sum_univ_three] using h

private lemma support_card_le_pow_height {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) :
    G.support.card ≤ (N + 1) ^ 2 := by
  classical
  have : G.support.card ≤ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m 0, m 2)) (by
      intro m hm
      have := homogeneous_support_degree_homogeneous_height_bounds hH hm
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      omega) (by
      intro m hm m' hm' h
      have h1 := homogeneous_support_degree_homogeneous_height_bounds hH hm
      have h2 := homogeneous_support_degree_homogeneous_height_bounds hH hm'
      simp only [Prod.mk.injEq] at h
      ext i
      fin_cases i
      exacts [h.1, show m 1 = m' 1 by omega, h.2])
  simpa [Finset.card_product, sq] using this

private lemma binomial_expansion_extended {R : Type*} [CommSemiring R] (x y : R) {n N : ℕ} (hn : n ≤ N) :
    (x + y) ^ n = ∑ j ∈ Finset.range (N + 1), x ^ j * y ^ (n - j) * (n.choose j : R) := by
  rw [add_pow]
  refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
  · simp only [Finset.mem_range] at hj ⊢
    omega
  · simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]

private lemma monomial_as_product_of_X_root_height_and_homogeneous_degree (j k : ℕ) (a : F) :
    MvPolynomial.monomial (Finsupp.single 0 j + Finsupp.single 1 k) a =
      MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ j * MvPolynomial.X 1 ^ k := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private lemma homogeneous_decomposition_mvarpolynomial {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) (u v : F) :
    adjoin_subalgebra u v G = ∑ t ∈ G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)),
      Polynomial.monomial (N - t.2.1 - t.2.2)
        (MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
          (G.coeff t.1 * (((t.1 0).choose t.2.1 :
              F) * u ^ (t.1 0 - t.2.1) * ((t.1 2).choose t.2.2 : F) *
            v ^ (t.1 2 - t.2.2)))) := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := homogeneous_support_degree_homogeneous_height_bounds hH hm
  rw [adjoin_subalgebra, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
      Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  rw [binomial_expansion_extended _ _ (show m 0 ≤ N by omega), binomial_expansion_extended _ _ (show m 2 ≤ N by omega),
    Finset.sum_product]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : j ≤ m 0
  · by_cases hk : k ≤ m 2
    · have he : N - j - k = (m 0 - j) + m 1 + (m 2 - k) := by omega
      rw [he, monomial_as_product_of_X_root_height_and_homogeneous_degree, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, map_mul, map_pow,
          map_natCast,
        pow_add, mul_pow]
      ring
    · simp [Nat.choose_eq_zero_of_lt (show m 2 < k by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show m 0 < j by omega)]

private lemma height_bound_monomial_sum_homogeneous_height_bounds [NumberField F] {ι : Type*} (T : Finset ι) (e : ι → ℕ) (f : ι → Fin 2 →₀ ℕ)
    (a : ι → F) (c : F) (P : Finset (ℕ × (Fin 2 →₀ ℕ))) (h_intro_var_5 : ∀ t ∈ T, (e t, f t) ∈ P) :
    height_of_poly_over_poly (Polynomial.C (MvPolynomial.C c) *
                              ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t))) ≤
      P.card * diophantine_approximation_height_bounds.ht c + ∑ t ∈ T, diophantine_approximation_height_bounds.ht (a t) + T.card := by
  classical
  set H := Polynomial.C (MvPolynomial.C c) *
    ∑ t ∈ T, Polynomial.monomial (e t) (MvPolynomial.monomial (f t) (a t)) with hH
  have hcoeff : ∀ p : ℕ × (Fin 2 →₀ ℕ), (H.coeff p.1).coeff p.2 = c * ∑ t ∈ T with (e t, f t) = p,
      a t := by
    intro p
    rw [hH, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      MvPolynomial.coeff_sum, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.coeff_monomial]
    by_cases h1 : e t = p.1 <;> by_cases h2 : f t = p.2 <;>
      simp [h1, h2, MvPolynomial.coeff_monomial, Prod.ext_iff]
  have hp : ∀ p : ℕ × (Fin 2 →₀ ℕ), diophantine_approximation_height_bounds.ht ((H.coeff p.1).coeff p.2) ≤
      diophantine_approximation_height_bounds.ht c + ∑ t ∈ T with (e t, f t) = p, (diophantine_approximation_height_bounds.ht (a t) + 1) := by
    intro p
    rw [hcoeff]
    refine (height_submultiplicative_root_height_and_homogeneous_degree _ _).trans ?_
    have h := height_sum_bound_root_height_and_homogeneous_degree_3 (T.filter fun t => (e t, f t) = p) a
    have hl := log_le_identity (T.filter fun t => (e t, f t) = p).card
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hsub : ∀ x ∈ H.support.sigma (fun i => (H.coeff i).support), (x.1, x.2) ∈ P := by
    intro x hx
    rw [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hx
    have h' : (H.coeff (x.1, x.2).1).coeff (x.1, x.2).2 ≠ 0 := hx.2
    rw [hcoeff] at h'
    obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h')
    rw [Finset.mem_filter] at ht
    rw [← ht.2]
    exact h_intro_var_5 t ht.1
  have last_component_2 := Finset.sum_fiberwise_of_maps_to (g := fun t => (e t, f t)) h_intro_var_5
      (fun t => diophantine_approximation_height_bounds.ht (a t) + 1)
  calc height_of_poly_over_poly H = ∑ x ∈ H.support.sigma (fun i => (H.coeff i).support),
        diophantine_approximation_height_bounds.ht ((H.coeff x.1).coeff x.2) := by
        simp only [D.height_of_poly_over_poly, D.height_of_mv_polynomial]
        rw [Finset.sum_sigma]
    _ = ∑ p ∈ (H.support.sigma fun i => (H.coeff i).support).image (fun x => (x.1, x.2)),
          diophantine_approximation_height_bounds.ht ((H.coeff p.1).coeff p.2) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        exact Sigma.ext hxy.1 (heq_of_eq hxy.2)
    _ ≤ ∑ p ∈ P, diophantine_approximation_height_bounds.ht ((H.coeff p.1).coeff p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => height_nonneg_diophantine_height_bounds_3_2 _)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact hsub x hx
    _ ≤ ∑ p ∈ P, (diophantine_approximation_height_bounds.ht c + ∑ t ∈ T with (e t, f t) = p, (diophantine_approximation_height_bounds.ht (a t) + 1)) :=
        Finset.sum_le_sum fun p _ => hp p
    _ = P.card * diophantine_approximation_height_bounds.ht c + ∑ t ∈ T, (diophantine_approximation_height_bounds.ht (a t) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, last_component_2]
    _ = P.card * diophantine_approximation_height_bounds.ht c + ∑ t ∈ T, diophantine_approximation_height_bounds.ht (a t) + T.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring

theorem height_bound_homogeneous_transform [NumberField F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N)
    {u v : ℕ}
    (hu : u ≤ N) (boolean_component_weight : v ≤ N) : height_of_poly_over_poly (normalized_aeval G u v) ≤ 6 * (N + 1) ^ 6 * (1 + height_of_mv_polynomial G) := by
  classical
  set c : F := MvPolynomial.eval ![(u : F), 1, (v : F)] G with hc
  obtain ⟨T, hT⟩ : ∃ T : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ),
      T = G.support ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) := ⟨_, rfl⟩
  obtain ⟨P, h_p_def⟩ : ∃ P : Finset (ℕ × (Fin 2 →₀ ℕ)), P =
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image
      (fun q => (N - q.1 - q.2, Finsupp.single 0 q.1 + Finsupp.single 1 q.2)) := ⟨_, rfl⟩
  have h_intro_var_5 : ∀ t ∈ T, (N - t.2.1 - t.2.2, Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2) ∈ P := by
    intro t ht
    rw [hT] at ht
    rw [h_p_def]
    exact Finset.mem_image.mpr ⟨t.2, (Finset.mem_product.mp ht).2, rfl⟩
  have key := height_bound_monomial_sum_homogeneous_height_bounds T (fun t => N - t.2.1 - t.2.2)
      (fun t => Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
    (fun t => G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) c⁻¹ P h_intro_var_5
  rw [normalized_aeval, homogeneous_decomposition_mvarpolynomial hH, ← hT]
  refine key.trans ?_
  rw [height_inverse_eq_root_height_and_homogeneous_degree]
  have hS : (G.support.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by exact_mod_cast support_card_le_pow_height hH
  have hPc : (P.card : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have : P.card ≤ (N + 1) ^ 2 := by
      rw [h_p_def]
      exact Finset.card_image_le.trans (by simp [Finset.card_product, sq])
    exact_mod_cast this
  have h_continuous : (T.card : ℝ) = G.support.card * ((N : ℝ) + 1) ^ 2 := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hu' : diophantine_approximation_height_bounds.ht (u : F) ≤ N :=
    (ht_nat_le u).trans ((log_le_identity u).trans (by exact_mod_cast hu))
  have hv' : diophantine_approximation_height_bounds.ht (v : F) ≤ N :=
    (ht_nat_le v).trans ((log_le_identity v).trans (by exact_mod_cast boolean_component_weight))
  have hP0 : 0 ≤ height_of_mv_polynomial G := Finset.sum_nonneg fun m _ => height_nonneg_diophantine_height_bounds_3_2 _
  have h_product_factorization : height_of_mv_polynomial G = ∑ m ∈ G.support, diophantine_approximation_height_bounds.ht (G.coeff m) := rfl
  have c_as_poly_sum : c = ∑ m ∈ G.support, G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2) := by
    rw [hc, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp
  have hc_le : diophantine_approximation_height_bounds.ht c ≤ G.support.card + height_of_mv_polynomial G + G.support.card * ((N : ℝ) * N) := by
    rw [c_as_poly_sum]
    refine (height_sum_bound_root_height_and_homogeneous_degree_3 _ _).trans ?_
    have h1 := log_le_identity G.support.card
    have h2 : ∑ m ∈ G.support, diophantine_approximation_height_bounds.ht (G.coeff m * ((u : F) ^ m 0 * (v : F) ^ m 2)) ≤
        ∑ m ∈ G.support, (diophantine_approximation_height_bounds.ht (G.coeff m) + (N : ℝ) * N) := by
      refine Finset.sum_le_sum fun m hm => (height_submultiplicative_root_height_and_homogeneous_degree _ _).trans ?_
      have hd := homogeneous_support_degree_homogeneous_height_bounds hH hm
      have e1 := height_submultiplicative_root_height_and_homogeneous_degree ((u : F) ^ m 0) ((v : F) ^ m 2)
      rw [height_pow_root_height_and_homogeneous_degree, height_pow_root_height_and_homogeneous_degree] at e1
      have p1 : ((m 0 : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht (u : F) ≤ (m 0 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)
      have p2 : ((m 2 : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht (v : F) ≤ (m 2 : ℝ) * N :=
        mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)
      have two_pow_le_ack_three : ((m 0 : ℝ) + m 2) * N ≤ (N : ℝ) * N :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m 0 + m 2 ≤ N))
            (Nat.cast_nonneg _)
      nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  have hc0 := height_nonneg_diophantine_height_bounds_3_2 c
  have hat : ∀ t ∈ T, diophantine_approximation_height_bounds.ht (G.coeff t.1 * (((t.1 0).choose t.2.1 : F) * (u :
      F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))) ≤
          diophantine_approximation_height_bounds.ht (G.coeff t.1) + ((N : ℝ) + N * N) := by
    intro t ht
    rw [hT] at ht
    have hm : t.1 ∈ G.support := (Finset.mem_product.mp ht).1
    have hd := homogeneous_support_degree_homogeneous_height_bounds hH hm
    have e1 := height_submultiplicative_root_height_and_homogeneous_degree (G.coeff t.1) (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F) * (v : F) ^ (t.1 2 - t.2.2))
    have e2 := height_submultiplicative_root_height_and_homogeneous_degree (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1) *
      ((t.1 2).choose t.2.2 : F)) ((v : F) ^ (t.1 2 - t.2.2))
    have eval_rename_sum_inr_eq_aeval_map := height_submultiplicative_root_height_and_homogeneous_degree (((t.1 0).choose t.2.1 : F) * (u : F) ^ (t.1 0 - t.2.1))
        ((t.1 2).choose t.2.2 : F)
    have bounded_rational_projection_from_linear_map := height_submultiplicative_root_height_and_homogeneous_degree ((t.1 0).choose t.2.1 : F) ((u : F) ^ (t.1 0 - t.2.1))
    have c1 : diophantine_approximation_height_bounds.ht ((t.1 0).choose t.2.1 : F) ≤ t.1 0 := height_binomial_le_m _ _
    have c2 : diophantine_approximation_height_bounds.ht ((t.1 2).choose t.2.2 : F) ≤ t.1 2 := height_binomial_le_m _ _
    rw [height_pow_root_height_and_homogeneous_degree] at e2 bounded_rational_projection_from_linear_map
    have p1 : ((t.1 0 - t.2.1 : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht (u : F) ≤ (t.1 0 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hu' (height_nonneg_diophantine_height_bounds_3_2 _) (Nat.cast_nonneg _)
    have p2 : ((t.1 2 - t.2.2 : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht (v : F) ≤ (t.1 2 : ℝ) * N :=
      mul_le_mul (by exact_mod_cast Nat.sub_le _ _) hv' (height_nonneg_diophantine_height_bounds_3_2 _) (Nat.cast_nonneg _)
    have two_pow_le_ack_three : ((t.1 0 : ℝ) + t.1 2) * N ≤ (N : ℝ) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N))
          (Nat.cast_nonneg _)
    have pow_four_le_two_pow : (t.1 0 : ℝ) + t.1 2 ≤ N := by exact_mod_cast (by omega : t.1 0 + t.1 2 ≤ N)
    nlinarith
  have hsum := Finset.sum_le_sum hat
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have h_height_sum : ∑ t ∈ T, diophantine_approximation_height_bounds.ht (G.coeff t.1) = ((N : ℝ) + 1) ^ 2 * height_of_mv_polynomial G := by
    rw [hT, Finset.sum_product, h_product_factorization, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have A : (P.card : ℝ) * diophantine_approximation_height_bounds.ht c ≤ ((N : ℝ) + 1) ^ 2 *
      (G.support.card + height_of_mv_polynomial G + G.support.card * ((N : ℝ) * N)) :=
    mul_le_mul hPc hc_le hc0 (by positivity)
  have hx1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have B : (G.support.card : ℝ) * (((N : ℝ) + 1) ^ 2 * (2 + N + 2 * (N * N))) ≤
      ((N : ℝ) + 1) ^ 2 * (((N : ℝ) + 1) ^ 2 * (2 * ((N : ℝ) + 1) ^ 2)) := by
    refine mul_le_mul hS (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        (by positivity)
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have C : ((N : ℝ) + 1) ^ 2 * height_of_mv_polynomial G ≤ ((N : ℝ) + 1) ^ 6 * height_of_mv_polynomial G :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num)) hP0
  rw [h_continuous] at hsum ⊢
  rw [h_height_sum] at hsum
  nlinarith [A, B, C, hsum, hP0]

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
