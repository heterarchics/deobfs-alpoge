import Proofs.bivariate_poly_homogenization

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D

section Ring
variable {R : Type*} [CommRing R]

private theorem mv_polynomial_two_var_unfold (G : MvPolynomial (Fin 2) R) :
    mv_to_univariate_eval_height_bound_transcendence G = ∑ d ∈ G.support, C (C (G.coeff d) * X ^ d 0) * X ^ d 1 := by
  rw [mv_to_univariate_eval_height_bound_transcendence, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

private theorem mv_polynomial_two_var_coefficient (G : MvPolynomial (Fin 2) R) (j : ℕ) :
    (mv_to_univariate_eval_height_bound_transcendence G).coeff j = ∑ d ∈ G.support, if j = d 1 then C (G.coeff d) * X ^ d 0 else 0 := by
  rw [mv_polynomial_two_var_unfold, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

private theorem support_degree_le_total_degree_house_gauss_norm_bounds {G : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) :
    d 0 + d 1 ≤ G.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem univariate_reduction_commutes_with_ring_hom {S : Type*} [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    mv_to_univariate_eval_height_bound_transcendence (G.map f) = (mv_to_univariate_eval_height_bound_transcendence G).map (mapRingHom f) := by
  simp only [mv_to_univariate_eval_height_bound_transcendence]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem univariate_natDegree_le_totalDegree_height_bound_transcendence (G : MvPolynomial (Fin 2) R) : (mv_to_univariate_eval_height_bound_transcendence G).natDegree ≤ G.totalDegree := by
  rw [mv_polynomial_two_var_unfold]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := support_degree_le_total_degree_house_gauss_norm_bounds hd; omega)

theorem univariate_coeff_degree_bound {G : MvPolynomial (Fin 2) R} {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (j : ℕ) :
    ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).natDegree ≤ δ - j := by
  rw [mv_polynomial_two_var_coefficient]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  split_ifs with h
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := support_degree_le_total_degree_house_gauss_norm_bounds hd; omega)
  · simp

private theorem taylor_shift_degree_bound (δ : ℕ) (e : R) (p : R[X]) :
    (homogenized_coefficient_sum δ e p).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have h_linear_map_2 : (C e * X + 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have house_pow_le_pow_house : ((C e * X + 1 : R[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k h_linear_map_2)
  calc (C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)).natDegree
      ≤ (C (p.coeff k) * (C e * X + 1) ^ k).natDegree + (X ^ (δ - k) : R[X]).natDegree :=
          natDegree_mul_le
    _ ≤ (0 + k) + (δ - k) :=
        add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_C _).le house_pow_le_pow_house))
            (natDegree_X_pow_le _)
    _ ≤ δ := by omega

private theorem polynomial_sum_coeff_extract (N : ℕ) (a : ℕ → R[X]) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).coeff i = if i < N then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem polynomial_sum_degree_lt (N : ℕ) (a : ℕ → R[X]) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [polynomial_sum_coeff_extract, ite_eq_right_iff]
  intro h
  omega

variable [Nontrivial R]

omit [Nontrivial R] in
theorem monic_polynomial_is_monic_height_bound_transcendence (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : (lift_univariate_from_bivariate δ e G).Monic :=
  monic_X_pow_add (polynomial_sum_degree_lt _ _)

theorem monic_polynomial_natDegree_eq (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (lift_univariate_from_bivariate δ e G).natDegree = (mv_to_univariate_eval_height_bound_transcendence G).natDegree := by
  rw [lift_univariate_from_bivariate, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact polynomial_sum_degree_lt _ _

theorem reversed_coeff_degree_bound {G : MvPolynomial (Fin 2) R} {δ : ℕ} (e : R)
    (hδ : G.totalDegree ≤ δ)
    (i : ℕ) : ((lift_univariate_from_bivariate δ e G).coeff i).natDegree ≤ δ * ((lift_univariate_from_bivariate δ e G).natDegree - i) := by
  rw [monic_polynomial_natDegree_eq, lift_univariate_from_bivariate, coeff_add, coeff_X_pow, polynomial_sum_coeff_extract]
  split_ifs with h₁ h₂ h₂
  · omega
  · simp
  · rw [zero_add]
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (taylor_shift_degree_bound _ _ _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (taylor_shift_degree_bound _ _ _)))).trans ?_
    have : (mv_to_univariate_eval_height_bound_transcendence G).natDegree - i = ((mv_to_univariate_eval_height_bound_transcendence G).natDegree - 1 - i) + 1 := by omega
    rw [this]
    nlinarith
  · simp
end Ring

private theorem taylor_shift_eval_identity {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {δ : ℕ} (e : R)
    {p : R[X]} (hp : p.natDegree ≤ δ) {x t : S} (ht : (x - g e) * t = 1) :
    (homogenized_coefficient_sum δ e p).eval₂ g t = t ^ δ * p.eval₂ g x := by
  have hx : g e * t + 1 = x * t := by linear_combination (-1 : S) * ht
  rw [homogenized_coefficient_sum, eval₂_finsetSum, eval₂_eq_sum_range' g (n := δ + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hx]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  ring

private theorem eval2_eq_aeval_pair {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x y : S)
    (G : MvPolynomial (Fin 2) R) : (mv_to_univariate_eval_height_bound_transcendence G).eval₂ (eval₂RingHom g x) y =
        MvPolynomial.eval₂ g ![x, y] G := by
  change eval₂RingHom (eval₂RingHom g x) y (mv_to_univariate_eval_height_bound_transcendence G) = _
  rw [mv_to_univariate_eval_height_bound_transcendence, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem binomial_sum_factorization {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (T A y : S) (b : ℕ → S) :
    (A * T * y) ^ N + ∑ j ∈ Finset.range N, T * b j * (T * A) ^ (N - 1 - j) * (A * T * y) ^ j =
      T ^ N * A ^ (N - 1) * (∑ j ∈ Finset.range N, b j * y ^ j + A * y ^ N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, M = j + k := ⟨M - j, by have := Finset.mem_range.mp hj; omega⟩
    rw [show j + k + 1 - 1 - j = k by omega, show j + k + 1 - 1 = j + k by omega]
    ring
  · rw [Nat.add_sub_cancel]
    ring

private theorem inversion_evaluation_identity {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (hN : 0 < (mv_to_univariate_eval_height_bound_transcendence G).natDegree) (e : R)
    (x y t : S) (ht : (x - g e) * t = 1) :
    (lift_univariate_from_bivariate δ e G).eval₂ (eval₂RingHom g t) ((mv_to_univariate_eval_height_bound_transcendence G).leadingCoeff.eval₂ g x * t ^ δ * y) =
      t ^ (δ * (mv_to_univariate_eval_height_bound_transcendence G).natDegree) * (mv_to_univariate_eval_height_bound_transcendence G).leadingCoeff.eval₂ g x ^ ((mv_to_univariate_eval_height_bound_transcendence G).natDegree - 1) *
        MvPolynomial.eval₂ g ![x, y] G := by
  have total_coeff_degree : ∀ j, ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).natDegree ≤ δ :=
    fun j => (univariate_coeff_degree_bound hδ j).trans (Nat.sub_le _ _)
  have hs : ∀ j, (homogenized_coefficient_sum δ e ((mv_to_univariate_eval_height_bound_transcendence G).coeff j)).eval₂ g t =
      t ^ δ * ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).eval₂ g x :=
    fun j => taylor_shift_eval_identity g e (total_coeff_degree j) ht
  have hsN : (homogenized_coefficient_sum δ e (mv_to_univariate_eval_height_bound_transcendence G).leadingCoeff).eval₂ g t =
      t ^ δ * (mv_to_univariate_eval_height_bound_transcendence G).leadingCoeff.eval₂ g x :=
    taylor_shift_eval_identity g e (total_coeff_degree _) ht
  rw [← eval2_eq_aeval_pair, eval₂_eq_sum_range (p := mv_to_univariate_eval_height_bound_transcendence G), Finset.sum_range_succ, lift_univariate_from_bivariate]
  simp only [eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow,
    hs, hsN, coeff_natDegree]
  rw [pow_mul]
  exact binomial_sum_factorization hN (t ^ δ) _ y (fun j => ((mv_to_univariate_eval_height_bound_transcendence G).coeff j).eval₂ g x)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem leading_coeff_eval_identity {L : Type} [Field L] (φ : K →+* L) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) (hN : 0 < (mv_to_univariate_eval_height_bound_transcendence G₀).natDegree) (e : ℕ) (x y t : L)
    (ht : (x - e) * t = 1) :
    tensor_table_evaluate φ t ((mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x * t ^ δ * y)
        (lift_univariate_from_bivariate δ (e : 𝓞 K) G₀) =
      t ^ (δ * (mv_to_univariate_eval_height_bound_transcendence G₀).natDegree) * (mv_to_univariate_eval_height_bound_transcendence G₀).leadingCoeff.eval₂
          (φ.comp (algebraMap (𝓞 K) K)) x ^
        ((mv_to_univariate_eval_height_bound_transcendence G₀).natDegree - 1) * MvPolynomial.eval₂
            (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
  have hte : (x - (φ.comp (algebraMap (𝓞 K) K)) (e : 𝓞 K)) * t = 1 := by rw [map_natCast]; exact ht
  exact inversion_evaluation_identity _ G₀ hδ hN _ x y t hte

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
