module
public import Proofs.continuous_root_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {d : ℕ}

private lemma eval_unfold (r : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : eval_poly_at_point_gaussian_theta_transformations r s y = Polynomial.eval₂ (MvPolynomial.eval s) y r := by
  unfold eval_poly_at_point_gaussian_theta_transformations
  rw [Polynomial.eval_map]

private lemma polynomial_evaluation_continuity (r : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations r p.1 p.2 := by
  have h : ∀ p : (Fin d → ℂ) × ℂ, eval_poly_at_point_gaussian_theta_transformations r p.1 p.2 =
      ∑ i ∈ Finset.range (r.natDegree + 1), eval p.1 (r.coeff i) * p.2 ^ i := by
    intro p
    rw [eval_unfold, Polynomial.eval₂_eq_sum_range]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma aeval_coord_eval_commute {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval t R) = eval (fun j => eval x (t j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

private lemma eval_composition_with_algebra_map {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (l : MvPolynomial ι ℂ)
    (x : ι → ℂ) (A : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (Polynomial.eval₂ (aeval t).toRingHom l A) =
      eval_poly_at_point_gaussian_theta_transformations A (fun j => eval x (t j)) (eval x l) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, eval_unfold]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, eval_unfold, map_mul, map_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_coord_eval_commute]

private def homogenization_polynomial {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ m ∈ r.support, Polynomial.C (MvPolynomial.C (r.coeff m) * D ^ (N - ∑ i, m i)) *
    ∏ i, G i ^ m i

private lemma homogenization_eval_identity_gaussian_theta_transformations {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ)
    (hr : r.totalDegree ≤ N) (s : Fin d → ℂ) (y : ℂ) (hD : eval s D ≠ 0) :
    eval_poly_at_point_gaussian_theta_transformations (homogenization_polynomial D G N r) s y =
      eval s D ^ N * eval (fun i => eval_poly_at_point_gaussian_theta_transformations (G i) s y / eval s D) r := by
  rw [eval_unfold, MvPolynomial.eval_eq' _ r, Finset.mul_sum]
  simp only [homogenization_polynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, ← eval_unfold]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : (∑ i, m i) ≤ N := by
    have := (le_totalDegree hm).trans hr
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le total_coeff_degree
  rw [hj, Nat.add_sub_cancel_left]
  simp only [map_mul, MvPolynomial.eval_C, map_pow, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, pow_add]
  field_simp

theorem hilbert_irreducibility_bound_implies_prop : root_bound_implies_rational_representation := by
  intro hcov ι _ P h d 𝒢 hP hpres q w hq bounded_integral_power_and_root hcont
  obtain ⟨h_measurable_2, hFi, hD0, hind, -, h_normalized_ratio, hnum, hsurj, hsep⟩ := hpres
  set append_five : (Fin d → ℂ) × ℂ → ι → ℂ :=
    fun p i => eval_poly_at_point_gaussian_theta_transformations (𝒢.index_zero_index_type_constructors_3 i) p.1 p.2 / eval p.1 𝒢.field_sum_sq_bound with h_eval_ratio_def
  have hlift : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.field_sum_sq_bound ≠ 0 → eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn p.1 p.2 = 0 →
      append_five p ∈ zeroLocus ℂ P ∧ 𝒢.coord_change_map (append_five p) = p.1 := by
    intro p hD hF
    obtain ⟨x, hx, hxs, hxy⟩ := hsurj p.1 p.2 hD hF
    have hxe : append_five p = x := by
      funext i
      have := (hnum x hx (by rw [hxs]; exact hD)).2 i
      rw [hxs, hxy] at this
      simp only [h_eval_ratio_def]
      rw [← this]
      field_simp
    exact hxe ▸ ⟨hx, hxs⟩
  have h_rk_apply : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0 →
      append_five (𝒢.coord_change_map x, eval x 𝒢.sep) = x := by
    intro x hx hD
    funext i
    simp only [h_eval_ratio_def]
    rw [← (hnum x hx hD).2 i]
    field_simp
  have hmaps : Set.MapsTo append_five {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.field_sum_sq_bound ≠ 0 ∧
      eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn p.1 p.2 = 0} {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ≠ 0} :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := hlift p hp.1 hp.2
      exact ⟨h1, by rw [h2]; exact hp.1⟩
  have h_continuous_on_10 : ContinuousOn append_five {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.field_sum_sq_bound ≠ 0 ∧
      eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn p.1 p.2 = 0} := by
    refine continuousOn_pi.2 fun i => ?_
    exact (polynomial_evaluation_continuity _).continuousOn.div
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1
  set n := q.natDegree
  set N := (Finset.range n).sup fun k => (q.coeff k).totalDegree
  set a : ℕ → Polynomial (MvPolynomial (Fin d) ℂ) := fun k =>
    Polynomial.C 𝒢.field_sum_sq_bound ^ (N * (n - 1 - k)) * homogenization_polynomial 𝒢.field_sum_sq_bound 𝒢.index_zero_index_type_constructors_3 N (q.coeff k) with ha
  set Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ)) :=
    Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k with hQ
  have h_witness_exists_2 : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  set v : (Fin d → ℂ) × ℂ → ℂ := fun p => eval p.1 𝒢.field_sum_sq_bound ^ N * w (append_five p) with ratio_le_sum_cross
  have h_cont_on_2 : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.field_sum_sq_bound ≠ 0 ∧
      eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn p.1 p.2 = 0} :=
    (((MvPolynomial.continuous_eval _).comp continuous_fst).pow N).continuousOn.mul
      (hcont.comp h_continuous_on_10 hmaps)
  have h_polynomial_case : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.field_sum_sq_bound ≠ 0 → eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0 := by
    intro p hD hF
    have hr := bounded_integral_power_and_root (append_five p) (hmaps ⟨hD, hF⟩).1 (hmaps ⟨hD, hF⟩).2
    rw [hq.as_sum] at hr
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at hr
    simp only [hQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have log_height_bound_2 : ∀ k ∈ Finset.range n,
        Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2 (a k) * v p ^ k =
          eval p.1 𝒢.field_sum_sq_bound ^ (N * n) * (eval (append_five p) (q.coeff k) * w (append_five p) ^ k) := by
      intro k hk
      have main_result_q_submodule_and_formal_series := Finset.mem_range.1 hk
      have h_coeff_degree_5 : (q.coeff k).totalDegree ≤ N :=
        Finset.le_sup (f := fun k => (q.coeff k).totalDegree) hk
      simp only [ha, ratio_le_sum_cross, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        ← eval_unfold]
      rw [homogenization_eval_identity_gaussian_theta_transformations _ _ _ _ h_coeff_degree_5 _ _ hD]
      have exp_nilpotent_intertiner : N * n = N * (n - 1 - k) + N + N * k := by
        have : n = (n - 1 - k) + 1 + k := by omega
        conv_lhs => rw [this]
        ring
      rw [exp_nilpotent_intertiner, pow_add, pow_add, mul_pow, ← pow_mul]
      simp only [h_eval_ratio_def]
      ring
    rw [Finset.sum_congr rfl log_height_bound_2, ← Finset.mul_sum]
    have hlead : v p ^ n = eval p.1 𝒢.field_sum_sq_bound ^ (N * n) * w (append_five p) ^ n := by
      simp only [ratio_le_sum_cross, mul_pow, ← pow_mul]
    rw [hlead, ← mul_add]
    exact mul_eq_zero_of_right _ hr
  obtain ⟨B, A, hB, hBA⟩ := hcov d 𝒢.eqn 𝒢.field_sum_sq_bound h_measurable_2 hFi hD0 hsep Q v h_witness_exists_2 h_polynomial_case h_cont_on_2
  refine ⟨Polynomial.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep A, aeval 𝒢.coord (B * 𝒢.field_sum_sq_bound ^ N),
    hind _ (mul_ne_zero hB (pow_ne_zero _ hD0)), fun x hx hD => ?_⟩
  have hF : eval_poly_at_point_gaussian_theta_transformations 𝒢.eqn (𝒢.coord_change_map x) (eval x 𝒢.sep) = 0 := h_normalized_ratio x hx
  have := hBA (𝒢.coord_change_map x, eval x 𝒢.sep) hD hF
  simp only [ratio_le_sum_cross, h_rk_apply x hx hD] at this
  rw [aeval_coord_eval_commute, eval_composition_with_algebra_map, map_mul, map_pow]
  change eval (𝒢.coord_change_map x) B * eval (𝒢.coord_change_map x) 𝒢.field_sum_sq_bound ^ N * w x = _
  rw [mul_assoc, this]
  rfl

end bounded_height_framework_2.gaussian_theta_transformations
