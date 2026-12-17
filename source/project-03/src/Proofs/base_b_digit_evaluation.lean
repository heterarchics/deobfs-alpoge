module
public import Proofs.bounded_integral_presentation
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype

theorem base_b_digit_uniqueness {B : ℕ} : ∀ {m : ℕ} {d d' : Fin m → ℕ}, (∀ k, d k < B) → (∀ k, d' k < B) →
    ∑ k, d k * B ^ (k : ℕ) = ∑ k, d' k * B ^ (k : ℕ) → d = d'
  | 0, _, _, _, _, _ => funext fun k => k.elim0
  | m + 1, d, d', hd, hd', h => by
    have key : ∀ e : Fin (m + 1) → ℕ,
        ∑ k, e k * B ^ (k : ℕ) = e 0 + B * ∑ k : Fin m, e k.succ * B ^ (k : ℕ) := by
      intro e
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [key, key] at h
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0), Nat.mod_eq_of_lt (hd' 0)] using this
    rw [h0] at h
    have h1 := Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    have := base_b_digit_uniqueness (fun k => hd k.succ) (fun k => hd' k.succ) h1
    funext k
    exact Fin.cases (motive := fun k => d k = d' k) h0 (fun k => congrFun this k) k

section Kronecker
variable {τ : Type} [Fintype τ] (B : ℕ)

def eval_finsupp_base_b (s : τ →₀ ℕ) : ℕ := s.sum fun i k => k * B ^ (equivFin τ i : ℕ)

def mv_to_poly_base_b_eval (τ : Type) [Fintype τ] : MvPolynomial τ ℤ →ₐ[ℤ] Polynomial ℤ :=
  aeval fun i => Polynomial.X ^ (B ^ (equivFin τ i : ℕ))

variable {B}

theorem eval_monomial_base_b (s : τ →₀ ℕ) (a : ℤ) :
    mv_to_poly_base_b_eval B τ (monomial s a) = Polynomial.monomial (eval_finsupp_base_b B s) a := by
  rw [mv_to_poly_base_b_eval, aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_eq]
  congr 1
  simp only [Finsupp.prod, Finsupp.sum, eval_finsupp_base_b, ← pow_mul, Finset.prod_pow_eq_pow_sum, mul_comm]

theorem eval_poly_as_monomial_sum (p : MvPolynomial τ ℤ) :
    mv_to_poly_base_b_eval B τ p = ∑ s ∈ p.support, Polynomial.monomial (eval_finsupp_base_b B s) (p.coeff s) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => eval_monomial_base_b s _

theorem base_b_finsupp_injective {s t : τ →₀ ℕ} (hs : ∀ i, s i < B) (ht : ∀ i, t i < B)
    (h : eval_finsupp_base_b B s = eval_finsupp_base_b B t) : s = t := by
  have key : ∀ u : τ →₀ ℕ, eval_finsupp_base_b B u = ∑ k, u ((equivFin τ).symm k) * B ^ (k : ℕ) := by
    intro u
    rw [eval_finsupp_base_b, Finsupp.sum_fintype _ _ (by simp), ← Equiv.sum_comp (equivFin τ).symm]
    simp
  rw [key, key] at h
  have := base_b_digit_uniqueness (fun k => hs _) (fun k => ht _) h
  ext i
  simpa using congrFun this (equivFin τ i)

def coeffs_bounded_by_B (B : ℕ) (p : MvPolynomial τ ℤ) : Prop := ∀ s ∈ p.support, ∀ i, s i < B

theorem eval_coeff_preserved {p : MvPolynomial τ ℤ} (hp : coeffs_bounded_by_B B p) {s : τ →₀ ℕ} (hs : s ∈ p.support) :
    (mv_to_poly_base_b_eval B τ p).coeff (eval_finsupp_base_b B s) = p.coeff s := by
  rw [eval_poly_as_monomial_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single s]
  · simp
  · intro t ht height_one_spectrum_of_maximal
    rw [Polynomial.coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (base_b_finsupp_injective (hp t ht) (hp s hs) h) height_one_spectrum_of_maximal
  · exact fun h => absurd hs h

theorem eval_natAbs_sum_preserved {p : MvPolynomial τ ℤ} (hp : coeffs_bounded_by_B B p) :
    ∑ n ∈ (mv_to_poly_base_b_eval B τ p).support, ((mv_to_poly_base_b_eval B τ p).coeff n).natAbs =
      ∑ s ∈ p.support, (p.coeff s).natAbs := by
  have hsub : (mv_to_poly_base_b_eval B τ p).support ⊆ p.support.image (eval_finsupp_base_b B) := by
    intro n hn
    rw [Polynomial.mem_support_iff, eval_poly_as_monomial_sum, Polynomial.finsetSum_coeff] at hn
    obtain ⟨s, hs, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [Polynomial.coeff_monomial] at kernel_nonzero
    split_ifs at kernel_nonzero with h
    · exact Finset.mem_image.2 ⟨s, hs, h⟩
    · exact absurd rfl kernel_nonzero
  rw [Finset.sum_subset hsub (fun n _ hn => by simp [Polynomial.notMem_support_iff.1 hn]),
    Finset.sum_image (fun s hs t ht h => base_b_finsupp_injective (hp s hs) (hp t ht) h)]
  exact Finset.sum_congr rfl fun s hs => by rw [eval_coeff_preserved hp hs]

theorem eval_nonzero_preserved {p : MvPolynomial τ ℤ} (hp : coeffs_bounded_by_B B p) (h0 : p ≠ 0) : mv_to_poly_base_b_eval B τ p ≠ 0 := by
  obtain ⟨s, hs⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 h0)
  intro h
  have := eval_coeff_preserved hp hs
  rw [h, Polynomial.coeff_zero] at this
  exact (mem_support_iff.1 hs) this.symm

theorem eval_degree_bound_bounded_integral_presentation (hB : 0 < B) (p : MvPolynomial τ ℤ) :
    (mv_to_poly_base_b_eval B τ p).natDegree ≤ p.totalDegree * B ^ card τ := by
  rw [eval_poly_as_monomial_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => (Polynomial.natDegree_monomial_le _).trans ?_
  calc eval_finsupp_base_b B s ≤ ∑ i ∈ s.support, s i * B ^ card τ :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (Fin.is_lt _).le)
    _ = (s.sum fun _ e => e) * B ^ card τ := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * B ^ card τ := Nat.mul_le_mul_right _ (le_totalDegree hs)

end Kronecker

theorem total_degree_implies_bounded_coeffs {τ : Type} [Fintype τ] {g : ℕ} {p : MvPolynomial τ ℤ} (hp : p.totalDegree ≤ g) :
    coeffs_bounded_by_B (g + 1) p := fun _ hs i =>
  Nat.lt_succ_of_le ((monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree p i).trans hp))

theorem mahler_measure_le_sum_nat_abs_coeff (P : Polynomial ℤ) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ((∑ n ∈ P.support, (P.coeff n).natAbs : ℕ) : ℝ) := by
  refine (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans (le_of_eq ?_)
  rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ (Int.castRingHom ℂ).injective_int]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Nat.cast_natAbs]

theorem factor_degree_and_coeff_bound {τ : Type} [Fintype τ] {g : ℕ} {q c : MvPolynomial τ ℤ} (hτ : card τ ≤ g)
    (hc : main_estimates_and_descent g c) (hc0 : c ≠ 0) (hqc : q ∣ c) :
    q.totalDegree ≤ g ∧ ∑ s ∈ q.support, (q.coeff s).natAbs ≤ 2 ^ (2 * (g * (g + 1) ^ g) + g) := by
  obtain ⟨r, rfl⟩ := hqc
  have zero_character_bounded_denominator : q ≠ 0 := left_ne_zero_of_mul hc0
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hc0
  have total_coeff_degree : q.totalDegree ≤ g := by
    have := hc.1
    rw [totalDegree_mul_of_isDomain zero_character_bounded_denominator hr0] at this
    omega
  refine ⟨total_coeff_degree, ?_⟩
  have h_approx_2 := total_degree_implies_bounded_coeffs total_coeff_degree
  have hce := total_degree_implies_bounded_coeffs hc.1
  set κ := mv_to_poly_base_b_eval (g + 1) τ
  have valuation_compat_3 : κ (q * r) ≠ 0 := eval_nonzero_preserved hce hc0
  have hmul : κ (q * r) = κ q * κ r := map_mul _ _ _
  have height_bound_with_discriminant_height_and_lattice_definitions : κ r ≠ 0 := right_ne_zero_of_mul (hmul ▸ valuation_compat_3)
  set D := (κ q).natDegree
  have hD : D ≤ g * (g + 1) ^ g :=
    (eval_degree_bound_bounded_integral_presentation (Nat.succ_pos g) q).trans
      (Nat.mul_le_mul total_coeff_degree (Nat.pow_le_pow_right (Nat.succ_pos g) hτ))
  have hM : ((κ (q * r)).map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ g := by
    refine (mahler_measure_le_sum_nat_abs_coeff _).trans ?_
    rw [eval_natAbs_sum_preserved hce]
    exact_mod_cast hc.2
  have hcoeff : ∀ n, ((κ q).coeff n).natAbs ≤ 2 ^ D * 2 ^ g := by
    intro n
    have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure n
      ((κ q).map (Int.castRingHom ℂ)) ((κ r).map (Int.castRingHom ℂ))
      (Polynomial.one_le_mahlerMeasure_of_ne_zero height_bound_with_discriminant_height_and_lattice_definitions)
    rw [← Polynomial.map_mul, ← hmul, Polynomial.natDegree_map_eq_of_injective
      (Int.castRingHom ℂ).injective_int, Polynomial.coeff_map] at h1
    have h2 : (((κ q).coeff n).natAbs : ℝ) ≤ (D.choose n : ℝ) * 2 ^ g := by
      refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)))
      simp [Nat.cast_natAbs]
    have h3 : (D.choose n : ℝ) ≤ 2 ^ D := by exact_mod_cast Nat.choose_le_two_pow D n
    have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    exact_mod_cast h4
  rw [← eval_natAbs_sum_preserved h_approx_2]
  calc ∑ n ∈ (κ q).support, ((κ q).coeff n).natAbs ≤ (κ q).support.card * (2 ^ D * 2 ^ g) := by
        simpa using Finset.sum_le_card_nsmul _ _ _ fun n _ => hcoeff n
    _ ≤ (D + 1) * (2 ^ D * 2 ^ g) := Nat.mul_le_mul_right _ (Polynomial.card_supp_le_succ_natDegree _)
    _ ≤ 2 ^ D * (2 ^ D * 2 ^ g) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = 2 ^ (2 * D + g) := by ring
    _ ≤ 2 ^ (2 * (g * (g + 1) ^ g) + g) := Nat.pow_le_pow_right two_pos (by omega)

theorem option_equiv_eval_eq_aeval_bounded_integral_presentation {τ : Type} (q : MvPolynomial τ ℤ) (H : MvPolynomial (Option τ) ℤ) :
    (optionEquivLeft ℤ τ H).eval q = aeval (fun o : Option τ => o.elim q X) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem root_divides_trailing_coeff {A : Type} [CommRing A] [IsDomain A] {Q : Polynomial A} {q : A}
    (hq : q ≠ 0) (h : Q.eval q = 0) : q ∣ Q.trailingCoeff := by
  set j := Q.natTrailingDegree with hj
  obtain ⟨R, hR⟩ : Polynomial.X ^ j ∣ Q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have r_nonneg : R.eval q = 0 := by
    rw [hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hq)
  have hc : Q.trailingCoeff = R.coeff 0 := by
    rw [Polynomial.trailingCoeff, ← hj, hR, Polynomial.coeff_X_pow_mul']
    simp
  have := Polynomial.sub_dvd_eval_sub q 0 R
  rw [r_nonneg, sub_zero, zero_sub, ← Polynomial.coeff_zero_eq_eval_zero, dvd_neg] at this
  rw [hc]
  exact this

theorem lift_preserves_polynomial_height_bound : lift_preserves_polynomial_bound_bounded_integral_presentation := by
  intro G G' hGG' E g q hτ hq
  obtain ⟨H, h_alg_indep_apply, h_second_component_15, h_nonneg_13⟩ := hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_alg_independent_4, -⟩ := bounded_poly_closure_properties_holds E.τ E.τ g g 0 0
  have hQb := h_alg_independent_4 H h_second_component_15
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) := by
    intro a b hab
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    apply E.indep
    simpa [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap] using hab
  have hP0 : aeval (fun o : Option E.τ => o.elim q X) H = 0 := by
    apply hinj
    rw [map_zero, ← h_nonneg_13, aeval_eq_bind₁, aeval_bind₁]
    refine congrArg (fun f => aeval f H) (funext fun o => ?_)
    cases o <;> simp
  set Q := optionEquivLeft ℤ E.τ H
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h
    exact h_alg_indep_apply ((optionEquivLeft ℤ E.τ).injective (h.trans (map_zero _).symm))
  have hQe : Q.eval q = 0 := by rw [option_equiv_eval_eq_aeval_bounded_integral_presentation, hP0]
  have hG := hGG'.1
  have h1 : g + 1 ≤ G^[1] g := by simpa using hG.lower_tail_sup g
  have h0 : g ≤ G^[1] g := (Nat.le_succ g).trans h1
  have h2 : (g + 1) ^ g ≤ G^[2] g := hG.two_pow_q_le_C h1 h0
  have h3 : g * (g + 1) ^ g ≤ G^[3] g := hG.dual_scalar_mul_le (hG.up h0 (by norm_num)) h2
  have h4 : 2 * (g * (g + 1) ^ g) ≤ G^[4] g := by rw [two_mul]; exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h3 h3
  have h5 : 2 * (g * (g + 1) ^ g) + g ≤ G^[5] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h4 (hG.up h0 (by norm_num))
  have hg : g ≤ G' g := hGG'.le h0 (by norm_num)
  have hE : 2 * (g * (g + 1) ^ g) + g ≤ G' g := hGG'.le h5 (by norm_num)
  by_cases zero_character_bounded_denominator : q = 0
  · subst zero_character_bounded_denominator
    exact ⟨by simp, by simp⟩
  obtain ⟨total_coeff_degree, hsum⟩ := factor_degree_and_coeff_bound hτ (hQb.2 _) (Polynomial.trailingCoeff_nonzero_iff_nonzero.2 h_log_height_nonneg_2)
    (root_divides_trailing_coeff zero_character_bounded_denominator hQe)
  exact ⟨total_coeff_degree.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hE)⟩

end bounded_height_framework.bounded_integral_presentation
