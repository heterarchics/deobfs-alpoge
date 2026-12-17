module
public import Proofs.multivar_poly_vanishing
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

section Laws
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem poly_degree_monotone_algebraic_independence_bounding (h : g ≤ g') (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem zero_polynomial_satisfies_property : bounded_height_number_field_structure g (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

private theorem constant_one_genericity : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow

private theorem degree_of_variable (hg : 1 ≤ g) (i : σ) : bounded_height_number_field_structure g (X i : MvPolynomial σ ℤ) :=
  poly_degree_monotone_algebraic_independence_bounding hg ((bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.1 i)

private theorem valuation_neg_ball_containment_transcendence (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 hP

private theorem valuation_mul_ball_containment_transcendence (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) : bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_pow_number_field_approximation_and_witt_vectors (hP : bounded_height_number_field_structure g P) (k : ℕ) : bounded_height_number_field_structure (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem height_rename_injective_number_field_approximation_and_witt_vectors (f : σ → τ) (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem cone_aeval (hP : bounded_height_number_field_structure g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, bounded_height_number_field_structure g' (f i)) : bounded_height_number_field_structure (g + g * g') (aeval f P) :=
  (bounded_poly_closure_properties_holds σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem height_finset_sum_number_field_approximation_and_witt_vectors (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_structure g (f i)) : bounded_height_number_field_structure (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem height_finset_prod_number_field_approximation_and_witt_vectors (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_structure g (f i)) : bounded_height_number_field_structure (s.card * g) (∏ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

end Laws

section section_scope_8
variable {σ τ : Type}

private theorem poly_height_derivative {b : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (h : bounded_univariate_poly_of_mv b ν) : bounded_univariate_poly_of_mv (2 * b) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ ν.natDegree
  · have hC : bounded_height_number_field_structure b (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) :=
      (bounded_poly_closure_properties_holds σ σ b b 0 0).2.2.2.1 _ (by
        rw [Int.natAbs_natCast]; exact (hk.trans h.1).trans Nat.lt_two_pow_self.le)
    simpa [two_mul] using valuation_mul_ball_containment_transcendence (h.2 (k + 1)) hC
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact zero_polynomial_satisfies_property

private theorem linear_poly_height_bound {b : ℕ} {r : MvPolynomial σ ℤ} (hb : 1 ≤ b) (hr : bounded_height_number_field_structure b r) :
    bounded_univariate_poly_of_mv b (Polynomial.X - Polynomial.C r) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le r).trans hb, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using valuation_neg_ball_containment_transcendence hr
  · simpa using (constant_one_genericity : bounded_height_number_field_structure b (1 : MvPolynomial σ ℤ))
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using
      (zero_polynomial_satisfies_property : bounded_height_number_field_structure b (0 : MvPolynomial σ ℤ))

private theorem valuation_bound_ball_containment_transcendence {ι : Type} {b : ℕ} {ν : Polynomial (MvPolynomial τ ℤ)}
    (hν : bounded_univariate_poly_of_mv b ν) {a : τ → MvPolynomial ι ℤ} (ha : ∀ i, bounded_height_number_field_structure b (a i))
    {y : MvPolynomial ι ℤ} (hy : bounded_height_number_field_structure b y) : bounded_height_number_field_structure ((b + 2) ^ 3) (eval_multivar_poly_at_point a y ν) := by
  unfold eval_multivar_poly_at_point
  rw [Polynomial.eval₂_eq_sum_range]
  refine poly_degree_monotone_algebraic_independence_bounding ?_ (height_finset_sum_number_field_approximation_and_witt_vectors _ _ fun k hk =>
    poly_degree_monotone_algebraic_independence_bounding (g' := b + b * b + b * b) ?_ (valuation_mul_ball_containment_transcendence (cone_aeval (hν.2 k) a ha)
      (height_pow_number_field_approximation_and_witt_vectors hy k)))
  · have := hν.1
    simp only [Finset.card_range]
    nlinarith
  · have := (Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ hν.1)
    have : k * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    omega

private theorem aeval_commutes {ι R : Type} [CommRing R] (x : ι → R) (a : τ → MvPolynomial ι ℤ)
    (y : MvPolynomial ι ℤ) (ν : Polynomial (MvPolynomial τ ℤ)) :
    aeval x (eval_multivar_poly_at_point a y ν) = eval_multivar_poly_at_point (fun i => aeval x (a i)) (aeval x y) ν := by
  unfold eval_multivar_poly_at_point
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  ext <;> simp

private theorem X_pow_mul_x {R : Type} [CommRing R] (w : τ → R) (z : R) (r : ℕ)
    (χ : Polynomial (MvPolynomial τ ℤ)) :
    eval_multivar_poly_at_point w z (Polynomial.X ^ r * χ) = z ^ r * eval_multivar_poly_at_point w z χ := by
  simp [eval_multivar_poly_at_point]

private theorem poly_factor_X_pow_const {R : Type} [CommRing R] [IsDomain R] (p : Polynomial R)
    (hp : p ≠ 0) :
    ∃ p' : Polynomial R, p = Polynomial.X ^ p.natTrailingDegree * p' ∧ p'.coeff 0 ≠ 0 ∧
      p'.natDegree ≤ p.natDegree ∧ ∀ k, p'.coeff k = p.coeff (k + p.natTrailingDegree) := by
  set r := p.natTrailingDegree
  obtain ⟨p', hp'⟩ := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := p) hd
  have hc : ∀ k, p'.coeff k = p.coeff (k + r) := fun k => by
    rw [hp', Polynomial.coeff_X_pow_mul]
  have h0 : p' ≠ 0 := by rintro rfl; exact hp (by simpa using hp')
  refine ⟨p', hp', ?_, ?_, hc⟩
  · rw [hc, zero_add]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp
  · conv_rhs => rw [hp']
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) h0]
    omega

end section_scope_8

theorem main_result_ball_containment_transcendence_4 : witt_vector_ideal_bounds := by
  intro G G' hG h_intro_67 h_valuation_norm_2 h_extra_55 ι F _ _ _ _ g S D t T hι hS hD hSt h_diff_det bounded_integral_power_and_root
  classical
  set w : T → F := fun i => t i
  choose ν term_fgsusk h_fourth_component_8 h_fourth_4 h_nu_prop h_chosen_measure using fun l : {l // l ∉ T} => h_valuation_norm_2 T F g w (t l) (bounded_integral_power_and_root l.1 l.2)
  have hlc : ∀ l, (ν l).leadingCoeff ≠ 0 := fun l h => h_fourth_4 l (by rw [h, map_zero])
  obtain ⟨s, hs, hsS⟩ := h_extra_55 ι g hι
  set Q := s.filter (· ∈ S)
  have h_q_lt_two_pow : ∀ q, q ∈ S → q ∈ Q := fun q h => Finset.mem_filter.2 ⟨hsS q (hS q h), h⟩
  let split : ι → {l // l ∉ T} ⊕ T := fun l => if h : l ∈ T then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  have hsplit : ∀ {R : Type} (x : ι → R),
      Sum.elim (fun l : {l // l ∉ T} => x l) (fun i : T => x i) ∘ split = x := by
    intro R x; funext l; simp only [Function.comp, split]; split_ifs <;> rfl
  have h_g_dominates : g ≤ G g := (hG.1.lower_tail_sup g).le
  have hβ : card {l // l ∉ T} ≤ g := (Fintype.card_subtype_le _).trans hι
  choose χ e h_chi_property h_chi_prop_2 h_last_cond_3 using fun q : Q => h_intro_67 T {l // l ∉ T} (G g) ν
    (Polynomial.X - Polynomial.C (rename split q.1)) (hβ.trans h_g_dominates) (fun l => ⟨term_fgsusk l, h_fourth_component_8 l⟩)
    (linear_poly_height_bound (by have := hG.1.lower_tail_sup g; omega)
      (poly_degree_monotone_algebraic_independence_bounding h_g_dominates (height_rename_injective_number_field_approximation_and_witt_vectors split (hS q.1 (Finset.mem_filter.1 q.2).2))))
    (Polynomial.monic_X_sub_C _)
  have h_embed_exists : ∀ q, χ q ≠ 0 := fun q h => by
    have := h_chi_prop_2 q
    rw [h, Polynomial.leadingCoeff_zero] at this
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hlc l) this.symm
  choose χ' h_apply_25 h_deriv_nonneg h_factor_9 factor_out_result using fun q => poly_factor_X_pow_const (χ q) (h_embed_exists q)
  by_cases hex : ∃ q, aeval w ((χ' q).coeff 0) = 0
  · obtain ⟨q, hq⟩ := hex
    refine .inr ⟨_, h_deriv_nonneg q, poly_degree_monotone_algebraic_independence_bounding (hG.le (i := 2) le_rfl (by norm_num)) ?_, hq⟩
    rw [factor_out_result]
    exact (h_chi_property q).2 _
  simp only [not_exists] at hex
  have hrel : ∀ {R : Type} [CommRing R] (x : ι → R) (l : {l // l ∉ T}),
      aeval x (eval_multivar_poly_at_point (fun i : T => X i.1) (X l.1) (ν l)) =
        eval_multivar_poly_at_point (fun i : T => x i) (x l) (ν l) :=
    fun x l => by rw [aeval_commutes]; simp only [aeval_X]
  let f : Q → MvPolynomial ι ℤ := fun q => eval_multivar_poly_at_point (fun i : T => X i.1) q.1 (χ' q)
  let ball_data : decomposition_data_ball_containment_transcendence ι := ⟨T, ν, 0⟩
  refine .inl ⟨⟨T, ν, D * ball_data.lead * ball_data.derivative_product * ∏ q, f q⟩, ?_, ?_⟩
  · have h_iso : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
    refine ⟨hG.le (i := 0) hι (by norm_num), fun l => ⟨(term_fgsusk l).1.trans h_iso,
      fun k => poly_degree_monotone_algebraic_independence_bounding h_iso ((term_fgsusk l).2 k)⟩, h_fourth_component_8, ?_, (dvd_mul_left _ _).mul_right _,
      ((dvd_mul_left _ _).mul_right _).mul_right _⟩
    have h1 : 1 ≤ 2 * G g := by have := hG.1.lower_tail_sup g; omega
    have h2 : g ≤ G (G g) := h_g_dominates.trans (hG.1.lower_tail_sup _).le
    have hlead : bounded_height_number_field_structure (card {l // l ∉ T} * G g) ball_data.lead := by
      have := height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun l _ =>
        height_rename_injective_number_field_approximation_and_witt_vectors Subtype.val ((term_fgsusk l).2 (ν l).natDegree)
      rwa [Finset.card_univ] at this
    have det_ratio_eq : bounded_height_number_field_structure (card {l // l ∉ T} * (2 * G g + 2) ^ 3) ball_data.derivative_product := by
      have := height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun l _ =>
        valuation_bound_ball_containment_transcendence (poly_height_derivative (term_fgsusk l)) (fun i => degree_of_variable (σ := ι) h1 i.1)
          (degree_of_variable h1 l.1)
      rwa [Finset.card_univ] at this
    have H_product_rule : bounded_height_number_field_structure (Q.card * (G (G g) + 2) ^ 3) (∏ q, f q) := by
      have := height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ f fun q _ => valuation_bound_ball_containment_transcendence
        ⟨(h_factor_9 q).trans (h_chi_property q).1, fun k => by rw [factor_out_result]; exact (h_chi_property q).2 _⟩
        (fun i => degree_of_variable (σ := ι) (by have := hG.1.lower_tail_sup (G g); omega) i.1)
        (poly_degree_monotone_algebraic_independence_bounding h2 (hS q.1 (Finset.mem_filter.1 q.2).2))
      rwa [Finset.card_univ, Fintype.card_coe] at this
    refine poly_degree_monotone_algebraic_independence_bounding (hG.le (i := 5) ?_ (by norm_num))
      (valuation_mul_ball_containment_transcendence (valuation_mul_ball_containment_transcendence (valuation_mul_ball_containment_transcendence hD hlead) det_ratio_eq) H_product_rule)
    set K := G^[3] g
    have h_finrank_bound_7 := hG.1.thousand_le_double_iterate g
    have hA : (2 * G g + 2) ^ 3 ≤ K := hG.1.iterate_grow_power_bound (i := 2)
      (by have : G g + G g ≤ G^[2] g := hG.1.c_plus_8_le_C (i := 1) le_rfl le_rfl; omega)
      (by omega)
    have hB : (G (G g) + 2) ^ 3 ≤ K := hG.1.iterate_grow_power_bound (i := 2) le_rfl (by omega)
    have h_le_add : g ≤ K := hG.1.le_iterate_self 3 g
    have hGK : G g ≤ K := hG.1.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
    have h_rat_in_o : Q.card ≤ K := (Finset.card_filter_le _ _).trans (hs.trans hGK)
    have k_subset_k' : 4 * (K * K) ≤ G^[5] g :=
      hG.1.entropy_subadditive (hG.1.up (le_trans (by norm_num) h_finrank_bound_7) (by norm_num)) (hG.1.entropy_subadditive le_rfl le_rfl)
    have := Nat.le_mul_self K
    have := Nat.mul_le_mul (hβ.trans h_le_add) hGK
    have := Nat.mul_le_mul (hβ.trans h_le_add) hA
    have := Nat.mul_le_mul h_rat_in_o hB
    omega
  · refine ⟨?_, ?_, ((dvd_mul_right D _).mul_right _).mul_right _, ?_⟩
    · rintro _ ⟨l, rfl⟩
      exact (hrel t l).trans (h_nu_prop l)
    · simp only [map_mul]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero h_diff_det ?_) ?_) ?_
      · change aeval t (∏ l, rename Subtype.val (ν l).leadingCoeff) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [aeval_rename]; exact h_fourth_4 l
      · change aeval t (∏ l, eval_multivar_poly_at_point (fun i : T => X i.1) (X l.1)
          (Polynomial.derivative (ν l))) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by
          rw [aeval_commutes]; simpa only [aeval_X] using h_chosen_measure l
      · rw [map_prod]
        refine Finset.prod_ne_zero_iff.2 fun q _ => ?_
        change aeval t (eval_multivar_poly_at_point _ q.1 (χ' q)) ≠ 0
        rw [aeval_commutes, hSt q.1 (Finset.mem_filter.1 q.2).2]
        simp only [aeval_X]
        rw [eval_multivar_poly_at_point, Polynomial.eval₂_at_zero]
        exact hex q
    · intro R _ _ x hx hE q hq
      let q' : Q := ⟨q, h_q_lt_two_pow q hq⟩
      rw [map_mul, map_prod] at hE
      have hf := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hE) q' (Finset.mem_univ _)
      have hz := h_last_cond_3 q' R (fun i : T => x i) (fun l => x l) (aeval x q)
        (fun l => (hrel x l).symm.trans (hx _ ⟨l, rfl⟩)) (by
          simp only [eval_multivar_poly_at_point, AlgHom.toRingHom_eq_coe, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C, RingHom.coe_coe, aeval_rename, hsplit]
          exact sub_self _)
      rw [h_apply_25 q', X_pow_mul_x] at hz
      rw [aeval_commutes] at hf
      simp only [aeval_X] at hf
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hz).resolve_right hf)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
