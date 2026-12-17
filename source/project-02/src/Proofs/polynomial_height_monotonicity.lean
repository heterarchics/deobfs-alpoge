module
public import Proofs.multivar_poly_vanishing
import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem aeval_option_decompose_ball_containment_transcendence {μ R : Type} [CommRing R] (x : Option μ → R)
    (q : MvPolynomial (Option μ) ℤ) :
    aeval x q = eval_multivar_poly_at_point (x ∘ some) (x none) (optionEquivLeft ℤ μ q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_multivar_poly_at_point, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, eval_multivar_poly_at_point, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, eval_multivar_poly_at_point, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_option_equiv_commutes {μ R K : Type} [CommRing R] [CommRing K] (π : R →+* K)
    (x : Option μ → R) (q : MvPolynomial (Option μ) ℤ) :
    π (aeval x q) =
      ((optionEquivLeft ℤ μ q).map (π.comp (aeval (x ∘ some)).toRingHom)).eval (π (x none)) := by
  rw [aeval_option_decompose_ball_containment_transcendence, eval_multivar_poly_at_point, Polynomial.hom_eval₂, Polynomial.eval_map]

private theorem polynomial_aeval_expansion {τ R : Type} [CommRing R] (w : τ → R) (x : R)
    (ν : Polynomial (MvPolynomial τ ℤ)) :
    eval_multivar_poly_at_point w x ν = ∑ k ∈ Finset.range (ν.natDegree + 1), aeval w (ν.coeff k) * x ^ k :=
  Polynomial.eval₂_eq_sum_range _ _

private theorem nonvanishing_implies_nonzero_coeff {τ R : Type} [CommRing R] {w : τ → R} {x : R}
    {ν : Polynomial (MvPolynomial τ ℤ)} (h : eval_multivar_poly_at_point w x ν ≠ 0) :
    ∃ k, aeval w (ν.coeff k) ≠ 0 := by
  by_contra! h'
  exact h (by simp [polynomial_aeval_expansion, h'])

open Polynomial in
private theorem alg_closed_common_root {K : Type} [Field K] [IsAlgClosed K] {ν P q r c : K[X]}
    (hν : ν ≠ 0) (hr : r ≠ 0) (total_coeff_degree : r.natDegree < ν.natDegree)
    (h : c * P ^ ν.natDegree = q * ν + r) : ∃ a, ν.eval a = 0 ∧ P.eval a ≠ 0 := by
  classical
  by_contra! cubic_diophantine_bound_for_helper_fn
  have hdvd : ν ∣ P ^ ν.natDegree := by
    rcases eq_or_ne P 0 with hP | hP
    · rw [hP, zero_pow (by omega)]
      exact dvd_zero _
    conv_lhs =>
      rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := ν) IsAlgClosed.card_roots_eq_natDegree]
    rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hν).isUnit).mul_left_dvd,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero _ hP), roots_pow, Multiset.le_iff_count]
    intro a
    rcases Nat.eq_zero_or_pos (ν.roots.count a) with h0 | hpos
    · simp [h0]
    have bounded_integral_power_and_root : P.eval a = 0 := cubic_diophantine_bound_for_helper_fn a (Multiset.count_pos.mp hpos |> (mem_roots hν).mp)
    have : 1 ≤ P.roots.count a := Multiset.count_pos.mpr ((mem_roots hP).mpr bounded_integral_power_and_root)
    calc ν.roots.count a ≤ ν.roots.card := Multiset.count_le_card _ _
      _ = ν.natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ ≤ (ν.natDegree • P.roots).count a := by rw [Multiset.count_nsmul]; nlinarith
  have h_extra_89 : ν ∣ r := by
    rw [show r = c * P ^ ν.natDegree - q * ν by rw [h]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd c) (dvd_mul_left ν q)
  exact hr (eq_zero_of_dvd_of_natDegree_lt h_extra_89 total_coeff_degree)

section approximation_condition_weighted_triple_approximation
variable {σ : Type}

private theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem poly_height_le_mono {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h (hq.2 k)⟩

private theorem zero_polynomial_satisfies_property (g : ℕ) : bounded_height_number_field_structure g (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

private theorem constant_one_genericity (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private theorem valuation_neg_ball_containment_transcendence {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 hP

private theorem valuation_mul_ball_containment_transcendence {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (hQ : bounded_height_number_field_structure g' Q) : bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem height_pow_number_field_approximation_and_witt_vectors {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) (k : ℕ) :
    bounded_height_number_field_structure (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (f : σ → τ) : bounded_height_number_field_structure g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem sum_and_prod {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_structure g (f i)) :
    bounded_height_number_field_structure (g + s.card) (∑ i ∈ s, f i) ∧ bounded_height_number_field_structure (s.card * g) (∏ i ∈ s, f i) :=
  (bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

private theorem g_tightness_option_equiv {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : bounded_height_number_field_structure g R) : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

private theorem implies_ball_containment_transcendence_3 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv g q) : bounded_height_number_field_structure (2 * g + 1) ((optionEquivLeft ℤ σ).symm q) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by simpa using hq)

private theorem poly_height_derivative {g : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (hν : bounded_univariate_poly_of_mv g ν) : bounded_univariate_poly_of_mv (g + g) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := hν.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hc : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
    rw [hc]
    exact valuation_mul_ball_containment_transcendence (hν.2 _) ((bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 _
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hν.1; omega), zero_mul]
    exact zero_polynomial_satisfies_property _

end approximation_condition_weighted_triple_approximation

section witt_vector_valuation_span
variable {μ F : Type} [Field F]

private def liftability_property_ball_containment_transcendence (b : ℕ) (S : Set (MvPolynomial (Option μ) ℤ)) (D : MvPolynomial (Option μ) ℤ)
    (t : Option μ → F) : Prop :=
  ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), set_has_degree_bound b S' ∧ bounded_height_number_field_structure b D' ∧
    common_zeros_of_set S' (t ∘ some) ∧ aeval (t ∘ some) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      [IsAlgClosed K] [CharP K p] (y : μ → WittVector p K), good_point_with_nonzero_eval S' D' y →
        ∃ x, good_point_with_nonzero_eval S D x ∧ x ∘ some = y

private theorem liftability_property_ball_containment_transcendence.mono {b b' : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (h : b ≤ b') :
    liftability_property_ball_containment_transcendence b S D t → liftability_property_ball_containment_transcendence b' S D t := by
  rintro ⟨S', D', hS', hD', h_prod_bound⟩
  exact ⟨S', D', fun q hq => poly_degree_monotone_algebraic_independence_bounding h (hS' q hq), poly_degree_monotone_algebraic_independence_bounding h hD', h_prod_bound⟩

private theorem liftability_sufficient_condition {g : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (hS : set_has_degree_bound g S) (hD : bounded_height_number_field_structure g D)
    (h_diff_det : aeval t D ≠ 0)
    (h_generic : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0) :
    liftability_property_ball_containment_transcendence g S D t := by
  obtain ⟨k₀, hk₀⟩ := nonvanishing_implies_nonzero_coeff (w := t ∘ some) (x := t none)
    (ν := optionEquivLeft ℤ μ D) (by rwa [← aeval_option_decompose_ball_containment_transcendence])
  refine ⟨{c | ∃ q ∈ S, ∃ k, c = (optionEquivLeft ℤ μ q).coeff k},
    (optionEquivLeft ℤ μ D).coeff k₀, ?_, (g_tightness_option_equiv hD).2 k₀, ?_, hk₀, ?_⟩
  · rintro _ ⟨q, hq, k, rfl⟩
    exact (g_tightness_option_equiv (hS q hq)).2 k
  · rintro _ ⟨q, hq, k, rfl⟩
    exact h_generic q hq k
  intro p _ K _ _ _ y ⟨hy0, h_approx_growth⟩
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp (aeval y).toRingHom
  have hP : (optionEquivLeft ℤ μ D).map φ ≠ 0 := fun h0 => h_approx_growth <| by
    have h1 := congrArg (Polynomial.coeff · k₀) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [← WittVector.constantCoeff_apply]
    exact h1
  obtain ⟨a, ha⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card _ hP
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K))
  refine ⟨fun o => o.elim (WittVector.teichmuller p a) y, ⟨fun q hq => ?_, ?_⟩, rfl⟩
  · rw [aeval_option_decompose_ball_containment_transcendence, polynomial_aeval_expansion]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (hy0 _ ⟨q, hq, k, rfl⟩) _
  · rw [← WittVector.constantCoeff_apply, aeval_option_equiv_commutes]
    convert ha using 2 <;> rfl

end witt_vector_valuation_span

private theorem hilbert_nullstellensatz_step {μ F : Type} [Field F] {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (h_intro_67 : resultant_elimination G) {g : ℕ} {t : Option μ → F} {ν : Polynomial (MvPolynomial μ ℤ)}
    (hν : bounded_univariate_poly_of_mv (G g) ν) (total_coeff_degree : 0 < ν.natDegree) (hlc : aeval (t ∘ some) ν.leadingCoeff ≠ 0)
    {f : MvPolynomial (Option μ) ℤ} (hf : bounded_height_number_field_structure g f) (hft : aeval t f = 0) :
    ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), bounded_height_number_field_structure (G^[5] g) E ∧
      set_has_degree_bound (G^[2] g) L ∧ common_zeros_of_set L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), common_zeros_of_set L (x ∘ some) →
        eval_multivar_poly_at_point (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := by
  classical
  obtain ⟨hlt, -, -, hmono, reduce_polynomial_identity_to_S, -⟩ := growth_hierarchy_axioms_holds G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  set e : Option μ → Unit ⊕ μ := fun o => o.elim (Sum.inl ()) Sum.inr
  set h : Polynomial (MvPolynomial (Unit ⊕ μ) ℤ) := Polynomial.X - Polynomial.C (rename e f)
  have hh : bounded_univariate_poly_of_mv (G g) h := by
    refine ⟨(Polynomial.natDegree_X_sub_C_le _).trans (by have := hlt g; omega), fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa [h] using valuation_neg_ball_containment_transcendence (height_rename_injective_number_field_approximation_and_witt_vectors (poly_degree_monotone_algebraic_independence_bounding (hlt g).le hf) e)
    · simpa [h] using constant_one_genericity (G g)
    · simpa [h, Polynomial.coeff_X, Polynomial.coeff_C] using zero_polynomial_satisfies_property (G g)
  obtain ⟨χ, n, hχ, leading_coeff_eq_2, bounded_integral_power_and_root⟩ := h_intro_67 μ Unit (G g) (fun _ => ν) h
    (by simp only [Fintype.card_unit]; have := hlt g; omega) (fun _ => ⟨hν, total_coeff_degree⟩) hh
    (Polynomial.monic_X_sub_C _)
  have hex : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 := ⟨χ.natDegree, by simp [leading_coeff_eq_2, hlc]⟩
  obtain ⟨r, hr, ideal_restriction_norm_bound⟩ : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 ∧
      ∀ k < r, aeval (t ∘ some) (χ.coeff k) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have h_r_bound : r ≤ χ.natDegree :=
    Polynomial.le_natDegree_of_ne_zero fun h0 => hr (by rw [h0, map_zero])
  obtain ⟨m, hm⟩ : ∃ m, χ.natDegree + 1 = r + m := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  set E := ∑ k ∈ Finset.range m, rename some (χ.coeff (r + k)) * f ^ k
  have h_intro_90 : ∀ (R : Type) [CommRing R] (x : Option μ → R), aeval x E =
      ∑ k ∈ Finset.range m, aeval (x ∘ some) (χ.coeff (r + k)) * aeval x f ^ k := by
    intro R _ x
    simp [E, aeval_rename]
  refine ⟨E, χ.coeff '' Set.Iio r, ?_, fun _ ⟨k, _, hk⟩ => hk ▸ hχ.2 k,
    fun _ ⟨k, hk, hk'⟩ => hk' ▸ ideal_restriction_norm_bound k hk, ?_, ?_⟩
  · have chi_differentiable_at : χ.natDegree ≤ G^[2] g := hχ.1
    have log_height_bound : ∀ k ∈ Finset.range m,
        bounded_height_number_field_structure (G^[4] g) (rename some (χ.coeff (r + k)) * f ^ k) := by
      intro k hk
      have hk' : k ≤ G^[2] g := by have := Finset.mem_range.mp hk; omega
      refine poly_degree_monotone_algebraic_independence_bounding ?_ (valuation_mul_ball_containment_transcendence (height_rename_injective_number_field_approximation_and_witt_vectors (hχ.2 _) some) (height_pow_number_field_approximation_and_witt_vectors hf k))
      exact (reduce_polynomial_identity_to_S 3 g _ _ (hle 2 3 (by omega)) (reduce_polynomial_identity_to_S 2 g k g hk' (hle 0 2 (by omega))).2.1).1
    refine poly_degree_monotone_algebraic_independence_bounding ?_ (sum_and_prod _ _ log_height_bound).1
    have h23 : G^[2] g < G^[3] g := by
      rw [Function.iterate_succ_apply' G 2]
      exact hlt _
    have im_lower_bound_relaxation := hle 3 4 (by omega)
    exact (reduce_polynomial_identity_to_S 4 g _ _ le_rfl (by rw [Finset.card_range]; omega)).1
  · rw [h_intro_90]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simpa [hft] using hr
  · intro R _ _ x hL h_nonneg_7 hE
    have hx : Sum.elim (fun _ : Unit => x none) (x ∘ some) ∘ e = x :=
      funext fun o => by cases o <;> rfl
    have h0 := bounded_integral_power_and_root R (x ∘ some) (fun _ => x none) (aeval x f) (fun _ => h_nonneg_7)
      (by simp [eval_multivar_poly_at_point, h, aeval_rename, hx])
    have hsplit : eval_multivar_poly_at_point (x ∘ some) (aeval x f) χ = ∑ k ∈ Finset.range r,
        aeval (x ∘ some) (χ.coeff k) * aeval x f ^ k + aeval x f ^ r * aeval x E := by
      rw [polynomial_aeval_expansion, hm, Finset.sum_range_add, h_intro_90, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
    rw [hsplit, Finset.sum_eq_zero fun k hk => by
      rw [hL _ ⟨k, Finset.mem_range.mp hk, rfl⟩, zero_mul], zero_add] at h0
    by_contra kernel_nonzero
    exact mul_ne_zero (pow_ne_zero _ kernel_nonzero) hE h0

theorem lift_preserves_option_transfer_ball_containment_transcendence_3 : shifted_valuation_coefficients := by
  intro h_bound_92 G G' h_inj_result h_product_bound_6 h_intro_67 h_valuation_norm_2 h_extra_55 μ _ F _ _ g S D t hcard hS hD house_zero_eq_zero_house_function_and_theta_polynomials h_diff_det
  obtain ⟨hG, hG'⟩ := h_inj_result
  obtain ⟨hlt, -, -, hmono, reduce_polynomial_identity_to_S, -⟩ := growth_hierarchy_axioms_holds G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  have hsucc : ∀ i, G^[i] g < G^[i + 1] g := fun i => by
    rw [Function.iterate_succ_apply']
    exact hlt _
  suffices hP : liftability_property_ball_containment_transcendence (G^[99] g) S D t from hP.mono (hG' g)
  by_cases h_generic : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0
  · exact (liftability_sufficient_condition hS hD h_diff_det h_generic).mono (hle 0 99 (by omega))
  push Not at h_generic
  obtain ⟨q, hq, k, hk⟩ := h_generic
  obtain ⟨ν, hν, total_coeff_degree, hlc, h_nu_pos, h_valuation_prop_3⟩ := h_valuation_norm_2 μ F g (t ∘ some) (t none)
    ⟨optionEquivLeft ℤ μ q, g_tightness_option_equiv (hS q hq), ⟨k, hk⟩,
      by rw [← aeval_option_decompose_ball_containment_transcendence]; exact house_zero_eq_zero_house_function_and_theta_polynomials q hq⟩
  have h_radius_bound_4 : ∀ f, ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), f ∈ S →
      bounded_height_number_field_structure (G^[5] g) E ∧ set_has_degree_bound (G^[2] g) L ∧ common_zeros_of_set L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), common_zeros_of_set L (x ∘ some) →
        eval_multivar_poly_at_point (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := fun f => by
    by_cases hf : f ∈ S
    · obtain ⟨E, L, hE⟩ := hilbert_nullstellensatz_step hG h_intro_67 hν total_coeff_degree hlc (hS f hf) (house_zero_eq_zero_house_function_and_theta_polynomials f hf)
      exact ⟨E, L, fun _ => hE⟩
    · exact ⟨0, ∅, fun h => (hf h).elim⟩
  choose E L h_etale_field using h_radius_bound_4
  classical
  obtain ⟨s, hscard, aeval_membership_2⟩ := h_extra_55 (Option μ) g (by omega)
  set s' := s.filter (· ∈ S)
  set valuation_ratio_condition_valuation_dependent_determinant := D * (optionEquivLeft ℤ μ).symm (Polynomial.derivative ν) * ∏ f ∈ s', E f
  have h_sigma_eval_sub : bounded_height_number_field_structure (G^[8] g) valuation_ratio_condition_valuation_dependent_determinant := by
    have H_product_rule := (sum_and_prod s' E fun f hf => (h_etale_field f (Finset.mem_filter.mp hf).2).1).2
    refine poly_degree_monotone_algebraic_independence_bounding ?_ (valuation_mul_ball_containment_transcendence (valuation_mul_ball_containment_transcendence hD
      (implies_ball_containment_transcendence_3 (poly_height_derivative hν))) H_product_rule)
    have h2 : G g + G g ≤ G^[2] g := (reduce_polynomial_identity_to_S 1 g (G g) (G g) le_rfl le_rfl).1
    have h3 : G g + G g + (G g + G g) ≤ G^[3] g := (reduce_polynomial_identity_to_S 2 g _ _ h2 h2).1
    have im_lower_bound_relaxation : G^[3] g < G^[4] g := hsucc 3
    have h_antidiag_card_bound : s'.card ≤ G^[5] g :=
      (Finset.card_filter_le _ _).trans (hscard.trans (hle 1 5 (by omega)))
    have reduction_coordinate_height_dichotomy : s'.card * G^[5] g ≤ G^[6] g := (reduce_polynomial_identity_to_S 5 g _ _ h_antidiag_card_bound le_rfl).2.1
    have h7 : g + (2 * (G g + G g) + 1) ≤ G^[7] g :=
      (reduce_polynomial_identity_to_S 6 g g _ (hle 0 6 (by omega)) (by have := hle 4 6 (by omega); omega)).1
    exact (reduce_polynomial_identity_to_S 7 g _ _ h7 (reduction_coordinate_height_dichotomy.trans (hle 6 7 (by omega)))).1
  obtain ⟨qq, rem, gauss_valuation_on_polynomials, h_log_height_bound_17, lin_diff_eq⟩ :=
    h_product_bound_6 μ (G^[9] g) ν (optionEquivLeft ℤ μ (valuation_ratio_condition_valuation_dependent_determinant ^ ν.natDegree))
    (poly_height_le_mono (hle 1 9 (by omega)) hν)
    (g_tightness_option_equiv (poly_degree_monotone_algebraic_independence_bounding
      (reduce_polynomial_identity_to_S 8 g _ _ (hν.1.trans (hle 1 8 (by omega))) le_rfl).2.1 (height_pow_number_field_approximation_and_witt_vectors h_sigma_eval_sub _))) total_coeff_degree
  have h_aeval_ne_zero_16 : aeval t valuation_ratio_condition_valuation_dependent_determinant ≠ 0 := by
    simp only [valuation_ratio_condition_valuation_dependent_determinant, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero h_diff_det ?_)
      (Finset.prod_ne_zero_iff.mpr fun f hf => (h_etale_field f (Finset.mem_filter.mp hf).2).2.2.2.1)
    rw [aeval_option_decompose_ball_containment_transcendence, AlgEquiv.apply_symm_apply]
    exact h_valuation_prop_3
  have h_eval_ne_zero : eval_multivar_poly_at_point (t ∘ some) (t none) rem ≠ 0 := by
    have h1 := congrArg (eval_multivar_poly_at_point (t ∘ some) (t none)) gauss_valuation_on_polynomials
    have h2 := (aeval_option_decompose_ball_containment_transcendence t (valuation_ratio_condition_valuation_dependent_determinant ^ ν.natDegree)).symm
    simp only [eval_multivar_poly_at_point, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C] at h1 h2 h_nu_pos
    rw [h_nu_pos, mul_zero, zero_add, h2] at h1
    rw [eval_multivar_poly_at_point, ← h1]
    exact mul_ne_zero (pow_ne_zero _ hlc) (by rw [map_pow]; exact pow_ne_zero _ h_aeval_ne_zero_16)
  obtain ⟨j, hj⟩ := nonvanishing_implies_nonzero_coeff h_eval_ne_zero
  refine ⟨{c | ∃ f ∈ S, c ∈ L f}, ν.leadingCoeff * rem.coeff j, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, hc⟩
    exact poly_degree_monotone_algebraic_independence_bounding (hle 2 99 (by omega)) ((h_etale_field f hf).2.1 _ hc)
  · refine poly_degree_monotone_algebraic_independence_bounding ?_ (valuation_mul_ball_containment_transcendence (hν.2 _) (lin_diff_eq.2 j))
    have eval_sum_result_2 : G (G^[9] g) = G^[10] g := (Function.iterate_succ_apply' G 9 g).symm
    rw [eval_sum_result_2]
    exact ((reduce_polynomial_identity_to_S 10 g _ _ (hle 1 10 (by omega)) le_rfl).1).trans (hle 11 99 (by omega))
  · rintro _ ⟨f, hf, hc⟩
    exact (h_etale_field f hf).2.2.1 _ hc
  · rw [map_mul]
    exact mul_ne_zero hlc hj
  intro p _ K _ _ _ y ⟨hy0, h_approx_growth⟩
  set ψ : MvPolynomial μ ℤ →+* WittVector p K := (aeval y).toRingHom
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp ψ
  have hφ : φ ν.leadingCoeff * φ (rem.coeff j) ≠ 0 := by
    rw [← map_mul, RingHom.comp_apply, WittVector.constantCoeff_apply]
    exact h_approx_growth
  have h_leading_coeff_one := left_ne_zero_of_mul hφ
  have h_nat_degree_map : (ν.map φ).natDegree = ν.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ h_leading_coeff_one
  have is_unit_preserved_under_ring_map := congrArg (Polynomial.map φ) gauss_valuation_on_polynomials
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    map_pow] at is_unit_preserved_under_ring_map
  rw [← h_nat_degree_map] at is_unit_preserved_under_ring_map
  obtain ⟨a, ha0, h_in_annihilator⟩ := alg_closed_common_root
    (fun h0 => by rw [h0, Polynomial.natDegree_zero] at h_nat_degree_map; omega)
    (fun h0 => right_ne_zero_of_mul hφ (by simpa using congrArg (Polynomial.coeff · j) h0))
    ((Polynomial.natDegree_map_le).trans_lt (h_nat_degree_map ▸ h_log_height_bound_17)) is_unit_preserved_under_ring_map
  simp only [valuation_ratio_condition_valuation_dependent_determinant, map_mul, map_prod, AlgEquiv.apply_symm_apply, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at h_in_annihilator
  obtain ⟨⟨h_a_le_d, term_ipbjye⟩, h_root_set⟩ := h_in_annihilator
  have h_leading_coeff_ne_2 : ψ ν.leadingCoeff ≠ 0 := fun h0 => h_leading_coeff_one (by rw [RingHom.comp_apply, h0, map_zero])
  obtain ⟨z, hz, hza⟩ := h_bound_92 p K (ν.map ψ) a
    (by rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ h_leading_coeff_ne_2,
      ← WittVector.constantCoeff_apply]; exact h_leading_coeff_one)
    (by rw [Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at ha0)
    (by rw [Polynomial.derivative_map, Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at term_ipbjye)
  have h_cubic_bound_9 : WittVector.constantCoeff z = a := by rw [WittVector.constantCoeff_apply, hza]
  have h_sum_height_bound : eval_multivar_poly_at_point y z ν = 0 := by rw [← hz, Polynomial.eval_map]; rfl
  refine ⟨fun o => o.elim z y, ⟨fun f hf => ?_, ?_⟩, rfl⟩
  · have bilinear_form_sub_left : f ∈ s' := Finset.mem_filter.mpr ⟨aeval_membership_2 f (hS f hf), hf⟩
    refine (h_etale_field f hf).2.2.2.2 (WittVector p K) _ (fun c hc => hy0 c ⟨f, hf, hc⟩) h_sum_height_bound
      fun h0 => h_root_set f bilinear_form_sub_left ?_
    have h1 := aeval_option_equiv_commutes WittVector.constantCoeff (fun o => o.elim z y) (E f)
    rw [h0, map_zero] at h1
    exact h_cubic_bound_9 ▸ h1.symm
  · rw [← WittVector.constantCoeff_apply, aeval_option_equiv_commutes]
    exact h_cubic_bound_9 ▸ h_a_le_d

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
