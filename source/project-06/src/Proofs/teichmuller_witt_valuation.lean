module
public import Proofs.weighted_degree_ideal

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework.height_bound_implications.Core (witt_vector_truncation_agreement_core_diophantine_approximation)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

namespace weighted_degree_ideal

lemma scalar_mul_distributes_over_polynomial_map (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : S) (d : μ → S) :
    coeff_polynomial m (fun a => c * d a) = C c * coeff_polynomial m d := by
  simp only [coeff_polynomial, map_mul, Finset.mul_sum, mul_assoc]

def teichmuller_polynomial {p : ℕ} [Fact p.Prime] {ι : Type} {Ω : Type} [CommRing Ω] (u v : WittVector p Ω) (M :
    ℕ) (e : ℤ)
    (l : ι) : MvPolynomial (Option ι) (WittVector p Ω) :=
  X none ^ e.toNat * X (some l) *
    (C v * ∑ i ∈ Finset.range (M + 1), (-(C v * (X none - C u))) ^ i) ^ (-e).toNat

lemma coeff_zero_eval_power_series {p : ℕ} [Fact p.Prime] {σ Ω : Type} [CommRing Ω]
    (weighted_assignment_eval : σ → WittVector p Ω) (P : MvPolynomial σ (WittVector p Ω)) :
    (eval weighted_assignment_eval P).coeff 0 = eval (fun o => (weighted_assignment_eval o).coeff 0) (MvPolynomial.map WittVector.constantCoeff
        P) := by
  rw [eval_map, ← WittVector.constantCoeff_apply, MvPolynomial.eval, coe_eval₂Hom, hom_eval₂]
  rfl

lemma geometric_series_eval_one {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o : σ) (b : σ → Ω)
    (hb : b o = u₀) :
    eval b (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 1 := by
  simp only [map_sum, map_pow, map_neg, map_mul, map_sub, eval_C, eval_X, hb, sub_self, mul_zero,
    neg_zero]
  rw [Finset.sum_eq_single 0 (fun i _ hi => zero_pow hi) (by simp)]
  simp

lemma geometric_series_derivative_neg_v {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ)
    (hM : 1 ≤ M) (o : σ) (b : σ → Ω) (hb : b o = u₀) :
    eval b (pderiv o (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i)) = -v₀ := by
  classical
  simp only [map_sum, Derivation.leibniz_pow, map_neg, Derivation.leibniz, pderiv_C, map_sub,
      pderiv_X,
    Pi.single_eq_same, add_zero, sub_zero, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast,
    eval_C, eval_X, hb, sub_self, mul_zero, neg_zero, map_pow, mul_one]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · interval_cases i; simp
    · rw [zero_pow (by omega)]; simp
  · intro h; simp at h; omega

lemma geometric_series_derivative_other_zero {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o o' : σ)
    (h : o' ≠ o) :
    pderiv o' (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 0 := by
  classical
  simp [map_sum, h.symm]

lemma main_construction_lift (hL : wit_jacobian_composition) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : tree_truncation_data p ι Ω) (u v : WittVector p Ω)
    (y : Option ι → μ → Ω) (M : ℕ) (huv : u * v = 1)
    (hM : 1 ≤ M) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    diophantine_height_bounds p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0))
      (fun l => eval₂ (WittVector.map C) (fun o : Option ι => o.elim (witt_lift_plus_teichmuller m u (y none))
        fun l => witt_lift_plus_teichmuller m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (teichmuller_polynomial u v M (e l) l))
            ∧
    ∀ l, constantCoeff ((eval₂ (WittVector.map C) (fun o : Option ι => o.elim (witt_lift_plus_teichmuller m u (y none))
        fun l => witt_lift_plus_teichmuller m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (teichmuller_polynomial u v M (e l)
            l)).coeff 0) =
      (x l).coeff 0 := by
  have := Fintype.ofFinite ι
  classical
  set weighted_assignment_eval : Option ι → WittVector p Ω := fun o => o.elim u u' with hxb
  set six_condition_conjunction_structure : Option ι → μ → Ω := fun o a => o.elim (y none a) fun l => (u' l).coeff 0 * y (some l) a
      with h_det_product_inverse
  set witt_lift_map : Option ι → WittVector p (computable_with_exp_bound Ω fun _ : μ => m + 1) := fun o => o.elim (witt_lift_plus_teichmuller m u (y
      none))
    fun l => witt_lift_plus_teichmuller m (u' l) fun a => (u' l).coeff 0 * y (some l) a with h_x_exists_2
  obtain ⟨h1, h2⟩ := hL p m Ω (Option ι) μ weighted_assignment_eval six_condition_conjunction_structure
  have h_coeff_eq_8 : diophantine_height_bounds p m weighted_assignment_eval six_condition_conjunction_structure witt_lift_map := by
    convert h1 using 1
    funext o
    rcases o with _ | l <;> rfl
  have hL2 := h2 witt_lift_map h_coeff_eq_8 ι fun l => teichmuller_polynomial u v M (e l) l
  have hu0 : u.coeff 0 * v.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) huv
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have hxe : ∀ l, eval weighted_assignment_eval (teichmuller_polynomial u v M (e l) l) = x l := by
    intro l
    have h3 : eval weighted_assignment_eval (teichmuller_polynomial u v M (e l) l) = u ^ (e l).toNat * u' l * v ^ (-e l).toNat := by
      simp only [teichmuller_polynomial, map_mul, map_pow, eval_X, eval_C]
      rw [geometric_series_eval_one u v M none weighted_assignment_eval rfl, mul_one]
      rfl
    rw [h3]
    calc u ^ (e l).toNat * u' l * v ^ (-e l).toNat
        = (x l * u ^ (-e l).toNat) * v ^ (-e l).toNat := by rw [hxu l]
      _ = x l * (u * v) ^ (-e l).toNat := by ring
      _ = x l := by rw [huv, one_pow, mul_one]
  set index_three : Option ι → Ω := fun o => (weighted_assignment_eval o).coeff 0 with corollary_Q
  set ackermann_13 : ι → MvPolynomial (Option ι) Ω := fun l =>
    X none ^ (e l).toNat * X (some l) * (C (v.coeff 0) * ∑ i ∈ Finset.range (M + 1),
      (-(C (v.coeff 0) * (X none - C (u.coeff 0)))) ^ i) ^ (-e l).toNat with hF0
  have lift_zmod_deriv_eq_map : ∀ l, MvPolynomial.map WittVector.constantCoeff (teichmuller_polynomial u v M (e l) l) = ackermann_13 l := by
    intro l
    simp [teichmuller_polynomial, hF0, map_sum, WittVector.constantCoeff_apply]
  have hx0 : ∀ l, (x l).coeff 0 = u.coeff 0 ^ (e l).toNat * (u' l).coeff 0 * v.coeff 0 ^ (-e
      l).toNat := by
    intro l
    rw [← hxe l, coeff_zero_eval_power_series, lift_zmod_deriv_eq_map, hF0]
    simp only [map_mul, map_pow, eval_X, eval_C]
    rw [geometric_series_eval_one (u.coeff 0) (v.coeff 0) M none (fun o => (weighted_assignment_eval o).coeff 0) rfl, mul_one]
    rfl
  refine ⟨?_, fun l => ?_⟩
  · have left_kernel_of_one_minus_eps : (fun i k => ∑ o, (eval weighted_assignment_eval (pderiv o (teichmuller_polynomial u v M (e i) i))).coeff 0 * six_condition_conjunction_structure o k) =
        fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0) := by
      funext l a
      simp only [coeff_zero_eval_power_series, ← pderiv_map, lift_zmod_deriv_eq_map]
      rw [Fintype.sum_option, Finset.sum_eq_single l]
      · have hs := geometric_series_eval_one (u.coeff 0) (v.coeff 0) M none (fun o => (weighted_assignment_eval o).coeff 0) rfl
        have hd := geometric_series_derivative_neg_v (u.coeff 0) (v.coeff 0) M hM none (fun o => (weighted_assignment_eval o).coeff
            0) rfl
        have hz := geometric_series_derivative_other_zero (u.coeff 0) (v.coeff 0) M none (some l) (by simp)
        simp only [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C, hz,
            map_add, map_mul,
          map_pow, smul_eq_mul, nsmul_eq_mul, eval_X, eval_C, map_natCast, hs, hd, smul_zero,
              mul_zero,
          add_zero, zero_add, mul_one]
        simp only [Pi.single_apply, ite_true, reduceCtorEq, ite_false, mul_zero, add_zero, zero_add,
          mul_one, h_det_product_inverse, hxb, Option.elim, hx0, map_one, map_zero]
        have hu : u.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hu0
        have boolean_component_weight : v.coeff 0 = (u.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right hu0
        rw [boolean_component_weight]
        rcases le_or_gt 0 (e l) with he | he
        · have h1 : (-e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = n := ⟨(e l).toNat, (Int.toNat_of_nonneg he).symm⟩
          rw [h1, hn, Int.toNat_natCast]
          rcases n with _ | n
          · simp
          · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_one, Nat.add_sub_cancel,
              Int.cast_natCast]
            field_simp
            ring
        · have h1 : (e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = -n := ⟨(-e l).toNat, by omega⟩
          rw [h1, hn, neg_neg, Int.toNat_natCast]
          rcases n with _ | n
          · simp at hn; omega
          · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, Nat.add_sub_cancel,
              Int.cast_neg, Int.cast_natCast]
            have hinv := mul_inv_cancel₀ hu
            field_simp
            push_cast
            linear_combination ((u' l).coeff 0 * ((n : Ω) + 1) * (u.coeff 0)⁻¹ ^ n * y none a) *
                hinv
      · intro l' _ hl'
        have hz := geometric_series_derivative_other_zero (u.coeff 0) (v.coeff 0) M none (some l') (by simp)
        simp [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hz, hl'.symm]
      · simp
    have hxf : (fun i => eval weighted_assignment_eval (teichmuller_polynomial u v M (e i) i)) = x := funext hxe
    rw [hxf, left_kernel_of_one_minus_eps] at hL2
    exact hL2
  · have : ∀ P : MvPolynomial (Option ι) (WittVector p Ω), MvPolynomial.constantCoeff
      (WittVector.constantCoeff
        (eval₂ (WittVector.map C) witt_lift_map P)) = eval index_three (MvPolynomial.map WittVector.constantCoeff P)
            := by
      intro P
      rw [eval_map]
      change (MvPolynomial.constantCoeff.comp WittVector.constantCoeff) (eval₂ _ witt_lift_map P) = _
      rw [hom_eval₂]
      have hb : ∀ o, MvPolynomial.constantCoeff (WittVector.constantCoeff (witt_lift_map o)) = index_three o := by
        intro o
        rcases o with _ | l
        · simp [h_x_exists_2, WittVector.constantCoeff_apply, witt_vector_ghost_coeff_zero, coeff_polynomial_const_coeff_zero,
            corollary_Q, hxb]
        · simp [h_x_exists_2, WittVector.constantCoeff_apply, witt_vector_ghost_coeff_zero, coeff_polynomial_const_coeff_zero,
            corollary_Q, hxb]
      congr 1
      · ext c
        simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
      · funext o; exact hb o
    rw [← hxe l, coeff_zero_eval_power_series, lift_zmod_deriv_eq_map, ← WittVector.constantCoeff_apply, this, lift_zmod_deriv_eq_map]

def valuation_ideal_filter (p : ℕ) (m : ℕ) (μ Ω : Type) [CommRing Ω] :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound Ω fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ a ∈ P.support, γ ≤ (weighted_degree_weighted_degree_ideal p m a : ℤ)}
      zero_mem' := by simp
      add_mem' := by
        classical
        intro P P' hP hP' a ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP a h
        · exact hP' a h
      neg_mem' := by
        intro P hP a ha
        rw [support_neg] at ha
        exact hP a ha }
  one := by
    classical
    intro a ha
    have : a = 0 := by
      by_contra h'
      apply mem_support_iff.mp ha
      rw [coeff_one, ite_eq_right (Ne.symm h')]
    subst this
    simp [weighted_degree_weighted_degree_ideal]
  mul := by
    classical
    intro x y P P' hP hP' a ha
    obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
    have h3 : weighted_degree_weighted_degree_ideal p m (c₁ + c₂) = weighted_degree_weighted_degree_ideal p m c₁ + weighted_degree_weighted_degree_ideal p m c₂ := by
      unfold weighted_degree_weighted_degree_ideal; rw [map_add]
    rw [h3]
    push_cast
    exact add_le_add (hP c₁ h₁) (hP' c₂ h₂)

lemma constant_in_valuation_zero_weighted_degree_ideal {p : ℕ} {m : ℕ} {μ Ω : Type} [CommRing Ω] (r : Ω) :
    C r ∈ (valuation_ideal_filter p m μ Ω).F 0 := by
  classical
  intro a ha
  have : a = 0 := by
    by_contra h'
    apply mem_support_iff.mp ha
    rw [coeff_C, ite_eq_right (Ne.symm h')]
  subst this
  simp [weighted_degree_weighted_degree_ideal]

lemma power_coefficient_in_ideal {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (w n : ℕ)
    (hn : w < n) {z : WittVector p (computable_with_exp_bound Ω fun _ : μ => m + 1)} (hz : valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p m μ Ω) 1 m
        z) :
    ∀ j < m + 1, (z ^ n).coeff j ∈ mixed_weight_ideal p m μ Ω w := by
  intro j hj
  have h := hz.pow n j (Nat.lt_succ_iff.mp hj)
  rw [mem_weighted_degree_ideal_iff]
  intro a ha
  have h1 := h a ha
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Nat.Prime.pos Fact.out))
  have h3 : (n : ℤ) * 1 * (p : ℤ) ^ j ≥ (n : ℤ) := by nlinarith
  have : (n : ℤ) ≤ (weighted_degree_weighted_degree_ideal p m a : ℤ) := le_trans h3 h1
  omega

lemma teichmuller_minus_map_in_ideal {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [Fintype μ] [CommRing Ω]
    (a : WittVector p Ω) (c : μ → Ω) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p m μ Ω) 1 m (witt_lift_plus_teichmuller m a c - WittVector.map C a) := by
  classical
  rw [witt_lift_plus_teichmuller, add_sub_cancel_left]
  have hC : ∀ r : Ω, C r ∈ (valuation_ideal_filter p m μ Ω).F 0 := constant_in_valuation_zero_weighted_degree_ideal
  have huni : ∀ k : μ, valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p m μ Ω) 1 m (teichm_ller_lift p (fun _ : μ => m + 1) Ω k) := by
    intro k j hj a ha
    simp only [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)] at ha
    have main_implication_one_holds_number_theoretic_transfer : a ∈ ({Finsupp.single _ 1} : Finset _) := support_monomial_subset ha
    rw [Finset.mem_singleton] at main_implication_one_holds_number_theoretic_transfer
    subst main_implication_one_holds_number_theoretic_transfer
    unfold weighted_degree_weighted_degree_ideal weight_power_map
    erw [Finsupp.weight_single]
    simp only [one_mul, smul_eq_mul]
    push_cast
    have : (1 : ℤ) ≤ ((m + 1 - j : ℕ) : ℤ) := by omega
    nlinarith [pow_pos (show (0 : ℤ) < p by exact_mod_cast (Nat.Prime.pos Fact.out)) j]
  refine Finset.sum_induction _ (valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p m μ Ω) 1 m) (fun _ _ h h' => h.add h') ?_ ?_
  · intro j _ a ha; simp at ha
  · intro k _
    have := (valuation_weight_filtration.coeff_in_filter_scaled.poly_radius_teichmuller (m := m) (p := p) (hC (c k))).mul (huni k)
    simpa using this

lemma ghost_component_map_witt_vector {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (v : WittVector p Ω) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p m μ Ω) 0 m (WittVector.map (C : Ω →+* computable_with_exp_bound Ω fun _ : μ => m + 1) v) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact constant_in_valuation_zero_weighted_degree_ideal _

lemma congruence_mod_ideal_weighted_degree_ideal {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Fintype μ] [Field Ω]
    (e : ι → ℤ) (u' : tree_truncation_data p ι Ω) (u v : WittVector p Ω) (y : Option ι → μ → Ω) (w : ℕ) (huv : u * v
        = 1)
    (l : ι) :
    witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) (WittVector.map (Ideal.Quotient.mk (mixed_weight_ideal p m μ Ω w))
                                                                    (eval₂ (WittVector.map C) (fun o : Option ι => o.elim (witt_lift_plus_teichmuller m u (y none))
                                                                      fun l => witt_lift_plus_teichmuller m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (teichmuller_polynomial u v (w + 1)
                                                                          (e l) l) *
                                                                      witt_lift_plus_teichmuller m u (y none) ^ (-e l).toNat))
      (WittVector.map (Ideal.Quotient.mk (mixed_weight_ideal p m μ Ω w))
        (witt_lift_plus_teichmuller m u (y none) ^ (e l).toNat * witt_lift_plus_teichmuller m (u' l) fun a => (u' l).coeff 0 * y (some l)
            a)) := by
  set U := witt_lift_plus_teichmuller m u (y none) with hU
  set U' := witt_lift_plus_teichmuller m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hU'
  set z := WittVector.map (C : Ω →+* computable_with_exp_bound Ω fun _ : μ => m + 1) v * (U - WittVector.map C u) with hz
  set mk := Ideal.Quotient.mk (mixed_weight_ideal p m μ Ω w)
  set φ := (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mk) with hφ
  have hzI : valuation_weight_filtration.coeff_in_filter_scaled (valuation_ideal_filter p m μ Ω) 1 m z := by
    have := (ghost_component_map_witt_vector (m := m) (μ := μ) v).mul (teichmuller_minus_map_in_ideal (m := m) u (y none))
    simpa using this
  have norm_nonneg_z : φ ((-z) ^ (w + 2)) = 0 := by
    have h1 : witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) (WittVector.map mk (z ^ (w + 2))) 0 := by
      intro j hj
      rw [WittVector.map_coeff, WittVector.zero_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact power_coefficient_in_ideal w (w + 2) (by omega) hzI j hj
    rw [equiv_iff_truncate_eq, map_zero] at h1
    rw [neg_pow, map_mul, hφ, RingHom.comp_apply, RingHom.comp_apply, h1, mul_zero]
  have hgU : (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) * U = 1 - (-z) ^ (w +
      2) := by
    have h1 : WittVector.map (C : Ω →+* computable_with_exp_bound Ω fun _ : μ => m + 1) v * U = 1 + z := by
      rw [hz, mul_sub, ← map_mul, mul_comm v u, huv, map_one]; ring
    have := mul_neg_geom_sum (-z) (w + 2)
    rw [sub_neg_eq_add] at this
    rw [← this, ← h1]; ring
  have hE : eval₂ (WittVector.map C) (fun o : Option ι => o.elim U fun l => witt_lift_plus_teichmuller m (u' l)
      fun a => (u' l).coeff 0 * y (some l) a) (teichmuller_polynomial u v (w + 1) (e l) l) =
      U ^ (e l).toNat * U' * (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) ^ (-e
          l).toNat := by
    simp [teichmuller_polynomial, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_sum, eval₂_neg, eval₂_sub, hz,
        hU']
  rw [equiv_iff_truncate_eq]
  change φ _ = φ _
  rw [hE, mul_assoc, ← mul_pow, hgU, map_mul, map_pow, map_sub, map_one, norm_nonneg_z, sub_zero, one_pow,
      mul_one]

lemma existence_of_lift_with_congruence (hL : wit_jacobian_composition) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : tree_truncation_data p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (w : ℕ) (hu : u.coeff 0 ≠ 0)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    ∃ x' : tree_truncation_data p ι (computable_with_exp_bound Ω fun _ : μ => m + 1),
      diophantine_height_bounds p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0)) x' ∧
      (∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0) ∧
      ∀ l, witt_vector_truncation_agreement_core_diophantine_approximation (m + 1)
        (WittVector.map (Ideal.Quotient.mk (mixed_weight_ideal p m μ Ω w)) (x' l * witt_lift_plus_teichmuller m u (y none) ^ (-e
            l).toNat))
        (WittVector.map (Ideal.Quotient.mk (mixed_weight_ideal p m μ Ω w))
          (witt_lift_plus_teichmuller m u (y none) ^ (e l).toNat * witt_lift_plus_teichmuller m (u' l) fun a => (u' l).coeff 0 * y (some l)
              a)) := by
  have := Fintype.ofFinite ι
  obtain ⟨v, huv⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero u hu).exists_right_inv
  obtain ⟨h_linear_map_3, h0⟩ := main_construction_lift (m := m) hL e x u' u v y (w + 1) huv (Nat.succ_le_succ
      (Nat.zero_le w)) hxu
  exact ⟨_, h_linear_map_3, h0, fun l => congruence_mod_ideal_weighted_degree_ideal e u' u v y w huv l⟩


end weighted_degree_ideal

end bounded_height_framework.V.four_distinct_indices
