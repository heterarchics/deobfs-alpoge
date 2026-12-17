module
public import Proofs.polynomial_height_bounds_6
public import Proofs.tower_bound_resultant
public import Proofs.divisor_height_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds UniqueFactorizationMonoid

def aux_bound_a (e H : ℕ) : ℕ := (e + 1) * bound_2_pow_e_e_plus_1_H e H ^ (e + 1) + bound_2_pow_e_e_plus_1_H e H ^ e

def aux_bound_b (e H : ℕ) : ℕ :=
  (e + 2) * 2 * (2 * aux_bound_a e H + 1) ^ e * tower_bound_valuation_height_bounds_5_4 e (bound_2_pow_e_e_plus_1_H e H) + 1

def aux_bound_c (e H : ℕ) : ℕ := bound_2_pow_e_e_plus_1_H e H + bound_2_pow_e_e_plus_1_H (2 * e + 1) (aux_bound_b e H)

def square_of_odd (e : ℕ) : ℕ := (2 * e + 1) * (2 * e + 1)

def aux_bound_d (e H : ℕ) : ℕ := H + bound_2_pow_e_e_plus_1_H e H + height_bound_formula_valuation_height_bounds_5 (2 * e + 1) (aux_bound_c e H)

theorem e_le_square_of_odd (e : ℕ) : e ≤ square_of_odd e :=
  (by omega : e ≤ 2 * e + 1).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem H_le_aux_bound (e H : ℕ) : H ≤ aux_bound_d e H := by
  unfold aux_bound_d
  omega

theorem square_of_odd_primrec : Primrec square_of_odd := by
  have h : Primrec fun e : ℕ => 2 * e + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.comp h h

theorem aux_bound_d_primrec2 : Primrec₂ aux_bound_d := by
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hK : Primrec fun p : ℕ × ℕ => bound_2_pow_e_e_plus_1_H p.1 p.2 := bound_2_pow_e_primrec
  have hE : Primrec fun p : ℕ × ℕ => 2 * p.1 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1)
  have hL : Primrec fun p : ℕ × ℕ => aux_bound_a p.1 p.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
      (house_pow_le_pow_house.comp hK (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))) (house_pow_le_pow_house.comp hK Primrec.fst)
  have hP : Primrec fun p : ℕ × ℕ => aux_bound_b p.1 p.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) (Primrec.const 2))
      (house_pow_le_pow_house.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hL) (Primrec.const 1))
        Primrec.fst)) (tower_bound_primrec_valuation_height_bounds_5_3.comp Primrec.fst hK)) (Primrec.const 1)
  have hQ : Primrec fun p : ℕ × ℕ => aux_bound_c p.1 p.2 :=
    Primrec.nat_add.comp hK (bound_2_pow_e_primrec.comp hE hP)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd hK) (height_bound_primitive_recursive.comp hE hQ)

private lemma separable_poly_root_count {p : ℚ[X]} (hp : p.Separable) :
    {z : ℂ | aeval z p = 0}.ncard = p.natDegree := by
  classical
  have hP0 : p.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hp.ne_zero
  have h_set_eq_singleton : {z : ℂ | aeval z p = 0} = ↑(p.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  rw [h_set_eq_singleton, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hp.map),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

private lemma separable_poly_divisibility_from_roots {f G : ℚ[X]} (hf : f.Separable) (hG : G ≠ 0)
    (h : ∀ z : ℂ, aeval z f = 0 → aeval z G = 0) : f ∣ G := by
  rw [← map_dvd_map' (algebraMap ℚ ℂ)]
  have rational_in_zmultiples_implies_zero : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have h_min_spec : G.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hG
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots rational_in_zmultiples_implies_zero ?_
  rw [Multiset.le_iff_subset (nodup_roots hf.map)]
  intro z hz
  rw [mem_roots rational_in_zmultiples_implies_zero, IsRoot, eval_map_algebraMap] at hz
  rw [mem_roots h_min_spec, IsRoot, eval_map_algebraMap]
  exact h z hz

private lemma linear_binomial_height_bound {a b : ℚ} {B : ℕ} (ha : ∃ z : ℤ, |z| ≤ B ∧ (z : ℚ) = a)
    (hb : ∃ z : ℤ, |z| ≤ B ∧ (z : ℚ) = b) : poly_bounded_coeffs (C a * X - C b) 1 B := by
  obtain ⟨complex_norm_bound, hza, rfl⟩ := ha
  obtain ⟨map_to_V, hzb, rfl⟩ := hb
  refine ⟨(natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    ((natDegree_C _).trans_le (Nat.zero_le _))), fun i => ?_⟩
  rcases i with _ | _ | i
  · exact ⟨-map_to_V, by rwa [abs_neg], by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩
  · exact ⟨complex_norm_bound, hza, by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩
  · exact ⟨0, by simp, by simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X]; norm_num⟩

private lemma bounded_one_poly : poly_bounded_coeffs 1 0 1 :=
  ⟨by simp, fun i => by rcases i with _ | i <;> [exact ⟨1, by simp, by simp⟩; exact ⟨0, by simp, by simp [coeff_one]⟩]⟩

private lemma product_height_bound_valuation_height_bounds_5 {L : ℚ → ℚ[X]} {B : ℕ} (s : Multiset ℚ) (h : ∀ l ∈ s, poly_bounded_coeffs (L l) 1 B) :
    poly_bounded_coeffs (s.map L).prod (Multiset.card s) ((2 * B + 1) ^ Multiset.card s) := by
  induction s using Multiset.induction_on with
  | empty => simpa using bounded_one_poly
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    refine ((h a (Multiset.mem_cons.2 (Or.inl rfl))).mul
      (ih fun l hl => h l (Multiset.mem_cons_of_mem hl))).mono (by omega) (Nat.mul_le_mul_right _ (by omega))

private lemma eval_height_bound_valuation_height_bounds_5_2 {q : ℚ[X]} {e K : ℕ} (hq : poly_bounded_coeffs q e K) {c l : ℚ}
    (ha : ∃ z : ℤ, |z| ≤ K ∧ (z : ℚ) = c * l) (hb : ∃ z : ℤ, |z| ≤ K ∧ (z : ℚ) = c) :
    ∃ z : ℤ, |z| ≤ ((e + 1) * K ^ (e + 1) : ℕ) ∧ (z : ℚ) = c ^ e * eval l q := by
  obtain ⟨a, ha, implies_hecke_eigenvec_and_sl2_triple_3⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  choose w hw hwq using hq.2
  refine ⟨∑ i ∈ Finset.range (e + 1), w i * a ^ i * b ^ (e - i), ?_, ?_⟩
  · calc |∑ i ∈ Finset.range (e + 1), w i * a ^ i * b ^ (e - i)|
        ≤ ∑ i ∈ Finset.range (e + 1), |w i * a ^ i * b ^ (e - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (e + 1), (K : ℤ) ^ (e + 1) := Finset.sum_le_sum fun i hi => by
          have h_level_bound_3 : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [abs_mul, abs_mul, abs_pow, abs_pow, pow_succ', ← Nat.add_sub_cancel' h_level_bound_3, pow_add,
            Nat.add_sub_cancel_left, ← mul_assoc]
          gcongr
          exact hw i
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · rw [eval_eq_sum_range' (n := e + 1) (Nat.lt_succ_of_le hq.1), Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbe : (b : ℚ) ^ e = b ^ i * b ^ (e - i) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    rw [hwq i, implies_hecke_eigenvec_and_sl2_triple_3, hbe]
    ring

theorem separable_factorization_decomposition {f : ℚ[X]} {e H : ℕ} (hf : f.Separable) (hirr : 0 < nonrational_root_count f)
    (hs : poly_cleared_bounded f e H) :
    ∃ p g G : ℚ[X], 1 ≤ p.natDegree ∧ p ∣ f ∧ g.Separable ∧ nonrational_root_count g < nonrational_root_count f ∧
      g.comp p = derivative p * G ∧ G ≠ 0 ∧ (∃ N : ℕ, g.comp p ∣ G ^ N) ∧ f ∣ G ∧
      poly_bounded_coeffs p (square_of_odd e) (aux_bound_d e H) ∧ poly_bounded_coeffs g (square_of_odd e) (aux_bound_d e H) ∧
      poly_bounded_coeffs G (square_of_odd e) (aux_bound_d e H) := by
  classical
  have rational_in_zmultiples_implies_zero : f ≠ 0 := hf.ne_zero
  have hfe : f.natDegree ≤ e := by
    obtain ⟨m, hm, -, hms⟩ := hs
    rw [← natDegree_C_mul (a := (m : ℚ)) (Nat.cast_pos.2 hm).ne']
    exact hms.1
  obtain ⟨p, hp⟩ := prod_multiset_X_sub_C_dvd f
  set f₁ : ℚ[X] := (f.roots.map fun a => X - C a).prod with hf₁
  obtain ⟨c₀, hc₀, hqs⟩ := divisor_height_bound_valuation_height_bounds_5 rational_in_zmultiples_implies_zero hs (Dvd.intro_left f₁ hp.symm)
  set q : ℚ[X] := C c₀ * p with hq
  have hfq : f = f₁ * C c₀⁻¹ * q := by
    rw [hq, mul_assoc, ← mul_assoc (C c₀⁻¹), ← C_mul, inv_mul_cancel₀ hc₀, C_1, one_mul]
    exact hp
  have h_separable : q.Separable := (hfq ▸ hf : (f₁ * C c₀⁻¹ * q).Separable).of_mul_right
  have h_eval_ne_zero_13 : ∀ r : ℚ, eval r q ≠ 0 := by
    intro r hr
    have hrf : r ∈ f.roots := by
      rw [mem_roots rational_in_zmultiples_implies_zero, IsRoot, hfq, eval_mul, hr, mul_zero]
    have h1 : X - C r ∣ f₁ * C c₀⁻¹ :=
      dvd_mul_of_dvd_left (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hrf)) _
    have h3 : (X - C r) * (X - C r) ∣ f := hfq ▸ mul_dvd_mul h1 (dvd_iff_isRoot.2 hr)
    exact not_isUnit_X_sub_C r (hf.squarefree _ h3)
  have h_aeval_zero_21 : ∀ z : ℂ, aeval z (f₁ * C c₀⁻¹) = 0 → ∃ l ∈ f.roots, z = algebraMap ℚ ℂ l := by
    intro z hz
    rw [map_mul, aeval_C, mul_eq_zero, or_iff_left (by simpa using hc₀), hf₁, map_multiset_prod,
      Multiset.prod_eq_zero_iff, Multiset.map_map] at hz
    obtain ⟨l, hl, h_eval_vanishes⟩ := Multiset.mem_map.1 hz
    exact ⟨l, hl, by simpa [sub_eq_zero] using h_eval_vanishes⟩
  have h_irreducible_image : nonrational_root_count f = q.natDegree := by
    rw [nonrational_root_count, ← separable_poly_root_count h_separable]
    congr 1
    ext z
    constructor
    · rintro ⟨hz, h_witness_84⟩
      rw [hfq, map_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · obtain ⟨l, -, rfl⟩ := h_aeval_zero_21 z hz
        exact absurd (by simp) (h_witness_84 l)
      · exact hz
    · intro hz
      have hz' : aeval z q = 0 := hz
      refine ⟨by rw [hfq, map_mul, hz', mul_zero], fun r hr => h_eval_ne_zero_13 r ?_⟩
      rw [← hr, ← eq_ratCast (algebraMap ℚ ℂ), aeval_algebraMap_apply_eq_algebraMap_eval] at hz'
      exact (algebraMap ℚ ℂ).injective (by simpa using hz')
  have hq_bound : 1 ≤ q.natDegree := by omega
  obtain ⟨χ, h_embed_exists, hχs, h_chi_bound, h_chi_exists⟩ := critical_value_polynomial_existence hq_bound hqs
  have h_linear_map_2 : ∀ l : ℚ, ∃ c : ℚ, l ∈ f.roots → c ≠ 0 ∧ poly_bounded_coeffs (C c * (X - C l)) e (bound_2_pow_e_e_plus_1_H e H) := by
    intro l
    by_cases hl : l ∈ f.roots
    · obtain ⟨c, hc, hcs⟩ := divisor_height_bound_valuation_height_bounds_5 rational_in_zmultiples_implies_zero hs (dvd_iff_isRoot.2 (isRoot_of_mem_roots hl))
      exact ⟨c, fun _ => ⟨hc, hcs⟩⟩
    · exact ⟨1, fun h => absurd h hl⟩
  choose c hc using h_linear_map_2
  set L : ℚ → ℚ[X] := fun l => C (c l ^ e) * X - C (c l ^ e * eval l q) with hL
  have h_decomposition : ∀ l ∈ f.roots, poly_bounded_coeffs (L l) 1 (aux_bound_a e H) := by
    intro l hl
    obtain ⟨z₁, hz₁, h_exists_z⟩ := (hc l hl).2.2 1
    obtain ⟨z₀, hz₀, hz_bound⟩ := (hc l hl).2.2 0
    have h₁ : (z₁ : ℚ) = c l := by rw [h_exists_z]; simp
    obtain ⟨w, hw, hwq⟩ := eval_height_bound_valuation_height_bounds_5_2 hqs (c := c l) (l := l)
      ⟨-z₀, by rwa [abs_neg], by push_cast; rw [hz_bound]; simp⟩ ⟨z₁, hz₁, h₁⟩
    refine linear_binomial_height_bound ⟨z₁ ^ e, ?_, by push_cast; rw [h₁]⟩ ⟨w, hw.trans ?_, hwq⟩
    · rw [abs_pow]
      refine (pow_le_pow_left₀ (abs_nonneg _) hz₁ e).trans ?_
      exact_mod_cast Nat.le_add_left _ _
    · exact_mod_cast Nat.le_add_right _ _
  have h_roots_aeval_iff : ∀ l ∈ f.roots, ∀ w : ℂ, aeval w (L l) = 0 ↔ w = algebraMap ℚ ℂ (eval l q) := by
    intro l hl w
    have h : aeval w (L l) = algebraMap ℚ ℂ (c l ^ e) * (w - algebraMap ℚ ℂ (eval l q)) := by
      simp only [hL, map_sub, map_mul, aeval_C, aeval_X]
      ring
    rw [h, mul_eq_zero, or_iff_right (by simp [(hc l hl).1]), sub_eq_zero]
  set a : ℚ[X] := X * (f.roots.map L).prod * χ with ha
  have map_4 : poly_bounded_coeffs a (2 * e + 1) (aux_bound_b e H) := by
    have hcard : Multiset.card f.roots ≤ e := (card_roots' f).trans hfe
    have h1 := ((linear_binomial_height_bound (a := 1) (b := 0) (B := 1) ⟨1, by simp, by simp⟩ ⟨0, by simp, by simp⟩).mul
      ((product_height_bound_valuation_height_bounds_5 f.roots h_decomposition).mono hcard (Nat.pow_le_pow_right (by omega) hcard))).mul hχs
    simp only [map_one, one_mul, map_zero, sub_zero] at h1
    refine h1.mono (by omega) ?_
    unfold aux_bound_b
    exact Nat.le_succ_of_le (le_of_eq (by ring))
  have ha0 : a ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero (Multiset.prod_ne_zero fun h => ?_)) h_embed_exists
    obtain ⟨l, hl, h_last_bound⟩ := Multiset.mem_map.1 h
    have := (h_roots_aeval_iff l hl (algebraMap ℚ ℂ (eval l q) + 1)).1 (by rw [h_last_bound, map_zero])
    norm_num at this
  obtain ⟨c₁, hc₁, height_bound_result_3⟩ := divisor_height_bound_valuation_height_bounds_5 ha0 (map_4.poly_bounded_implies_cleared (Nat.le_add_left _ _)) (radical_dvd_self (a := a))
  set g₀ : ℚ[X] := C c₁ * radical a with hg₀
  have g0_separable : g₀.Separable := by
    rw [hg₀, mul_comm]
    exact (PerfectField.separable_iff_squarefree.2 squarefree_radical).mul_unit (isUnit_C.2 (Ne.isUnit hc₁))
  have hga : ∀ w : ℂ, aeval w g₀ = 0 ↔ aeval w a = 0 := by
    intro w
    rw [hg₀, map_mul, aeval_C, mul_eq_zero, or_iff_right (by simpa using hc₁)]
    constructor
    · intro h
      obtain ⟨d, hd⟩ := radical_dvd_self (a := a)
      rw [hd, map_mul, h, zero_mul]
    · intro h
      obtain ⟨n, d, hd⟩ := exists_dvd_radical_self_pow ha0
      have : aeval w (radical a ^ n) = 0 := by rw [hd, map_mul, h, zero_mul]
      simp only [map_pow, pow_eq_zero_iff', ne_eq] at this
      exact this.1
  set P' : ℂ[X] := (derivative q).map (algebraMap ℚ ℂ) with hP'
  have q_ne_zero_3 : derivative q ≠ 0 := fun h => by have := derivative_eq_zero.1 h; omega
  have p_ne_zero : P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 q_ne_zero_3
  have irred_preserved : nonrational_root_count g₀ < nonrational_root_count f := by
    rw [h_irreducible_image]
    calc nonrational_root_count g₀ ≤ ((P'.roots.map fun z => aeval z q).toFinset : Set ℂ).ncard := by
          refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
          rintro w ⟨hw, hwq⟩
          rw [hga w, ha, map_mul, map_mul, mul_eq_zero, mul_eq_zero] at hw
          rw [Finset.mem_coe, Multiset.mem_toFinset]
          rcases hw with (hw | hw) | hw
          · exact absurd (by simp at hw; simp [hw]) (hwq 0)
          · rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at hw
            obtain ⟨l, hl, hl'⟩ := Multiset.mem_map.1 hw
            exact absurd (by rw [(h_roots_aeval_iff l hl w).1 hl']; simp) (hwq (eval l q))
          · obtain ⟨z, hz, rfl⟩ := h_chi_bound w hw
            refine Multiset.mem_map_of_mem _ ?_
            rw [mem_roots p_ne_zero, IsRoot, hP', eval_map_algebraMap]
            exact hz
      _ ≤ P'.roots.card := by
          rw [Set.ncard_coe_finset]
          exact (Multiset.toFinset_card_le _).trans (Multiset.card_map _ _).le
      _ ≤ (derivative q).natDegree := (card_roots' _).trans natDegree_map_le
      _ < q.natDegree := natDegree_derivative_lt (by omega)
  have asymptotic_coefficient_limit : ∀ z : ℂ, aeval z (derivative q) = 0 → aeval (aeval z q) g₀ = 0 := fun z hz => by
    rw [hga, ha, map_mul, h_chi_exists z hz, mul_zero]
  obtain ⟨κ, G, hκ, hcomp, -, ⟨N, hN⟩, hgs, h_q_2⟩ := polynomial_composition_factorization hq_bound g0_separable asymptotic_coefficient_limit
    (hqs.mono (by omega : e ≤ 2 * e + 1) (Nat.le_add_right _ _)) (height_bound_result_3.mono le_rfl (Nat.le_add_left _ _))
  set g : ℚ[X] := C (κ : ℚ) * g₀ with hg
  have obtain_g : g.Separable := by
    rw [hg, mul_comm]
    exact g0_separable.mul_unit (isUnit_C.2 (Ne.isUnit (Nat.cast_pos.2 hκ).ne'))
  have h_g_le_g0 : ∀ w : ℂ, aeval w g = 0 ↔ aeval w g₀ = 0 := fun w => by
    rw [hg, map_mul, aeval_C, mul_eq_zero, or_iff_right (by simpa using hκ.ne')]
  have kernel_nonzero_result : nonrational_root_count g = nonrational_root_count g₀ := by
    simp only [nonrational_root_count, h_g_le_g0]
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    rw [mul_zero, comp_eq_zero_iff] at hcomp
    rcases hcomp with h | ⟨-, h⟩
    · exact obtain_g.ne_zero h
    · have := congrArg natDegree h
      rw [natDegree_C] at this
      omega
  have hfG : f ∣ G := by
    refine separable_poly_divisibility_from_roots hf h_min_spec fun z hz => ?_
    have h_cond : aeval z (g.comp q) = 0 := by
      rw [aeval_comp, h_g_le_g0, hga, ha, map_mul, map_mul]
      rw [hfq, map_mul, mul_eq_zero] at hz
      rcases hz with hz | hz
      · obtain ⟨l, hl, rfl⟩ := h_aeval_zero_21 z hz
        refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
        rw [map_multiset_prod]
        refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨L l, Multiset.mem_map_of_mem _ hl, ?_⟩)
        exact (h_roots_aeval_iff l hl _).2 (aeval_algebraMap_apply_eq_algebraMap_eval _ _)
      · refine mul_eq_zero_of_left (mul_eq_zero_of_left ?_ _) _
        simp [hz]
    obtain ⟨d, hd⟩ := hN
    have g_le_n : aeval z G ^ N = 0 := by rw [← map_pow, hd, map_mul, h_cond, zero_mul]
    exact (pow_eq_zero_iff'.1 g_le_n).1
  have total_coeff_degree : 2 * e + 1 ≤ square_of_odd e := Nat.le_mul_of_pos_right _ (by omega)
  have hK : height_bound_formula_valuation_height_bounds_5 (2 * e + 1) (aux_bound_c e H) ≤ aux_bound_d e H := Nat.le_add_left _ _
  refine ⟨q, g, G, hq_bound, Dvd.intro_left _ hfq.symm, obtain_g, kernel_nonzero_result ▸ irred_preserved, hcomp, h_min_spec, ⟨N, hN⟩, hfG,
    hqs.mono (e_le_square_of_odd e) ?_, hgs.mono total_coeff_degree hK, h_q_2.mono le_rfl hK⟩
  unfold aux_bound_d
  omega

end valuation_height_bounds_4
