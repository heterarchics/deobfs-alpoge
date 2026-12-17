module
public import Proofs.valuation_order_bounds
public import Proofs.padic_valuation_agreement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc.valuation_power_bounds_3
open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

variable {L : Type} [Field L] [NumberField L] {w : well_typed_assignment L} {q : ℕ}

def valuation_power_le_element (w : well_typed_assignment L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L (q : L) ^ N ≤ w.valuation L y

theorem valuation_power_antitone (hq : Over w q) {M N : ℤ} (h : M ≤ N) : w.valuation L (q : L) ^ N ≤ w.valuation L (q : L) ^ M :=
  pow_anti_mono_of_le_one (over_nat_cast_valuation_ne_zero hq) (prime_valuation_lt_one hq).le h

theorem valuation_power_le_element.mono (hq : Over w q) {M N : ℤ} (h : M ≤ N) {y : L} (hy : valuation_power_le_element w q M y) : valuation_power_le_element w q N y :=
  (valuation_power_antitone hq h).trans hy

theorem valuation_power_le_element.ne_zero_of_equiv (hq : Over w q) {N : ℤ} {y : L} (hy : valuation_power_le_element w q N y) : y ≠ 0 := by
  rintro rfl
  rw [valuation_power_le_element, map_zero, le_zero_iff] at hy
  exact zpow_ne_zero _ (over_nat_cast_valuation_ne_zero hq) hy

theorem valuation_power_le_element.mul (hq : Over w q) {M N : ℤ} {x y : L} (hx : valuation_power_le_element w q M x) (hy : valuation_power_le_element w q N y) :
    valuation_power_le_element w q (M + N) (x * y) := by
  rw [valuation_power_le_element, zpow_add₀ (over_nat_cast_valuation_ne_zero hq), map_mul]
  exact mul_le_mul' hx hy

theorem valuation_bound_from_factorization (hq : Over w q) {K M N : ℤ} {e x c d : L} (h : x * c = d) (hc : valuation_power_le_element w q K c)
    (hd : valuation_le_power_local_embedding_approximation w q M d) (he : valuation_le_power_local_embedding_approximation w q N e) (hK : K ≤ N + M) : w.valuation L (e * x) ≤ 1 := by
  refine valuation_product_bound_local_embedding_approximation w (hc.ne_zero_of_equiv hq) h ?_
  rw [← map_mul]
  exact (valuation_bound_iff_local_embedding_approximation.1 ((he.mul hq hd).mono hq hK)).trans hc

theorem valuation_product_bound_valuation_power_bounds_4 (hq : Over w q) {M N : ℤ} {e x : L} (he : valuation_le_power_local_embedding_approximation w q N e) (hx : valuation_le_power_local_embedding_approximation w q M x) (h : 0 ≤ N + M) :
    w.valuation L (e * x) ≤ 1 :=
  valuation_bound_zero_exponent_iff.1 ((he.mul hq hx).mono hq h)

theorem tree_valuation_bounded {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : local_data_structure_local_embedding_approximation_3 L η ζ A E) (hq : Over w q) {k₁ k₂ a B G N : ℕ} {m : ℤ} (hT : T.valid_encoding_structure_conditional_midpoint_protocol k₁ k₂)
    (of_target : A → Prop) (valuation_inequality_via_constant_substitution : ∀ i, E i → Prop) (box_extension_bound : ∀ i x, of_target x → valuation_inequality_via_constant_substitution i (T.s i x))
    (hN : G + 2 * B + 1 ≤ N) (hm : m ≤ B) (h_log_height_bound_2 : ∀ i σ, valuation_le_power_local_embedding_approximation w q 0 (T.sc_nnreal i σ))
    (h_valuation : ∀ i σ, (valuation_inequality_via_constant_substitution i σ → w.valuation L (T.ep' i σ) = 1) ∧
      (¬ valuation_inequality_via_constant_substitution i σ → w.valuation L (T.ep' i σ) = w.valuation L (q : L) ^ (B + 1)))
    (hz : ∀ i σ, (valuation_inequality_via_constant_substitution i σ → valuation_le_power_local_embedding_approximation w q 0 (T.z i σ)) ∧ valuation_le_power_local_embedding_approximation w q (-B) (T.z i σ))
    (hg : ∀ i σ, (valuation_inequality_via_constant_substitution i σ → valuation_power_le_element w q a (T.g' i σ)) ∧ valuation_power_le_element w q G (T.g' i σ))
    (hep : ∀ x, valuation_le_power_local_embedding_approximation w q 0 (T.poly_range_in_domain x) ∧ (¬ of_target x → valuation_le_power_local_embedding_approximation w q N (T.poly_range_in_domain x)))
    (hy : ∀ j x, (of_target x → valuation_le_power_local_embedding_approximation w q 0 (T.y j x)) ∧ valuation_le_power_local_embedding_approximation w q (-B) (T.y j x))
    (hbe : ∀ x, (of_target x → valuation_le_power_local_embedding_approximation w q m (T.be x)) ∧ valuation_le_power_local_embedding_approximation w q (-B) (T.be x))
    (hvp : valuation_le_power_local_embedding_approximation w q a T.vp) (hβ : valuation_power_le_element w q m (T.β * T.vp ^ (k₁ + 1))) (hsum : valuation_power_le_element w q a (∑ x, T.poly_range_in_domain x ^ k₂)) :
    ∀ t ∈ T.triple_from_pair, valuation_le_power_local_embedding_approximation w q 0 t := by
  have one : valuation_le_power_local_embedding_approximation w q 0 1 := valuation_bound_zero_exponent_iff.2 (map_one _).le
  have tail_span : ∀ i σ, ¬ valuation_inequality_via_constant_substitution i σ → valuation_le_power_local_embedding_approximation w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ h =>
    valuation_bound_iff_local_embedding_approximation.2 (by rw [(h_valuation i σ).2 h, zpow_natCast])
  have unit : ∀ i σ, valuation_inequality_via_constant_substitution i σ → valuation_power_le_element w q 0 (T.ep' i σ) := fun i σ h => by rw [valuation_power_le_element, (h_valuation i σ).1 h, zpow_zero]
  have upper : ∀ i σ, valuation_power_le_element w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ => by
    by_cases h : valuation_inequality_via_constant_substitution i σ
    · exact (unit i σ h).mono hq (by positivity)
    · rw [valuation_power_le_element, (h_valuation i σ).2 h, zpow_natCast]
  refine fun t ht => valuation_bound_zero_exponent_iff.2 (T.tree_valuation_bounded w (fun i σ => valuation_bound_zero_exponent_iff.1 (h_log_height_bound_2 i σ)) (fun i σ => ?_)
    (fun i σ => ?_) (fun j x => ?_) ?_ t ht)
  · by_cases h : valuation_inequality_via_constant_substitution i σ
    · exact ((h_valuation i σ).1 h).le
    · exact valuation_bound_zero_exponent_iff.1 ((tail_span i σ h).mono hq (by positivity))
  · by_cases h : valuation_inequality_via_constant_substitution i σ
    · exact valuation_product_bound_valuation_power_bounds_4 hq (valuation_bound_zero_exponent_iff.2 ((h_valuation i σ).1 h).le) ((hz i σ).1 h) le_rfl
    · exact valuation_product_bound_valuation_power_bounds_4 hq (tail_span i σ h) (hz i σ).2 (by omega)
  · have q_le_u : T.rational_units_to_U_map x * (T.β * T.vp ^ (k₁ + 1)) = T.be x := by rw [← mul_assoc, hT.2.1]
    rcases j with j | j | ⟨j, i⟩
    · fin_cases j
      · exact valuation_product_bound_valuation_power_bounds_4 hq (hep x).1 one le_rfl
      · exact valuation_product_bound_valuation_power_bounds_4 hq (hep x).1 hvp (by omega)
      · by_cases h : of_target x
        · exact valuation_bound_from_factorization hq q_le_u hβ ((hbe x).1 h) (hep x).1            (by omega)
        · exact valuation_bound_from_factorization hq q_le_u hβ (hbe x).2 ((hep x).2               h) (by omega)
    · by_cases h : of_target x
      · exact valuation_product_bound_valuation_power_bounds_4 hq (hep x).1 ((hy j x).1 h) le_rfl
      · exact valuation_product_bound_valuation_power_bounds_4 hq ((hep x).2 h) (hy j x).2 (by omega)
    · fin_cases j
      · exact valuation_product_bound_valuation_power_bounds_4 hq (hep x).1 (h_log_height_bound_2 _ _) le_rfl
      · by_cases h : of_target x
        · exact valuation_bound_from_factorization hq (hT.1 i x).1 ((hg _ _).1 (box_extension_bound             i x h)) hvp (hep x).1 (by omega)
        · exact valuation_bound_from_factorization hq (hT.1 i x).1 (hg _ _).2 hvp                   ((hep x).2 h) (by omega)
      · by_cases h : of_target x
        · exact valuation_bound_from_factorization hq (hT.1 i x).2 ((unit _ _ (box_extension_bound              i x h)).mul hq ((hg _ _).1 (box_extension_bound i x h))) hvp
            (hep x).1 (by omega)
        · exact valuation_bound_from_factorization hq (hT.1 i x).2 ((upper _ _).mul                 hq (hg _ _).2) hvp ((hep x).2 h) (by omega)
  · simpa using valuation_bound_from_factorization hq hT.2.2 hsum hvp one (by omega)

theorem sum_power_valuation_bound (hq : Over w q) {A : Type} [Fintype A] (e : A → L) (of_target : A → Prop) {a₀ : A} (h₀ : of_target a₀)
    {δ a N k : ℕ} (hA : Fintype.card A ≤ δ) (hN : δ < N) (ha : δ ≤ a ∨ δ < q) (hk : 0 < k)
    (he : ∀ x, valuation_le_power_local_embedding_approximation w q 0 (e x) ∧ (of_target x → valuation_le_power_local_embedding_approximation w q N (e x - 1)) ∧ (¬ of_target x → valuation_le_power_local_embedding_approximation w q N (e x))) :
    valuation_power_le_element w q a (∑ x, e x ^ k) := by
  classical
  set c := (Finset.univ.filter of_target).card with hc
  have hc0 : 0 < c := Finset.card_pos.2 ⟨a₀, by simpa using h₀⟩
  have delta_witness : c ≤ δ := (Finset.card_filter_le _ _).trans hA
  have hdvd : q ^ padicValNat q c ≤ c := Nat.le_of_dvd hc0 pow_padicValNat_dvd
  have boolean_component_weight : padicValNat q c < c := (Nat.lt_pow_self hq.1.one_lt).trans_le hdvd
  have hva : padicValNat q c ≤ a := by
    rcases ha with ha | ha
    · omega
    · by_contra h
      have := Nat.le_self_pow (n := padicValNat q c) (by omega) q
      omega
  have complex_sign_to_zmod2 : valuation_power_le_element w q (padicValNat q c) (c : L) := by
    rw [valuation_power_le_element, valuation_of_nat_via_padic hq hc0.ne', zpow_natCast]
  have h_prod_bound : valuation_le_power_local_embedding_approximation w q N (∑ x, (e x ^ k - if of_target x then 1 else 0)) := valuation_le_power_local_embedding_approximation.finsum_x _ _ fun x _ => by
    split_ifs with h
    · exact valuation_le_power_local_embedding_approximation.congruence_power_minus_one hq (he x).1 ((he x).2.1 h) k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hp : valuation_le_power_local_embedding_approximation w q 0 (e x ^ k) := valuation_bound_zero_exponent_iff.2 (by
        rw [map_pow]
        exact pow_le_one' (valuation_bound_zero_exponent_iff.1 (he x).1) k)
      simpa [pow_succ] using hp.mul hq ((he x).2.2 h)
  have hsum : ∑ x, e x ^ k = (c : L) + ∑ x, (e x ^ k - if of_target x then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, hc]
    ring
  rw [valuation_power_le_element, hsum, valuation_add_dominant_term hq (by omega) complex_sign_to_zmod2 h_prod_bound]
  exact complex_sign_to_zmod2.mono hq (by omega)

theorem valuation_transfer_along_relation {ι : Type} (Φ : approximation_structure_probabilistic_independence_bounds L ι) {i : ι} (h : Φ.witt_congruence_pair w i) {N : ℤ} (P : ℚ[X]) (D : ℚ)
    (h₀ : valuation_le_power_local_embedding_approximation w q N (aeval (Φ.ρ Φ.i₀) P / (D : L))) : valuation_le_power_local_embedding_approximation w q N (aeval (Φ.ρ i) P / (D : L)) := by
  obtain ⟨γ, hγ, hi⟩ := h
  rw [← hi, aeval_galois_commutes, ← galois_div_rational]
  exact (valuation_le_power_local_embedding_approximation.map hγ).2 h₀

theorem valuation_difference_bound_valuation_power_bounds_4 {ι : Type} (Φ : approximation_structure_probabilistic_independence_bounds L ι) {i j : ι} (h : Φ.witt_congruence_pair w i) (hj : j ≠ i) {N : ℤ} (P : ℚ[X])
    (h₀ : ∀ i, i ≠ Φ.i₀ → valuation_power_le_element w q N (aeval (Φ.ρ Φ.i₀) P - aeval (Φ.ρ i) P)) :
    valuation_power_le_element w q N (aeval (Φ.ρ i) P - aeval (Φ.ρ j) P) := by
  obtain ⟨γ, hγ, hi⟩ := h
  obtain ⟨l, hl⟩ := Φ.stab_u γ.symm j
  have hl' : γ (Φ.ρ l) = Φ.ρ j := by rw [← hl, AlgEquiv.apply_symm_apply]
  have kernel_nonzero : l ≠ Φ.i₀ := fun e => hj (Φ.inj (by rw [← hl', e, hi]))
  rw [valuation_power_le_element, ← hi, ← hl', aeval_galois_commutes, aeval_galois_commutes, ← map_sub, hγ]
  exact h₀ l kernel_nonzero

theorem product_valuation_lower_bound (hq : Over w q) {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → L) (i : ι) {K δ G : ℕ}
    (hδ : Fintype.card ι ≤ δ) (hG : δ * K ≤ G) (h : ∀ j, j ≠ i → valuation_power_le_element w q K (f j)) :
    valuation_power_le_element w q G (∏ j ∈ Finset.univ.erase i, f j) := by
  refine valuation_power_le_element.mono hq ?_ (valuation_finset_product_lower_bound w _ f _ K fun j hj => h j (Finset.ne_of_mem_erase hj))
  have : K * (Finset.univ.erase i).card ≤ G :=
    (Nat.mul_le_mul_left K (Finset.card_erase_le.trans hδ)).trans (mul_comm δ K ▸ hG)
  exact_mod_cast this

theorem rational_product_valuation {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) (n : ℕ → ℤ) (hq : Over w q) (hP : q ∈ Ps) :
    w.valuation L (algebraMap ℚ L (prime_part_ideal Ps n)) = w.valuation L (q : L) ^ n q := by
  rw [eq_ratCast, valuation_of_rat_via_padic hq (prime_power_product_nonzero (fun q hq => (hs q hq).ne_zero) n),
    padicVal_prime_power_product hs n hP]

theorem log_sum_inequality_valuation_power_bounds_4 {Ps : Finset ℕ} {B : ℕ → ℕ} {f : ℕ → ℝ} {K : ℝ} (h : ∀ q ∈ Ps, f q ≤ K * (B q + 1)) :
    ∑ q ∈ Ps, f q * Real.log q ≤ K * ∑ q ∈ Ps, (B q + 1) * Real.log q := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h q hq) (Real.log_natCast_nonneg q)

theorem coefficient_height_bound_valuation_power_bounds_4 {Ps : Finset ℕ} {B N : ℕ → ℕ} {δ c : ℕ} (k₁ : ℕ) (hc : c ≤ δ)
    (hN : ∀ q, N q ≤ aux_expression_delta_B_linear δ (B q)) {b : ℚ[X]}
    (hb : entropy_height_bounds b (∑ q ∈ Ps, ((N q : ℝ) + 4 * c * B q) * Real.log q + 2 * c + 2)) (k : ℕ) :
    Height.logHeight₁ (b.coeff k) ≤ aux_degree_bound_delta_k δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := log_sum_inequality_valuation_power_bounds_4 (Ps := Ps) (B := B) (f := fun q => (N q : ℝ) + 4 * c * B q)
    (K := (8 * (δ + 1) ^ 5 : ℕ)) fun q _ => by
      have : N q + 4 * c * B q ≤ 8 * (δ + 1) ^ 5 * (B q + 1) :=
        (Nat.add_le_add (hN q) (by gcongr)).trans (bound_aux_linear_by_fifth_power δ (B q))
      exact_mod_cast this
  have h2 : 2 * c + 2 ≤ 8 * (δ + 1) ^ 5 := by
    have := Nat.le_self_pow (n := 5) (by norm_num) (δ + 1)
    omega
  have h3 : 2 * (8 * (δ + 1) ^ 5) ≤ aux_degree_bound_delta_k δ k₁ := by
    rw [aux_degree_bound_delta_k]
    nlinarith [Nat.zero_le ((δ + 1) ^ 5 * k₁), Nat.zero_le ((δ + 1) ^ 5)]
  have h2' : (2 * c + 2 : ℝ) ≤ (8 * (δ + 1) ^ 5 : ℕ) := by exact_mod_cast h2
  have h_g3_fixed : (2 * (8 * (δ + 1) ^ 5 : ℕ) : ℝ) ≤ aux_degree_bound_delta_k δ k₁ := by exact_mod_cast h3
  have h4 : 0 ≤ 1 + ∑ q ∈ Ps, ((B q : ℝ) + 1) * Real.log q := by positivity
  have h5 := mul_le_mul_of_nonneg_right h_g3_fixed h4
  linarith [coeff_logHeight_bound_local_embedding_approximation hb k]

theorem rational_height_bound_valuation_power_bounds_4 {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) {B : ℕ → ℕ} {n : ℕ → ℤ} {K : ℕ}
    (h : ∀ q ∈ Ps, |n q| ≤ K * (B q + 1)) :
    Height.logHeight₁ (prime_part_ideal Ps n) ≤ K * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := log_sum_inequality_valuation_power_bounds_4 (Ps := Ps) (B := B) (f := fun q => |(n q : ℝ)|) (K := K) fun q hq => by
    exact_mod_cast h q hq
  linarith [logHeight_prime_power_product_bound (fun q hq => (hs q hq).ne_zero) n, Nat.cast_nonneg (α := ℝ) K]

theorem auxiliary_inequality (δ k₁ : ℕ) (holds_scheme_height_bounds : Bool) : auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds * (k₁ + 1) + 1 ≤ aux_degree_bound_delta_k δ k₁ := by
  have h1 : auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds ≤ (δ + 1) ^ 5 := by
    rw [auxiliary_degree_bound_local_embedding_approximation, pow_succ' _ 4]
    split_ifs
    exacts [Nat.mul_le_mul_right _ (Nat.le_succ δ), Nat.zero_le _]
  have h2 : 0 < (δ + 1) ^ 5 := by positivity
  rw [aux_degree_bound_delta_k]
  nlinarith [Nat.mul_le_mul_right (k₁ + 1) h1, Nat.zero_le ((δ + 1) ^ 5 * k₁)]

end bounded_height_framework.height_bound_implications.Loc.valuation_power_bounds_3

open Polynomial NumberField bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.Loc.valuation_power_bounds_3 in
theorem bounded_height_framework.height_bound_implications.Loc.main_local_result : bounded_height_framework.height_bound_implications.Loc.loc_prop_b := by
  intro _ _ _ _ term_vdhtwo h_last h_param_10 h_main_goal δ k₁ k₂ hk₂
  refine ⟨aux_degree_bound_delta_k δ k₁, ?_⟩
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ holds_scheme_height_bounds Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ holds_scheme_height_bounds = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds := by
    cases holds_scheme_height_bounds
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [auxiliary_degree_bound_local_embedding_approximation, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true holds_scheme_height_bounds with hc | hc
    · exact Or.inl (by rw [auxiliary_degree_bound_local_embedding_approximation, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ aux_expression_delta_B δ (B q) := fun i q => by
    have := hE i
    rw [aux_expression_delta_B]
    gcongr
  choose θ h_gaussian_diff integral_generator _ theta_is_integral_2 hθ using fun i => simultaneous_separating_polynomial_existence h_last term_vdhtwo h_main_goal (S.construct_local_element i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed h_approx_main he0 coroot_commutes_with_other_e using fun i => unit_valuation_polynomial_existence h_param_10 h_main_goal (S.construct_local_element i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => sum_power_valuation_bound (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.galois_action_def a₀).witt_congruence_pair (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := aux_expression_delta_B_linear δ (B q)) hA
    (by rw [aux_expression_delta_B_linear]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, kernel_nonzero, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ aux_degree_bound_delta_k δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, valuation_le_power_local_embedding_approximation (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.galois_action_def a₀).witt_congruence_pair (w q) a → valuation_le_power_local_embedding_approximation (w q) q (aux_expression_delta_B_linear δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.galois_action_def a₀).witt_congruence_pair (w q) a → valuation_le_power_local_embedding_approximation (w q) q (aux_expression_delta_B_linear δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := congruence_controlled_polynomial_existence h_param_10 h_main_goal (S.galois_action_def a₀) Ps w B (fun q => aux_expression_delta_B_linear δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), coefficient_height_bound_valuation_power_bounds_4 k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).ne_zero_of_equiv (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊normalized_valuation_ratio_core_diophantine_approximation (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, valuation_le_power_local_embedding_approximation (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : valuation_power_le_element (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [valuation_power_le_element, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := valuation_le_floor_bound (h q hq).1 (h1.ne_zero_of_equiv (h q hq).1)
    refine ⟨valuation_bound_iff_local_embedding_approximation.2 h2, congruence_implies_floor_bound (h q hq).1 (h1.ne_zero_of_equiv (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (pow_strict_anti_mono_of_lt_one (over_nat_cast_valuation_ne_zero (h q hq).1) (prime_valuation_lt_one (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds : ℤ) * (k₁ + 1) + 1 ≤ aux_degree_bound_delta_k δ k₁ := by exact_mod_cast auxiliary_inequality δ k₁ holds_scheme_height_bounds
  have ha0 : (0 : ℤ) ≤ auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds * k₁ := by positivity
  have h_param_ineq : ∀ q, (B q : ℤ) ≤ aux_degree_bound_delta_k δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (prime_power_product_nonzero (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, prime_part_ideal Ps fun _ => auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds, prime_part_ideal Ps fun q => m q - auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds * (k₁ + 1),
    ⟨?_, rational_height_bound_valuation_power_bounds_4 hs fun q _ => ?_, rational_height_bound_valuation_power_bounds_4 hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, theta_is_integral_2, he0, kernel_nonzero⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(h_gaussian_diff i).trans_le (by exact_mod_cast hE i), coefficient_height_bound_valuation_power_bounds_4 k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (aux_expression_delta_B δ (B q)) hδ
        rw [aux_expression_delta_B_linear]
        omega)) (integral_generator i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), coefficient_height_bound_valuation_power_bounds_4 k₁ (hE i) (fun q => by
        rw [aux_expression_delta_B_linear]
        omega) (h_approx_main i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [h_param_ineq q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [h_param_ineq q]
  · obtain ⟨hq', -, -, hb, z_decomposition, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have h_sum_eq_4 : ∀ i σ, T.sc_nnreal i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have ep_aeval_formula : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have int_mv_polynomial_eval : ∀ i σ, T.z i σ = v (𝒞.off_diagonal_block i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have poly_range_aeval : ∀ a, T.poly_range_in_domain a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have h_t_be_eq : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have eval_mv_poly_map : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have evaluation_map_composed : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds : ℤ) :=
      f₂ ▸ rational_product_valuation hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds * (k₁ + 1)) :=
      f₃ ▸ rational_product_valuation hs _ hq' hq
    refine tree_valuation_bounded T hq' hT (a := auxiliary_degree_bound_local_embedding_approximation δ holds_scheme_height_bounds) (B := B q) (G := δ * aux_expression_delta_B δ (B q))
      (N := aux_expression_delta_B_linear δ (B q)) (m := m q) ((S.galois_action_def a₀).witt_congruence_pair (w q)) (fun i => (S.construct_local_element i (S.s i a₀)).witt_congruence_pair (w q))
      (fun i a ha => by rw [f₁]; exact S.specialization_preserved_under_section ha i) (by rw [aux_expression_delta_B_linear]; omega) (hm q hq).2.2
      (fun i σ => h_sum_eq_4 i σ ▸ (hθ i q hq).1 σ) (fun i σ => ep_aeval_formula i σ ▸ coroot_commutes_with_other_e i q hq σ)
      (fun i σ => int_mv_polynomial_eval i σ ▸ ⟨fun hn => valuation_transfer_along_relation _ hn _ _ (hz₀ i), z_decomposition i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => poly_range_aeval a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => eval_mv_poly_map j a ▸ ⟨fun hn => valuation_transfer_along_relation _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => h_t_be_eq a ▸ ⟨fun hn => valuation_transfer_along_relation _ hn _ _ (hm q hq).1, (hb a).1⟩) (valuation_bound_iff_local_embedding_approximation.2 evaluation_map_composed.le) ?_ ?_
    · refine product_valuation_lower_bound hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [h_sum_eq_4, h_sum_eq_4]
      exact valuation_difference_bound_valuation_power_bounds_4 _ hn hj _ (hθ i q hq).2.2
    · refine product_valuation_lower_bound hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [h_sum_eq_4, h_sum_eq_4]
      exact (not_le.1 (mt valuation_bound_iff_local_embedding_approximation.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [valuation_power_le_element, map_mul, map_pow, evaluation_map_composed, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (over_nat_cast_valuation_ne_zero hq')]
      exact valuation_power_antitone hq' (by push_cast; omega)
    · simp only [poly_range_aeval]
      exact psum e q hq (he q hq)
  · rw [padicVal_prime_power_product hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (normalized_valuation_ratio_core_diophantine_approximation (w q) q (v 𝒞.be (S.Θ a₀)))]
