module
public import Proofs.sylvester_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds
open valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma condition_monotone_in_parameters {t y : K} {g g' : ℕ} {H H' : ℝ} {f : K} (hf : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, he⟩

lemma ht_nonneg_at_zero : ht (0 : F) ≤ 0 := by
  simpa using height_sum_bound_nat_index (∅ : Finset ℕ) (fun _ => (0 : F))

lemma height_sum_bound_valuation_ring_transcendental_bounds {ι : Type*} (s : Finset ι) (x : ι → F) {M : ℝ}
    (hx : ∀ i ∈ s, ht (x i) ≤ M) : ht (∑ i ∈ s, x i) ≤ Real.log s.card + s.card * M := by
  refine (height_sum_bound_nat_index s x).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => ht (x i)) M hx
  simp only [nsmul_eq_mul] at this
  linarith

lemma nat_pow_growth_lower_bound (g : ℕ) :
    2 * (2 * g + 1) ^ 2 ≤ (g + 2) ^ (g + 2) ∧ 4 * (2 * g + 1) ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    have pow_k_eq_16 : 16 ≤ (g + 2) ^ 2 := by nlinarith
    constructor <;> nlinarith

lemma log_odd_nat_bound (g : ℕ) :
    0 ≤ Real.log (2 * g + 1) ∧ Real.log (2 * g + 1) ≤ 2 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 1 by positivity)
  linarith

lemma height_poly_product_coeff_bound_valuation_ring_transcendental_bounds {p q : F[X]} {d : ℕ} {h k : ℝ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hph : ∀ j, ht (p.coeff j) ≤ h) (h_choose_q : ∀ j, ht (q.coeff j) ≤ k)
    (h0 : 0 ≤ h) (drop_first_var_aeval : 0 ≤ k) (j : ℕ) :
    ht ((p * q).coeff j) ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by
  obtain ⟨l_pos, -⟩ := log_odd_nat_bound d
  have hR : 0 ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by positivity
  by_cases hj : j ≤ 2 * d
  · rw [coeff_mul]
    refine (height_sum_bound_valuation_ring_transcendental_bounds _ _ (M := h + k) fun x _ =>
      (ht_mul_le_add_integral_point_heights _ _).trans (add_le_add (hph _) (h_choose_q _))).trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((j + 1 : ℕ) : ℝ) ≤ 2 * d + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * d + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc)
      (mul_le_mul_of_nonneg_right hc (by linarith))
  · rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hq)) (by omega))]
    exact ht_nonneg_at_zero.trans hR

lemma is_difference_add (hG : good_function_structure_probabilistic_independence_bounds G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : homogeneous_eval_membership_relation F t y g H a) (hb : homogeneous_eval_membership_relation F t y g H b) : homogeneous_eval_membership_relation F t y (G g) (G g * (1 + H)) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, factorization_cond, h_second_4, h_factor_eq, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, a2_bound, h_split_3, obtain_witness_2, he₂⟩ := hb
  obtain ⟨l_pos, hL⟩ := log_odd_nat_bound g
  obtain ⟨s1, s2⟩ := nat_pow_growth_lower_bound g
  have h_thousand_le := hG.2 g
  have total_coeff_degree : 2 * g ≤ G g := by nlinarith
  have hβ : (4 * (2 * g + 1) : ℝ) ≤ G g := by exact_mod_cast s2.trans h_thousand_le
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨A₁ * C B₂ + A₂ * C B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₁.1.trans (by omega))
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_mul_C, coeff_mul_C]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
    refine (ht_add_le_log2_add _ _).trans ?_
    have h1 := height_poly_product_coeff_bound_valuation_ring_transcendental_bounds (hA₁.2 i) a2_bound (h_second_4 i) obtain_witness_2 hH hH j
    have h2 := height_poly_product_coeff_bound_valuation_ring_transcendental_bounds (hA₂.2 i) factorization_cond (h_split_3 i) h_factor_eq hH hH j
    nlinarith
  · have h1 := height_poly_product_coeff_bound_valuation_ring_transcendental_bounds factorization_cond a2_bound h_factor_eq obtain_witness_2 hH hH j
    nlinarith
  · rw [eval₂_add, eval₂_mul, eval₂_mul, ← he₁, ← he₂, eval₂_C, eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

lemma height_bivariate_poly_product_coeff_bound {A₁ A₂ : F[X][X]} {g : ℕ} {H : ℝ} (hA₁ : bounded_bivariate_polynomial A₁ g)
    (hA₂ : bounded_bivariate_polynomial A₂ g) (h_second_4 : ∀ i j, ht ((A₁.coeff i).coeff j) ≤ H)
    (h_split_3 : ∀ i j, ht ((A₂.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) (i j : ℕ) :
    ht (((A₁ * A₂).coeff i).coeff j) ≤
      Real.log (2 * g + 1) + (2 * g + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) := by
  obtain ⟨l_pos, -⟩ := log_odd_nat_bound g
  have hR : 0 ≤ Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := by positivity
  by_cases hi : i ≤ 2 * g
  · have log_height_bound_2 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
        ht ((A₁.coeff x.1 * A₂.coeff x.2).coeff j) ≤
          Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := fun x _ =>
      height_poly_product_coeff_bound_valuation_ring_transcendental_bounds (hA₁.2 x.1) (hA₂.2 x.2) (h_second_4 x.1) (h_split_3 x.2) hH hH j
    have hs := height_sum_bound_valuation_ring_transcendental_bounds _ _ log_height_bound_2
    rw [coeff_mul, finsetSum_coeff]
    refine hs.trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast (by omega : i + 1 ≤ 2 * g + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc) (mul_le_mul_of_nonneg_right hc hR)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (add_le_add hA₁.1 hA₂.1)) (by omega)), coeff_zero]
    refine ht_nonneg_at_zero.trans ?_
    positivity

lemma pred_comp_real_scalar_mul (hG : good_function_structure_probabilistic_independence_bounds G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : homogeneous_eval_membership_relation F t y g H a) (hb : homogeneous_eval_membership_relation F t y g H b) : homogeneous_eval_membership_relation F t y (G g) (G g * (1 + H)) (a * b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, factorization_cond, h_second_4, h_factor_eq, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, a2_bound, h_split_3, obtain_witness_2, he₂⟩ := hb
  obtain ⟨l_pos, hL⟩ := log_odd_nat_bound g
  obtain ⟨s1, s2⟩ := nat_pow_growth_lower_bound g
  have h_thousand_le := hG.2 g
  have total_coeff_degree : 2 * g ≤ G g := by nlinarith
  have hβ : (2 * (2 * g + 1) ^ 2 : ℝ) ≤ G g := by exact_mod_cast s1.trans h_thousand_le
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have p1 := mul_le_mul_of_nonneg_right hβ hH
  have p2 : (2 * g + 1) * Real.log (2 * g + 1) ≤ (2 * g + 1) * (2 * g) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  refine ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_mul_le.trans (by have := hA₁.1; have := hA₂.1; omega)
  · rw [coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans ?_
    have := hA₁.2 x.1; have := hA₂.2 x.2; omega
  · exact natDegree_mul_le.trans (by omega)
  · refine (height_bivariate_poly_product_coeff_bound hA₁ hA₂ h_second_4 h_split_3 hH i j).trans ?_
    have e : (2 * (g : ℝ) + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) =
        (2 * g + 1) * Real.log (2 * g + 1) + 2 * (2 * g + 1) ^ 2 * H := by ring
    rw [e]
    nlinarith
  · have h1 := height_poly_product_coeff_bound_valuation_ring_transcendental_bounds factorization_cond a2_bound h_factor_eq obtain_witness_2 hH hH j
    have q_bracket_bound : (2 * g + 1 : ℝ) ≤ (2 * g + 1) ^ 2 := by nlinarith
    have pm_identity : (2 * g + 1 : ℝ) * (H + H) ≤ 2 * (2 * g + 1) ^ 2 * H := by nlinarith
    nlinarith
  · rw [eval₂_mul, ← he₁, ← he₂]
    simp only [map_mul]
    ring

lemma composition_approximation_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {B : F[X]} {V : F[X][X]}
    {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (alg_elem_in_bot_over_alg_closed : g ≤ c) (h_l1_norm_height : B.natDegree ≤ g)
    (h_m_bound : ∀ j, ht (B.coeff j) ≤ H) (hV : poly_height_bound_heights_valuations_kahler_2 V c (c * (1 + H))) :
    poly_height_bound_heights_valuations_kahler_2 (C B * V) (G c) (G c * (1 + H)) := by
  have house_pow_le_pow_house : (2 * c + 1) * (c + 2) ≤ G c := by
    refine le_trans ?_ (hG.2 c)
    have h1 : 2 * c + 1 ≤ (c + 2) ^ (c + 1) := by
      rcases c with _ | c
      · simp
      · have : (c + 1 + 2) ^ 2 ≤ (c + 1 + 2) ^ (c + 1 + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    calc (2 * c + 1) * (c + 2) ≤ (c + 2) ^ (c + 1) * (c + 2) := Nat.mul_le_mul_right _ h1
      _ = (c + 2) ^ (c + 2) := by ring
  have power_series_homogenized_eval : 2 * c ≤ G c := le_trans (by nlinarith) house_pow_le_pow_house
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hV.1.1.trans (by omega))
  · rw [coeff_C_mul]
    exact (natDegree_mul_le).trans (by have := hV.1.2 i; omega)
  · rw [coeff_C_mul]
    have h_min_spec : (0 : ℝ) ≤ G c * (1 + H) := by positivity
    by_cases hj : g + c < j
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le) (by have := hV.1.2 i; omega))]
      have := ht_natCast_le (F := F) 0
      simp only [Nat.cast_zero, Real.log_zero] at this
      linarith
    · replace hj := not_lt.mp hj
      rw [coeff_mul]
      refine (height_sum_bound_nat_index _ _).trans ?_
      have log_height_bound_2 : ∀ x : ℕ × ℕ,
          ht (B.coeff x.1 * (V.coeff i).coeff x.2) ≤ H + c * (1 + H) := fun x =>
        (ht_mul_le_add_integral_point_heights _ _).trans (add_le_add (h_m_bound _) (hV.2 _ _))
      refine (add_le_add le_rfl (Finset.sum_le_sum fun x _ => log_height_bound_2 x)).trans ?_
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * c + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * c + 1)
      have nonvanishing_log_representation : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
        have := Real.log_le_sub_one_of_pos (x := ((j + 1 : ℕ) : ℝ)) (by positivity)
        linarith
      have h_house_pow_le : ((2 * c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) ≤ G c := by exact_mod_cast house_pow_le_pow_house
      push_cast at h_house_pow_le hj1 nonvanishing_log_representation ⊢
      have hc : (0 : ℝ) ≤ c := by positivity
      have e1 : Real.log (↑j + 1) + (↑j + 1) * (H + ↑c * (1 + H)) ≤
          (↑j + 1) * ((1 + c) * (1 + H)) := by nlinarith
      have e2 : (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * (c + 2) * (1 + H) := by
        have : (1 + (c : ℝ)) ≤ c + 2 := by linarith
        have identity_in_h : (0 : ℝ) ≤ 1 + H := by linarith
        calc (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * ((c + 2) * (1 + H)) := by
              apply mul_le_mul hj1 (mul_le_mul_of_nonneg_right this identity_in_h) (by positivity)
                (by positivity)
          _ = (2 * c + 1) * (c + 2) * (1 + H) := by ring
      have eval_rename_sum_inr_eq_aeval_map : (2 * (c : ℝ) + 1) * (c + 2) * (1 + H) ≤ G c * (1 + H) :=
        mul_le_mul_of_nonneg_right h_house_pow_le (by linarith)
      linarith

lemma approximation_inverse_bound (hG : good_function_structure_probabilistic_independence_bounds G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : entropy_axioms_full P t y)
    (hP : bounded_bivariate_polynomial P g) (h_height_bound_15 : max_coeff_nat_abs P ≤ H) {a : K} (ha : homogeneous_eval_membership_relation F t y g H a) :
    homogeneous_eval_membership_relation F t y (G^[4] g) (G^[4] g * (1 + H)) a⁻¹ := by
  have hH : 0 ≤ H := (coeff_height_le_bound P 0 0).1.trans h_height_bound_15
  have hc0 : (0 : ℝ) ≤ G^[4] g * (1 + H) := by positivity
  have hz : ht (0 : F) ≤ 0 := by
    have := ht_natCast_le (F := F) 0
    simpa using this
  have ho : ht (1 : F) ≤ 0 := by
    have := ht_natCast_le (F := F) 1
    simpa using this
  have mono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    (growth_hierarchy_axioms_holds G hG).2.2.2.1 i j g g hij le_rfl
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := ha
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, fun i j => ?_, fun j => ?_,
      by simp⟩
    · simpa using hz.trans hc0
    · rw [coeff_one]
      split_ifs
      · exact ho.trans hc0
      · exact hz.trans hc0
  · have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
    have h_poly_coeff_nonneg : eval_poly_in_poly t y A ≠ 0 := by
      rw [eval_poly_in_poly, ← he]
      exact mul_ne_zero hBt ha0
    have hPs : poly_height_bound_heights_valuations_kahler_2 P g H := ⟨hP, fun i j => (coeff_height_le_bound P i j).2.trans h_height_bound_15⟩
    have hAs : poly_height_bound_heights_valuations_kahler_2 A g H := ⟨hA, h_remaining_5⟩
    obtain ⟨V, R, hR, hV, cone_element_from_finset, dvr_unique⟩ := cramer_derivation hG hM hPs hAs hH h_poly_coeff_nonneg
    have im_lower_bound_relaxation : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    have key := composition_approximation_bound hG hH (mono 0 3 (by norm_num)) h_l1_norm_height h_m_bound hV
    rw [← im_lower_bound_relaxation] at key
    have h_has_fderiv : R.natDegree ≤ G^[3] g := by simpa using cone_element_from_finset.1.2 0
    have h_iterate_bound : ((G^[3] g : ℕ) : ℝ) * (1 + H) ≤ G^[4] g * (1 + H) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mono 3 4 (by norm_num)) (by linarith)
    refine ⟨C B * V, R, hR, key.1, h_has_fderiv.trans (mono 3 4 (by norm_num)), key.2,
      fun j => ?_, ?_⟩
    · have := cone_element_from_finset.2 0 j
      simp only [coeff_C_zero] at this
      exact this.trans h_iterate_bound
    · have h_eval_resultant_eq : eval_poly_in_poly t y V * (aeval t B * a) = aeval t R := by rw [he]; exact dvr_unique
      rw [eval₂_mul, eval₂_C]
      change aeval t R * a⁻¹ = aeval t B * eval_poly_in_poly t y V
      rw [← h_eval_resultant_eq]
      field_simp

def derivative_map_bivariate (A : F[X][X]) : F[X][X] := A.sum fun n c => monomial n (derivative c)

omit [NumberField F] in
lemma derivative_map_additive_valuation_ring_transcendental_bounds (A B : F[X][X]) :
    derivative_map_bivariate (A + B) = derivative_map_bivariate A + derivative_map_bivariate B := by
  unfold derivative_map_bivariate
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

omit [NumberField F] in
lemma derivative_map_monomial_valuation_ring_transcendental_bounds (n : ℕ) (c : F[X]) :
    derivative_map_bivariate (monomial n c) = monomial n (derivative c) := by
  unfold derivative_map_bivariate
  exact Polynomial.sum_monomial_index _ _ (by simp)

omit [NumberField F] in
lemma derivative_map_coeff (A : F[X][X]) (i : ℕ) :
    (derivative_map_bivariate A).coeff i = derivative (A.coeff i) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_map_additive_valuation_ring_transcendental_bounds, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n c =>
    rw [derivative_map_monomial_valuation_ring_transcendental_bounds, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

omit [NumberField F] in
lemma derivation_evaluation_chain_rule {D : Derivation F K K} {t y : K} (hD : D t = 1) (A : F[X][X]) :
    D (eval_poly_in_poly t y A) =
      eval_poly_in_poly t y (derivative_map_bivariate A) + eval_poly_in_poly t y (derivative A) * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_poly_in_poly, eval₂_add, map_add, derivative_map_additive_valuation_ring_transcendental_bounds] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n c =>
    simp only [eval_poly_in_poly, derivative_map_monomial_valuation_ring_transcendental_bounds, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Derivation.map_aeval, hD, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [NumberField F] in
lemma implicit_derivative_identity {P : F[X][X]} {D : Derivation F K K} {t y : K}
    (hM : entropy_axioms_full P t y) (hD : D t = 1) :
    D y * eval_poly_in_poly t y (derivative P) = -eval_poly_in_poly t y (derivative_map_bivariate P) := by
  have h0 : eval_poly_in_poly t y P = 0 := hM.root
  have := derivation_evaluation_chain_rule (D := D) (y := y) hD P
  rw [h0, map_zero] at this
  linear_combination -this

lemma height_of_zero_valuation_ring_transcendental_bounds : ht (0 : F) = 0 := by
  simp [diophantine_approximation_height_bounds.ht]

lemma height_mul_succ_bound {c : F} {i d : ℕ} {h : ℝ} (hc : ht c ≤ h) (h0 : 0 ≤ h)
    (hcz : d < i + 1 → c = 0) : ht (c * ((i : F) + 1)) ≤ Real.log (d + 1) + h := by
  by_cases hi : i + 1 ≤ d
  · have h1 : ht ((i : F) + 1) ≤ Real.log ((i : ℝ) + 1) := by
      have := ht_natCast_le (F := F) (i + 1); push_cast at this; exact this
    have hl : Real.log ((i : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i + 1 ≤ d + 1))
    linarith [ht_mul_le_add_integral_point_heights c ((i : F) + 1)]
  · rw [hcz (by omega), zero_mul, height_of_zero_valuation_ring_transcendental_bounds]
    have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    linarith

lemma derivative_height_bound_valuation_ring_transcendental_bounds {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : poly_height_bound_heights_valuations_kahler_2 X d h) (h0 : 0 ≤ h) :
    poly_height_bound_heights_valuations_kahler_2 (derivative X) d (Real.log (d + 1) + h) := by
  have e : ∀ i : ℕ, ((i : F[X]) + 1) = C ((i : F) + 1) := fun i => by simp
  refine ⟨⟨(natDegree_derivative_le X).trans (by have := hX.1.1; omega), fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_derivative, e]
    exact (natDegree_mul_C_le _ _).trans (hX.1.2 (i + 1))
  · rw [coeff_derivative, e, coeff_mul_C]
    refine height_mul_succ_bound (hX.2 (i + 1) j) h0 fun hi => ?_
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 hi), coeff_zero]

lemma integral_height_bound_valuation_ring_transcendental_bounds {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : poly_height_bound_heights_valuations_kahler_2 X d h)
    (h0 : 0 ≤ h) : poly_height_bound_heights_valuations_kahler_2 (derivative_map_bivariate X) d (Real.log (d + 1) + h) := by
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [derivative_map_coeff,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 (by exact_mod_cast hi)), derivative_zero]
  · rw [derivative_map_coeff]
    exact (natDegree_derivative_le _).trans (by have := hX.1.2 i; omega)
  · rw [derivative_map_coeff, coeff_derivative]
    refine height_mul_succ_bound (hX.2 i (j + 1)) h0 fun hj => ?_
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hX.1.2 i) hj)

lemma coeff_derivative_height_bound {B : F[X]} {d : ℕ} {h : ℝ} (hB : B.natDegree ≤ d)
    (hh : ∀ j, ht (B.coeff j) ≤ h) (h0 : 0 ≤ h) :
    poly_height_bound_heights_valuations_kahler_2 (C (derivative B)) d (Real.log (d + 1) + h) := by
  refine coeff_bound_implies_height_bound_valuation_ring_transcendental_bounds ((natDegree_derivative_le B).trans (by omega)) (fun j => ?_)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
        linarith)
  rw [coeff_derivative]
  exact height_mul_succ_bound (hh (j + 1)) h0 fun hj => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hj)

lemma height_bound_iterate_one (hG : good_function_structure_probabilistic_independence_bounds G) {X : F[X][X]} {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : poly_height_bound_heights_valuations_kahler_2 X g (Real.log (g + 1) + H)) : poly_height_bound_heights_valuations_kahler_2 X (G^[1] g) (G^[1] g * (1 + H)) := by
  have h1 : g + 1 ≤ G^[1] g := by simpa using (growth_hierarchy_axioms_holds G hG).1 g
  have h1r : (g : ℝ) + 1 ≤ G^[1] g := by exact_mod_cast h1
  refine hX.mono (by omega) ?_
  have hl : Real.log (g + 1) ≤ g := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity); linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1r) (by linarith : (0 : ℝ) ≤ 1 + H),
    mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) hH]

lemma height_bound_iterate_monotone (hG : good_function_structure_probabilistic_independence_bounds G) {X : F[X][X]} {g k k' : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ k') (hX : poly_height_bound_heights_valuations_kahler_2 X (G^[k] g) (G^[k] g * (1 + H))) :
    poly_height_bound_heights_valuations_kahler_2 X (G^[k'] g) (G^[k'] g * (1 + H)) := by
  have hm : G^[k] g ≤ G^[k'] g := (growth_hierarchy_axioms_holds G hG).2.2.2.1 k k' g g hk le_rfl
  refine hX.mono hm ?_
  have : (G^[k] g : ℝ) ≤ G^[k'] g := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right this (by linarith)

lemma height_bound_iterate_succ (hG : good_function_structure_probabilistic_independence_bounds G) {X : F[X][X]} {g k j : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hkj : k < j) (hX : poly_height_bound_heights_valuations_kahler_2 X (G^[j] g) (G^[j] g * (1 + G^[k] g * (1 + H)))) :
    poly_height_bound_heights_valuations_kahler_2 X (G^[j + 1] g) (G^[j + 1] g * (1 + H)) := by
  have interleaved_element_construction := growth_hierarchy_axioms_holds G hG
  have hj : G^[j] g ≤ G^[j + 1] g := interleaved_element_construction.2.2.2.1 j (j + 1) g g (by omega) le_rfl
  have hk : G^[k] g + 1 ≤ G^[j] g := by
    have h1 : G^[k] g < G (G^[k] g) := interleaved_element_construction.1 _
    have h2 : G (G^[k] g) ≤ G^[j] g := by
      rw [← Function.iterate_succ_apply' G k g]
      exact interleaved_element_construction.2.2.2.1 (k + 1) j g g hkj le_rfl
    omega
  have hsq : G^[j] g * G^[j] g ≤ G^[j + 1] g := (interleaved_element_construction.2.2.2.2.1 j g _ _ le_rfl le_rfl).2.1
  refine hX.mono hj ?_
  have h_k_le_d : (G^[k] g : ℝ) + 1 ≤ G^[j] g := by exact_mod_cast hk
  have h_sq_le_iter : (G^[j] g : ℝ) * G^[j] g ≤ G^[j + 1] g := by exact_mod_cast hsq
  have l_pos : (0 : ℝ) ≤ G^[k] g := Nat.cast_nonneg _
  have h_null_space_bound : (0 : ℝ) ≤ G^[j] g := Nat.cast_nonneg _
  calc (G^[j] g : ℝ) * (1 + G^[k] g * (1 + H))
      ≤ G^[j] g * ((G^[k] g + 1) * (1 + H)) := by gcongr; nlinarith
    _ ≤ G^[j] g * (G^[j] g * (1 + H)) := by gcongr
    _ ≤ G^[j + 1] g * (1 + H) := by rw [← mul_assoc]; gcongr

lemma height_bound_product_valuation_ring_transcendental_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : poly_height_bound_heights_valuations_kahler_2 X (G^[k] g) (G^[k] g * (1 + H))) (hY : poly_height_bound_heights_valuations_kahler_2 Y (G^[k] g) (G^[k] g * (1 + H))) :
    poly_height_bound_heights_valuations_kahler_2 (X * Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := height_bound_multiplication_valuation_ring_transcendental_bounds hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact height_bound_iterate_succ hG hH (Nat.lt_succ_self k) this

lemma height_bound_sum_valuation_ring_transcendental_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : poly_height_bound_heights_valuations_kahler_2 X (G^[k] g) (G^[k] g * (1 + H))) (hY : poly_height_bound_heights_valuations_kahler_2 Y (G^[k] g) (G^[k] g * (1 + H))) :
    poly_height_bound_heights_valuations_kahler_2 (X + Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := height_bound_addition_valuation_ring_transcendental_bounds hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact height_bound_iterate_succ hG hH (Nat.lt_succ_self k) this

lemma derivation_valuation_bound_valuation_ring_transcendental_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : entropy_axioms_full P t y)
    (hP : bounded_bivariate_polynomial P g) (h_height_bound_15 : max_coeff_nat_abs P ≤ H) {D : Derivation F K K} (hD : D t = 1) {a : K}
    (ha : homogeneous_eval_membership_relation F t y g H a) : homogeneous_eval_membership_relation F t y (G^[12] g) (G^[12] g * (1 + H)) (D a) := by
  obtain ⟨A, B, hB, normalized_cross_term, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := ha
  have hH : 0 ≤ H := (coeff_height_le_bound P 0 0).1.trans h_height_bound_15
  have hPs : poly_height_bound_heights_valuations_kahler_2 P g H := ⟨hP, fun i j => (coeff_height_le_bound P i j).2.trans h_height_bound_15⟩
  have hAs : poly_height_bound_heights_valuations_kahler_2 A g H := ⟨normalized_cross_term, h_remaining_5⟩
  have hBs : poly_height_bound_heights_valuations_kahler_2 (C B) g H := coeff_bound_implies_height_bound_valuation_ring_transcendental_bounds h_l1_norm_height h_m_bound hH
  have nonvanishing_log_representation : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  have base : ∀ {X : F[X][X]}, poly_height_bound_heights_valuations_kahler_2 X g H → poly_height_bound_heights_valuations_kahler_2 X (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => height_bound_iterate_one hG hH (hX.mono le_rfl (by linarith))
  have imaginary_part_det : ∀ {X : F[X][X]}, poly_height_bound_heights_valuations_kahler_2 X g H →
      poly_height_bound_heights_valuations_kahler_2 (derivative X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => height_bound_iterate_one hG hH (derivative_height_bound_valuation_ring_transcendental_bounds hX hH)
  have formal_derivative_coeffwise : ∀ {X : F[X][X]}, poly_height_bound_heights_valuations_kahler_2 X g H →
      poly_height_bound_heights_valuations_kahler_2 (derivative_map_bivariate X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => height_bound_iterate_one hG hH (integral_height_bound_valuation_ring_transcendental_bounds hX hH)
  have hB' : poly_height_bound_heights_valuations_kahler_2 (C (derivative B)) (G^[1] g) (G^[1] g * (1 + H)) :=
    height_bound_iterate_one hG hH (coeff_derivative_height_bound h_l1_norm_height h_m_bound hH)
  have matrix_modular_reduction_p_adic : poly_height_bound_heights_valuations_kahler_2 (derivative P * derivative_map_bivariate A) (G^[3] g) (G^[3] g * (1 + H)) :=
    height_bound_product_valuation_ring_transcendental_bounds hG hH (imaginary_part_det hPs) (formal_derivative_coeffwise hAs)
  have valuation_dependent_determinant : poly_height_bound_heights_valuations_kahler_2 (derivative A * derivative_map_bivariate P) (G^[3] g) (G^[3] g * (1 + H)) :=
    height_bound_product_valuation_ring_transcendental_bounds hG hH (imaginary_part_det hAs) (formal_derivative_coeffwise hPs)
  have normalized_projection_continuity : poly_height_bound_heights_valuations_kahler_2 (derivative P * derivative_map_bivariate A + -(derivative A * derivative_map_bivariate P))
      (G^[5] g) (G^[5] g * (1 + H)) := height_bound_sum_valuation_ring_transcendental_bounds hG hH matrix_modular_reduction_p_adic (height_bound_negation_valuation_ring_transcendental_bounds valuation_dependent_determinant)
  have zeta_theta_valuation_subring : poly_height_bound_heights_valuations_kahler_2 (C B * (derivative P * derivative_map_bivariate A +
      -(derivative A * derivative_map_bivariate P))) (G^[7] g) (G^[7] g * (1 + H)) :=
    height_bound_product_valuation_ring_transcendental_bounds hG hH (height_bound_iterate_monotone hG hH (by norm_num) (base hBs)) normalized_projection_continuity
  have valuation_embedding_norm_bounds : poly_height_bound_heights_valuations_kahler_2 (derivative P * A) (G^[3] g) (G^[3] g * (1 + H)) :=
    height_bound_product_valuation_ring_transcendental_bounds hG hH (imaginary_part_det hPs) (base hAs)
  have Box_g6_eval : poly_height_bound_heights_valuations_kahler_2 (C (derivative B) * (derivative P * A)) (G^[5] g) (G^[5] g * (1 + H)) :=
    height_bound_product_valuation_ring_transcendental_bounds hG hH (height_bound_iterate_monotone hG hH (by norm_num) hB') valuation_embedding_norm_bounds
  have hN : poly_height_bound_heights_valuations_kahler_2 (C B * (derivative P * derivative_map_bivariate A +
      -(derivative A * derivative_map_bivariate P)) + -(C (derivative B) * (derivative P * A)))
      (G^[9] g) (G^[9] g * (1 + H)) :=
    height_bound_sum_valuation_ring_transcendental_bounds hG hH zeta_theta_valuation_subring (height_bound_negation_valuation_ring_transcendental_bounds (height_bound_iterate_monotone hG hH (by norm_num) Box_g6_eval))
  have M0 : poly_height_bound_heights_valuations_kahler_2 (C B * C B) (G^[1] g) (G^[1] g * (1 + H)) := by
    simpa using height_bound_multiplication_valuation_ring_transcendental_bounds hG hBs hBs hH
  have hMs : poly_height_bound_heights_valuations_kahler_2 (C B * C B * derivative P) (G^[3] g) (G^[3] g * (1 + H)) :=
    height_bound_product_valuation_ring_transcendental_bounds hG hH M0 (imaginary_part_det hPs)
  have h_theta : poly_height_bound_heights_valuations_kahler_2 P (G^[3] g) (G^[3] g * (1 + H)) :=
    height_bound_iterate_monotone hG hH (by norm_num) (base hPs)
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : ∀ X Y : F[X][X], eval_poly_in_poly t y (X * Y) = eval_poly_in_poly t y X * eval_poly_in_poly t y Y :=
    fun X Y => eval₂_mul _ _
  have eA : ∀ X Y : F[X][X], eval_poly_in_poly t y (X + Y) = eval_poly_in_poly t y X + eval_poly_in_poly t y Y :=
    fun X Y => eval₂_add _ _
  have denominator_bound_bound_expression_positivity : ∀ X : F[X][X], eval_poly_in_poly t y (-X) = -eval_poly_in_poly t y X := fun X => by simp only [eval_poly_in_poly, eval₂_neg]
  have inverse_twelve_k_sq : ∀ Z : F[X], eval_poly_in_poly t y (C Z) = aeval t Z := fun Z => eval₂_C _ _
  have corollary_Q : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
  have p_minus_y_bound : eval_poly_in_poly t y (derivative P) ≠ 0 := derivative_nonzero_at_minimal_poly hM
  have omega1_relation : eval_poly_in_poly t y (C B * C B * derivative P) ≠ 0 := by
    rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, inverse_twelve_k_sq]; exact mul_ne_zero (mul_ne_zero corollary_Q corollary_Q) p_minus_y_bound
  obtain ⟨V, R, hR, hVs, hRs, h_diff_on_entries⟩ := cramer_derivation hG hM h_theta hMs (by positivity) omega1_relation
  rw [← Function.iterate_add_apply] at hVs hRs
  have h_apply_6 := height_bound_iterate_succ hG hH (by norm_num : 3 < 3 + 3) hVs
  have h_sum_bound_16 := height_bound_iterate_succ hG hH (by norm_num : 3 < 3 + 3) hRs
  have power_bound_g_le_iterate : poly_height_bound_heights_valuations_kahler_2 V (G^[9] g) (G^[9] g * (1 + H)) := height_bound_iterate_monotone hG hH (by norm_num) h_apply_6
  have h_disj_property := height_bound_product_valuation_ring_transcendental_bounds hG hH power_bound_g_le_iterate hN
  have iterate_height_bound := height_bound_iterate_monotone hG hH (by norm_num : 9 + 2 ≤ 12) h_disj_property
  have h_model_bounded_2 : poly_height_bound_heights_valuations_kahler_2 (C R) (G^[12] g) (G^[12] g * (1 + H)) :=
    height_bound_iterate_monotone hG hH (by norm_num) h_sum_bound_16
  refine ⟨_, R, hR, iterate_height_bound.1, by simpa using h_model_bounded_2.1.2 0, iterate_height_bound.2, fun j => by simpa using h_model_bounded_2.2 0 j, ?_⟩
  change aeval t B * a = eval_poly_in_poly t y A at he
  have h2 := congrArg D he
  rw [Derivation.leibniz, Derivation.map_aeval, hD, derivation_evaluation_chain_rule hD] at h2
  have h3 := implicit_derivative_identity (D := D) hM hD
  change aeval t R * D a = eval_poly_in_poly t y _
  rw [← h_diff_on_entries]
  simp only [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, eA, denominator_bound_bound_expression_positivity, inverse_twelve_k_sq, smul_eq_mul, mul_one] at h2 h3 ⊢
  linear_combination (eval_poly_in_poly t y V * aeval t B * eval_poly_in_poly t y (derivative P)) * h2
    - (eval_poly_in_poly t y V * aeval t (derivative B) * eval_poly_in_poly t y (derivative P)) * he
    + (eval_poly_in_poly t y V * aeval t B * eval_poly_in_poly t y (derivative A)) * h3

end valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds
