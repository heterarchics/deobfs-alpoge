import Mathlib

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.bounded_coefficient_nonarchimedean_bounds

open PowerSeries

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ}

private theorem nonarchimedean_sum_bound_bounded_coefficient_nonarchimedean_bounds (frame_derivative_formula : IsNonarchimedean v) {α : Type} (s : Finset α) (g : α → E) {t c : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hg : ∀ i ∈ s, v (g i) * t ≤ c) : v (∑ i ∈ s, g i) * t ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    calc v (g j + ∑ i ∈ s, g i) * t ≤ max (v (g j)) (v (∑ i ∈ s, g i)) * t :=
          mul_le_mul_of_nonneg_right (frame_derivative_formula _ _) ht
      _ ≤ c := by
        rw [max_mul_of_nonneg _ _ ht]
        exact max_le (hg j (Finset.mem_insert_self j s)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem nonarchimedean_difference_bound (frame_derivative_formula : IsNonarchimedean v) {x y : E} {t c : ℝ} (ht : 0 ≤ t)
    (hx : v x * t ≤ c) (hy : v y * t ≤ c) : v (x - y) * t ≤ c := by
  rw [sub_eq_add_neg]
  calc v (x + -y) * t ≤ max (v x) (v (-y)) * t := mul_le_mul_of_nonneg_right (frame_derivative_formula _ _) ht
    _ ≤ c := by
      rw [max_mul_of_nonneg _ _ ht, AbsoluteValue.map_neg]
      exact max_le hx hy

private theorem coeff_one_is_zero {k : ℕ} (hk : 0 < k) : coeff k (1 : PowerSeries E) = 0 := by
  rw [coeff_one]
  simp [hk.ne']

private def bounded_coefficient_pred (v : AbsoluteValue E ℝ) (r c : ℝ) (W : ℕ) (q : PowerSeries E) : Prop :=
  ∀ k ≤ W, v (coeff k q) * r ^ k ≤ c

private theorem bounded_coefficient_pred.add (frame_derivative_formula : IsNonarchimedean v) {r c : ℝ} {W : ℕ} {p q : PowerSeries E} (hr : 0 ≤ r)
    (hp : bounded_coefficient_pred v r c W p) (hq : bounded_coefficient_pred v r c W q) : bounded_coefficient_pred v r c W (p + q) := by
  intro k hk
  rw [map_add]
  calc v (coeff k p + coeff k q) * r ^ k ≤ max (v (coeff k p)) (v (coeff k q)) * r ^ k :=
        mul_le_mul_of_nonneg_right (frame_derivative_formula _ _) (pow_nonneg hr k)
    _ ≤ c := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg hr k)]
      exact max_le (hp k hk) (hq k hk)

private theorem bounded_coefficient_pred.sub_2 (frame_derivative_formula : IsNonarchimedean v) {r c : ℝ} {W : ℕ} {p q : PowerSeries E} (hr : 0 ≤ r)
    (hp : bounded_coefficient_pred v r c W p) (hq : bounded_coefficient_pred v r c W q) : bounded_coefficient_pred v r c W (p - q) := by
  rw [sub_eq_add_neg]
  refine hp.add frame_derivative_formula hr fun k hk => ?_
  rw [map_neg, AbsoluteValue.map_neg]
  exact hq k hk

private theorem bounded_coefficient_pred.mono {r c d : ℝ} {W : ℕ} {q : PowerSeries E} (hq : bounded_coefficient_pred v r c W q)
    (hcd : c ≤ d) : bounded_coefficient_pred v r d W q :=
  fun k hk => (hq k hk).trans hcd

private theorem bounded_coefficient_pred.growth_bound_finset_sum (frame_derivative_formula : IsNonarchimedean v) {r c : ℝ} {W : ℕ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    {α : Type} (s : Finset α) (g : α → PowerSeries E) (hg : ∀ i ∈ s, bounded_coefficient_pred v r c W (g i)) :
    bounded_coefficient_pred v r c W (∑ i ∈ s, g i) := by
  intro k hk
  rw [map_sum]
  exact nonarchimedean_sum_bound_bounded_coefficient_nonarchimedean_bounds frame_derivative_formula s _ (pow_nonneg hr k) hc fun i hi => hg i hi k hk

private theorem bounded_coefficient_pred.multiset_nil {r : ℝ} {W : ℕ} : bounded_coefficient_pred v r 1 W 1 := by
  intro k _
  rw [coeff_one]
  split_ifs with h
  · simp [h]
  · simp

private theorem bounded_coefficient_pred.degree_bound_smul {r c : ℝ} {W : ℕ} {q : PowerSeries E} (x : E)
    (hq : bounded_coefficient_pred v r c W q) : bounded_coefficient_pred v r (v x * c) W (C x * q) := by
  intro k hk
  rw [coeff_C_mul, map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq k hk) (v.nonneg x)

private theorem bounded_coefficient_pred.bounded_coefficient_mul_from_products (frame_derivative_formula : IsNonarchimedean v) {r c : ℝ} {K : ℕ} {p q : PowerSeries E}
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : ∀ i j, i + j ≤ K → v (coeff i p) * r ^ i * (v (coeff j q) * r ^ j) ≤ c) :
    bounded_coefficient_pred v r c K (p * q) := by
  intro k hk
  rw [coeff_mul]
  refine nonarchimedean_sum_bound_bounded_coefficient_nonarchimedean_bounds frame_derivative_formula _ _ (pow_nonneg hr k) hc fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul, ← hx, pow_add]
  calc v (coeff x.1 p) * v (coeff x.2 q) * (r ^ x.1 * r ^ x.2)
      = v (coeff x.1 p) * r ^ x.1 * (v (coeff x.2 q) * r ^ x.2) := by ring
    _ ≤ c := h x.1 x.2 (by omega)

private theorem bounded_coefficient_pred.mul (frame_derivative_formula : IsNonarchimedean v) {r c d : ℝ} {W : ℕ} {p q : PowerSeries E}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : bounded_coefficient_pred v r c W p) (hq : bounded_coefficient_pred v r d W q) :
    bounded_coefficient_pred v r (c * d) W (p * q) :=
  bounded_coefficient_pred.bounded_coefficient_mul_from_products frame_derivative_formula hr (mul_nonneg hc hd) fun i j hij =>
    mul_le_mul (hp i (by omega)) (hq j (by omega)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j)) hc

private theorem bounded_coefficient_pred.pow (frame_derivative_formula : IsNonarchimedean v) {r : ℝ} {W : ℕ} {p : PowerSeries E} (hr : 0 ≤ r)
    (hp : bounded_coefficient_pred v r 1 W p) (n : ℕ) : bounded_coefficient_pred v r 1 W (p ^ n) := by
  induction n with
  | zero => simpa using (bounded_coefficient_pred.multiset_nil (v := v) (r := r) (W := W))
  | succ n ih => simpa [pow_succ] using ih.mul frame_derivative_formula hr zero_le_one zero_le_one hp

private theorem bounded_coefficient_pred.power_series_product_bound (frame_derivative_formula : IsNonarchimedean v) {r c d : ℝ} {W : ℕ}
    {p q : PowerSeries E} (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp0 : constantCoeff p = 0)
    (zero_character_bounded_denominator : constantCoeff q = 0) (hp : bounded_coefficient_pred v r c W p) (hq : bounded_coefficient_pred v r d W q) :
    bounded_coefficient_pred v r (c * d) (W + 1) (p * q) := by
  refine bounded_coefficient_pred.bounded_coefficient_mul_from_products frame_derivative_formula hr (mul_nonneg hc hd) fun i j hij => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [coeff_zero_eq_constantCoeff_apply, hp0]
    simp only [map_zero, zero_mul]
    exact mul_nonneg hc hd
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [coeff_zero_eq_constantCoeff_apply, zero_character_bounded_denominator]
    simp only [map_zero, zero_mul, mul_zero]
    exact mul_nonneg hc hd
  exact mul_le_mul (hp i (by omega)) (hq j (by omega)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j)) hc

private theorem bounded_coefficient_pred.bounded_X_pow_mul {r c : ℝ} {W w : ℕ} {q : PowerSeries E} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hw : 1 ≤ w) (hq : bounded_coefficient_pred v r c W q) : bounded_coefficient_pred v r (r ^ w * c) (W + 1) (X ^ w * q) := by
  intro k hk
  rw [coeff_X_pow_mul']
  split_ifs with hwk
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + w := ⟨k - w, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]
    calc v (coeff j q) * (r ^ j * r ^ w) = r ^ w * (v (coeff j q) * r ^ j) := by ring
      _ ≤ r ^ w * c := mul_le_mul_of_nonneg_left (hq j (by omega)) (pow_nonneg hr w)
  · simp only [map_zero, zero_mul]
    exact mul_nonneg (pow_nonneg hr w) hc

private theorem bounded_coefficient_pred.power_sub_one_bound (frame_derivative_formula : IsNonarchimedean v) {r c : ℝ} {W : ℕ} {p : PowerSeries E}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hp1 : bounded_coefficient_pred v r c W (p - 1)) (hp : bounded_coefficient_pred v r 1 W p) (n : ℕ) :
    bounded_coefficient_pred v r c W (p ^ n - 1) := by
  induction n with
  | zero =>
    intro k _
    simpa using hc
  | succ n ih =>
    have h := ((ih.mul frame_derivative_formula hr hc zero_le_one hp).mono (mul_one c).le).add frame_derivative_formula hr hp1
    convert h using 1
    ring

theorem coeff_Z_bound_from_relation {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (log_height_nonneg_4 : PowerSeries.constantCoeff Y = 1) (h_z_nonneg : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (morphism_evaluation_at_points : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k)
    (frame_derivative_formula : IsNonarchimedean v) (ha : (a : E) ≠ 0) (k : ℕ) : v (PowerSeries.coeff k Z) * v (a : E) ^ (2 * k) ≤ B ^ k := by
  classical
  have hα0 : 0 < v (a : E) := v.pos ha
  have hα1 : v (a : E) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) frame_derivative_formula
  set α := v (a : E) with h_alpha_def
  have hρ : 0 ≤ B⁻¹ := inv_nonneg.2 hB.le
  have hb_cast_k : ∀ k : ℕ, B ^ k * B⁻¹ ^ k = 1 := fun k => by
    rw [← mul_pow, mul_inv_cancel₀ hB.ne', one_pow]
  have bounded_coeff_pred : ∀ W, bounded_coefficient_pred v B⁻¹ 1 W Y := fun W k _ => by
    calc v (coeff k Y) * B⁻¹ ^ k ≤ B ^ k * B⁻¹ ^ k := mul_le_mul_of_nonneg_right (hY k) (pow_nonneg hρ k)
      _ = 1 := hb_cast_k k
  have h_bounded_coeff_2 : bounded_coefficient_pred v B⁻¹ 1 (a * b) Z := fun k hk => by
    calc v (coeff k Z) * B⁻¹ ^ k ≤ B ^ k * B⁻¹ ^ k := mul_le_mul_of_nonneg_right (morphism_evaluation_at_points k hk) (pow_nonneg hρ k)
      _ = 1 := hb_cast_k k
  set P : ι → PowerSeries E := fun i => Y ^ e i * Z ^ f i with h_p_def_4
  have hP0 : ∀ i, constantCoeff (P i) = 1 := fun i => by simp [h_p_def_4, log_height_nonneg_4, h_z_nonneg]
  have aeval_transfer_eq_zero : ∀ i, bounded_coefficient_pred v B⁻¹ 1 (a * b) (P i - 1) := fun i => by
    have := ((bounded_coeff_pred (a * b)).pow frame_derivative_formula hρ (e i)).mul frame_derivative_formula hρ zero_le_one zero_le_one (h_bounded_coeff_2.pow frame_derivative_formula hρ (f i))
    rw [mul_one] at this
    exact this.sub_2 frame_derivative_formula hρ bounded_coefficient_pred.multiset_nil
  have h_continuous_on_10 : bounded_coefficient_pred v B⁻¹ 1 (a * b) (Y ^ b - Z ^ a) :=
    ((bounded_coeff_pred (a * b)).pow frame_derivative_formula hρ b).sub_2 frame_derivative_formula hρ (h_bounded_coeff_2.pow frame_derivative_formula hρ a)
  have hsplit : ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i =
      ∑ i ∈ L, C (h i) * X ^ w i + ∑ i ∈ L, C (h i) * (X ^ w i * (P i - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h_p_def_4]
    ring
  have hG : Y ^ b - Z ^ a = ∑ i ∈ L, C (h i) * X ^ w i + ∑ i ∈ L, C (h i) * (X ^ w i * (P i - 1)) := by
    rw [← hsplit]
    linear_combination -hrel
  have hh : ∀ i ∈ L, v (h i) * B⁻¹ ^ w i ≤ 1 := by
    have key : ∀ n, ∀ i ∈ L, w i = n → v (h i) * B⁻¹ ^ w i ≤ 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro i hi opaque_X_property_from_group_data
      have hn : n ≤ a * b := opaque_X_property_from_group_data ▸ (hw i hi).2
      have hcoeff : coeff n (Y ^ b - Z ^ a) = h i + ∑ j ∈ L, h j * coeff n (X ^ w j * (P j - 1)) := by
        rw [hG, map_add, map_sum, map_sum]
        congr 1
        · rw [Finset.sum_eq_single i]
          · rw [coeff_C_mul_X_pow]
            simp [opaque_X_property_from_group_data]
          · intro j hj hji
            have kernel_nonzero : n ≠ w j := fun hnj => hji (hinj hj hi (hnj.symm.trans opaque_X_property_from_group_data.symm))
            rw [coeff_C_mul_X_pow]
            simp [kernel_nonzero]
          · intro ik_le_jk_plus_lk
            exact absurd hi ik_le_jk_plus_lk
        · exact Finset.sum_congr rfl fun j _ => coeff_C_mul _ _ _
      have hhi : h i = coeff n (Y ^ b - Z ^ a) - ∑ j ∈ L, h j * coeff n (X ^ w j * (P j - 1)) := by
        rw [hcoeff]
        ring
      have hsum : v (∑ j ∈ L, h j * coeff n (X ^ w j * (P j - 1))) * B⁻¹ ^ n ≤ 1 := by
        refine nonarchimedean_sum_bound_bounded_coefficient_nonarchimedean_bounds frame_derivative_formula L _ (pow_nonneg hρ n) zero_le_one fun j hj => ?_
        rw [coeff_X_pow_mul']
        split_ifs with hjn
        · rcases lt_or_eq_of_le hjn with hlt | heq
          · have h1 := ih (w j) hlt j hj rfl
            have h2 := aeval_transfer_eq_zero j (n - w j) (by omega)
            have h_inv_pow_split : B⁻¹ ^ n = B⁻¹ ^ w j * B⁻¹ ^ (n - w j) := by
              rw [← pow_add, Nat.add_sub_cancel' hjn]
            rw [map_mul, h_inv_pow_split]
            calc v (h j) * v (coeff (n - w j) (P j - 1)) * (B⁻¹ ^ w j * B⁻¹ ^ (n - w j))
                = (v (h j) * B⁻¹ ^ w j) * (v (coeff (n - w j) (P j - 1)) * B⁻¹ ^ (n - w j)) := by ring
              _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
              _ = 1 := one_mul 1
          · rw [heq, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_sub, hP0, map_one, sub_self]
            simp
        · simp
      rw [hhi, opaque_X_property_from_group_data]
      exact nonarchimedean_difference_bound frame_derivative_formula (pow_nonneg hρ n) (h_continuous_on_10 n hn) hsum
    exact fun i hi => key (w i) i hi rfl
  set r := α ^ 2 * B⁻¹ with h_def_4
  have hr : 0 ≤ r := by positivity
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
  have alpha_pow_bound : ∀ k, 1 ≤ k → (α ^ 2) ^ k ≤ α ^ 2 := fun k hk =>
    pow_le_of_le_one (by positivity) hα2 (by omega)
  have hrk : ∀ k : ℕ, r ^ k = (α ^ 2) ^ k * B⁻¹ ^ k := fun k => by rw [h_def_4, mul_pow]
  have h_val_times_pow : ∀ i ∈ L, v (h i) * r ^ w i ≤ α ^ 2 := fun i hi => by
    rw [hrk]
    calc v (h i) * ((α ^ 2) ^ w i * B⁻¹ ^ w i) = (v (h i) * B⁻¹ ^ w i) * (α ^ 2) ^ w i := by ring
      _ ≤ 1 * (α ^ 2) ^ w i := mul_le_mul_of_nonneg_right (hh i hi) (by positivity)
      _ ≤ α ^ 2 := by rw [one_mul]; exact alpha_pow_bound _ (hw i hi).1
  have h_r_bound_le_qy : ∀ W, bounded_coefficient_pred v r (α ^ 2) W (Y - 1) := fun W k _ => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [coeff_zero_eq_constantCoeff_apply, map_sub, log_height_nonneg_4, map_one, sub_self]
      simp only [map_zero, zero_mul]
      positivity
    · rw [map_sub, coeff_one_is_zero hk, sub_zero, hrk]
      calc v (coeff k Y) * ((α ^ 2) ^ k * B⁻¹ ^ k) = (v (coeff k Y) * B⁻¹ ^ k) * (α ^ 2) ^ k := by ring
        _ ≤ 1 * (α ^ 2) ^ k := mul_le_mul_of_nonneg_right (bounded_coeff_pred k k le_rfl) (by positivity)
        _ ≤ α ^ 2 := by rw [one_mul]; exact alpha_pow_bound k hk
  have h_exp_neg_small : ∀ W, bounded_coefficient_pred v r 1 W Y := fun W => by
    have := ((h_r_bound_le_qy W).mono hα2).add frame_derivative_formula hr bounded_coefficient_pred.multiset_nil
    simpa using this
  have h_kappa_prop : ∀ W, bounded_coefficient_pred v r (α ^ 2) W (Y ^ b - 1) := fun W =>
    (h_r_bound_le_qy W).power_sub_one_bound frame_derivative_formula hr (by positivity) (h_exp_neg_small W) b
  set T := ∑ j ∈ Finset.range a, (Z ^ j - 1) with ht_def
  have valuation_subring_integral_2 : constantCoeff T = 0 := by simp [ht_def, h_z_nonneg]
  have fiber_product_construction : C (a : E) * (Z - 1) =
      (Y ^ b - 1) - (Z - 1) * T - ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i := by
    have hg := geom_sum_mul Z a
    have hT : T = ∑ j ∈ Finset.range a, Z ^ j - (a : PowerSeries E) := by
      rw [ht_def, Finset.sum_sub_distrib]
      simp
    rw [hT, map_natCast]
    linear_combination hg + hrel
  have hδ : ∀ W, bounded_coefficient_pred v r α W (Z - 1) := by
    intro W
    induction W with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, h_z_nonneg, map_one, sub_self]
      simp only [map_zero, zero_mul]
      positivity
    | succ W ih =>
      have hz_property : bounded_coefficient_pred v r 1 W Z := by
        have := (ih.mono hα1).add frame_derivative_formula hr bounded_coefficient_pred.multiset_nil
        simpa using this
      have h_symplectic_invariance : bounded_coefficient_pred v r α W T :=
        bounded_coefficient_pred.growth_bound_finset_sum frame_derivative_formula hr hα0.le _ _ fun j _ => ih.power_sub_one_bound frame_derivative_formula hr hα0.le hz_property j
      have delta_in_t : bounded_coefficient_pred v r (α ^ 2) (W + 1) ((Z - 1) * T) :=
        (ih.power_series_product_bound frame_derivative_formula hr hα0.le hα0.le (by simp [h_z_nonneg]) valuation_subring_integral_2 h_symplectic_invariance).mono (by rw [sq])
      have hS : bounded_coefficient_pred v r (α ^ 2) (W + 1) (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i) := by
        refine bounded_coefficient_pred.growth_bound_finset_sum frame_derivative_formula hr (by positivity) _ _ fun i hi => ?_
        have hP : bounded_coefficient_pred v r 1 W (Y ^ e i * Z ^ f i) := by
          have := ((h_exp_neg_small W).pow frame_derivative_formula hr (e i)).mul frame_derivative_formula hr zero_le_one zero_le_one (hz_property.pow frame_derivative_formula hr (f i))
          rwa [mul_one] at this
        have := (hP.bounded_X_pow_mul hr zero_le_one (hw i hi).1).degree_bound_smul (h i)
        have heq : C (h i) * X ^ w i * Y ^ e i * Z ^ f i = C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i)) := by
          ring
        rw [heq]
        exact this.mono (by rw [mul_one]; exact h_val_times_pow i hi)
      have hR := ((h_kappa_prop (W + 1)).sub_2 frame_derivative_formula hr delta_in_t).sub_2 frame_derivative_formula hr hS
      rw [← fiber_product_construction] at hR
      intro k hk
      have h1 := hR k hk
      rw [coeff_C_mul, map_mul, mul_assoc] at h1
      have h2 : α * (v (coeff k (Z - 1)) * r ^ k) ≤ α * α := by
        rw [← sq]
        exact h1
      exact le_of_mul_le_mul_left h2 hα0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [coeff_zero_eq_constantCoeff_apply, h_z_nonneg]
    simp
  · have h1 := hδ k k le_rfl
    rw [map_sub, coeff_one_is_zero hk, sub_zero] at h1
    have house_pow_le_pow_house : (α ^ 2) ^ k * B⁻¹ ^ k * B ^ k = α ^ (2 * k) := by
      rw [mul_assoc, mul_comm (B⁻¹ ^ k), hb_cast_k, mul_one, ← pow_mul]
    calc v (coeff k Z) * α ^ (2 * k) = v (coeff k Z) * ((α ^ 2) ^ k * B⁻¹ ^ k) * B ^ k := by
          rw [← house_pow_le_pow_house]
          ring
      _ = (v (coeff k Z) * r ^ k) * B ^ k := by rw [hrk]
      _ ≤ α * B ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 * B ^ k := mul_le_mul_of_nonneg_right hα1 (by positivity)
      _ = B ^ k := one_mul _

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.bounded_coefficient_nonarchimedean_bounds
