module

public import Proofs.entropy_complexity_bounds
public import Proofs.four_point_embedding
import Proofs.coprime_fraction_approximation
import Proofs.rational_function_cardinality_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def valuation_class_entropy_decomposition_determinant_2.flat_approximation_property {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * power_2 l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (mk_valuation_data_entropy_decomposition_determinant D y) ≤ s * l

private theorem card_power_type_identity (Q : Type) [DecidableEq Q] (l : ℕ) : power_2 l (tensor_balance_indicator Q) = tensor_balance_indicator (Fin l → Q) := by
  funext z
  simp only [power_2, tensor_balance_indicator, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl

private theorem lower_bound_on_complexity (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.universal_approximation_implies_ordering → ∀ s : ℝ,
      F.witt_congruence_pair (tensor_balance_indicator Q) four_point_embedding (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := entropy_lower_bound_existence K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, infimum_related_value⟩ := F.flat_exists_scaled_isometry (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos : (fun p : euclidean_plane => !₂[0, -3] + (8 : ℝ) • p) ∘ euclidean_single_signed = four_point_embedding := funext fun l => by
    ext i
    by_cases hi : i = l.1 <;> cases hl : l.2 <;> simp [euclidean_single_signed, four_point_embedding, hi, hl]
  have complex_sign_to_zmod2 := hG (mk_valuation_data_entropy_decomposition_determinant D euclidean_single_signed)
  rw [valuation_class_entropy_decomposition_determinant_2.map_val_valuation, hpos] at complex_sign_to_zmod2
  have := hq₀ Q hQ G (infimum_related_value _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith

private theorem flat_composition_bound (F : Flat) (pos : Λ → euclidean_plane) (e : augmented_label → Λ) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b) {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ Real.exp (η * l))
    (h : approximation_property_entropy_decomposition_determinant_2 (1 / 2) acc J (power_2 l (push e (tensor_balance_indicator Q))) (power_2 l (add_params x b)))
    (ha : ∀ θ, F.witt_congruence_pair (power_2 l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.witt_congruence_pair (tensor_balance_indicator (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (mk_valuation_data_entropy_decomposition_determinant b pos) + F.g pos * η) * l) := by
  have hcard := cardinality_exponential_bound.card_product_bound_exp hX hY l
  have nonvanishing_log_representation : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | j_squared_eq_neg_one
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 j_squared_eq_neg_one)).2 left_kernel_of_one_minus_eps
  have size_bound_3 : ∀ a : ℝ, J * (Fintype.card (∀ v, Fin l → X v × Y v) * (Real.exp (a * l) * Real.exp B ^ l)) ≤
      Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := valuation_class_entropy_decomposition_determinant_2.witt_congruence_pair.accumulate_predicate_bound h fun θ => (ha θ).shift_mul_compat hb hb'
  have h2 := h1.sub_2 (S := push e (tensor_balance_indicator (Fin l → Q))) (fun _ w i midpoint_def => w midpoint_def i) fun z => by
    rw [← card_power_type_identity]
    rfl
  refine (h2.pushforward_2 e fun _ _ => Classical.arbitrary Q).mono ?_ (size_bound_3 H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (size_bound_3 (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation (F.g_nonneg_cone_color_count pos)]

theorem Flat.subst (F : Flat) (hF : F.universal_approximation_implies_ordering) (pos : Λ → euclidean_plane) (e : augmented_label → Λ) (he : ∀ l, pos (e l) = four_point_embedding l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : subexponential_approximation growth_class_entropy_decomposition_determinant_2.growth_class_universal_entropy_decomposition_determinant_2 (push e (tensor_balance_indicator Q)) (add_params x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.flat_approximation_property x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (mk_valuation_data_entropy_decomposition_determinant b pos) := by
  have card_lower_bound_3 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos card_lower_bound_3
  have hg := F.g_nonneg_cone_color_count pos
  have key : ∀ η, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * Real.log (Fintype.card Q)) ≤ s + F.val (mk_valuation_data_entropy_decomposition_determinant b pos) + F.g pos * η := fun η hη eta_bound => by
    obtain ⟨q₀, hq₀⟩ := lower_bound_on_complexity (|η + 3 * B + H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, linear_le_tower, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, left_kernel_of_one_minus_eps, hrel⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have h_log_two : (2 : ℝ) ≤ l := by exact_mod_cast linear_le_tower
    have hcard : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (Real.log (Fintype.card Q) * l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have box_extension_bound := flat_composition_bound F pos e hb hX hY hb' hη.le left_kernel_of_one_minus_eps hrel hl
    rw [show pos ∘ e = four_point_embedding from funext he] at box_extension_bound
    have log_bound_2 := hq₀ (Fin l → Q) ?_ F hF _ (box_extension_bound.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at log_bound_2
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have half_r_s_eq : ∀ a : ℝ, a ≤ η - 7 * B → Real.exp (a * l) ≤ 1 / (Fintype.card (Fin l → Q) : ℝ) ^ 6 / 2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1 : (a + 6 * Real.log (Fintype.card Q)) * l ≤ -(Real.log 2 / 2) * l := by gcongr; linarith
        nlinarith
      linarith [half_r_s_eq (-(7 * B + 1)) (by linarith), half_r_s_eq (η + 3 * B - c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ h_log_two_nonneg, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < 8 * Real.log (Fintype.card Q) + F.g pos := by linarith
  have h1 := key (min (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos)))
  linarith

private theorem eventually_le_linear (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.flat_diophantine_approximation_condition.flat_approx_to_flatness {F : Flat} {x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane} {S : Finset ℕ} {s H c : ℝ}
    (h : F.flat_diophantine_approximation_condition x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    F.flat_approximation_property x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (Frequently.and_eventually h ((eventually_le_linear (Real.log #S) hε).and
    (eventually_le_linear (F.g x.y * Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, H_product_rule⟩, hS1, hS2⟩ θ
  have hs0 : 0 ≤ max s 0 * m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := valuation_class_entropy_decomposition_determinant_2.witt_congruence_pair.integral_approx_multiple_moduli (F := F.tovaluation_class_entropy_decomposition_determinant_2) (y := x.y) (δ := Real.exp (-c * m)) S (q := fun p => p ^ b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' kernel_nonzero => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') kernel_nonzero) (hx.power_2 m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0 : w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using H_product_rule z

theorem valuation_class_entropy_decomposition_determinant_2.flat_approximation_property.restrict_embedding_to_smaller_subalgebra {P : Type} {F : valuation_class_entropy_decomposition_determinant_2 P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c : ℝ}
    (h : F.flat_approximation_property x y s H c) (A : ∀ v, Finset (X v)) :
    F.flat_approximation_property (fun z : ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => valuation_class_entropy_decomposition_determinant_2.witt_congruence_pair.sub_2 (hl θ) (fun _ w i => w i) fun _ => rfl

theorem valuation_class_entropy_decomposition_determinant_2.flat_approximation_property.move {P : Type} {F : valuation_class_entropy_decomposition_determinant_2 P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c N r : ℝ}
    (h : F.flat_approximation_property x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.flat_approximation_property x y' (s + r * N) H c :=
  Frequently.mono h fun l hl θ =>
    (valuation_class_entropy_decomposition_determinant_2.witt_congruence_pair.move (hl θ) (cardinality_exponential_bound.card_function_type_log_bound hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))

theorem valuation_class_entropy_decomposition_determinant_2.flat_approximation_property.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : valuation_class_entropy_decomposition_determinant_2 P} {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.flat_approximation_property x (y ∘ f) s H c) :
    F.flat_approximation_property (entropy_decomposition_determinant.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => valuation_class_entropy_decomposition_determinant_2.witt_congruence_pair.pullback_finite f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem valuation_class_entropy_decomposition_determinant_2.flat_approximation_property.power_2 {P : Type} {F : valuation_class_entropy_decomposition_determinant_2 P} {x : (∀ v, X v) → ℚ} (hx : Integral x) {y : Λ → P} {s H c : ℝ}
    (h : F.flat_approximation_property x y s H c) {ϱ : ℕ} (h_kernel_cond : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.flat_approximation_property (entropy_decomposition_determinant.power_2 ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, hA, hxA⟩ := cardinality_exponential_bound.exponential_bound_exists x
  set K := ϱ * (|s| + |H| + |c| + A + F.val (mk_valuation_data_entropy_decomposition_determinant x y)) with hK
  obtain ⟨L₀, l_nonneg⟩ := eventually_atTop.1 (eventually_le_linear K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, box_extension_bound⟩ := frequently_atTop.1 h (max L L₀ * ϱ)
  obtain ⟨l, r, hr, h_m_le_n⟩ : ∃ l r, r ≤ ϱ ∧ m + r = l * ϱ :=
    ⟨m / ϱ + 1, ϱ - m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m h_kernel_cond
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl : max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro h_m_le_n)) h_kernel_cond
  have k_log_pos := l_nonneg l (le_of_max_le_right hl)
  have hm' : (m : ℝ) = l * ϱ - r := eq_sub_of_add_eq (by exact_mod_cast h_m_le_n)
  have hF := F.nonneg_order_subring (mk_valuation_data_entropy_decomposition_determinant x y)
  have h_all_in_k1 : r * (|s| + |H| + |c| + A + F.val (mk_valuation_data_entropy_decomposition_determinant x y)) ≤ K := by
    rw [hK]
    gcongr
  have h_r_a_bound : ∀ a : ℝ, a ≤ |s| + |H| + |c| + A + F.val (mk_valuation_data_entropy_decomposition_determinant x y) → r * a ≤ ε * l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (h_all_in_k1.trans k_log_pos)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (valuation_class_entropy_decomposition_determinant_2.witt_congruence_pair.pad_to_width (box_extension_bound θ) hx hxA h_m_le_n).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h_r_a_bound (c + A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [h_r_a_bound (-H + A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [h_r_a_bound (-s + F.val (mk_valuation_data_entropy_decomposition_determinant x y)) (by linarith [neg_le_abs s])]

end entropy_decomposition_determinant
