import Proofs.valuation_frame_bounds

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

class approximation_class_valuation_derivation_core (t : F) : Prop where
  ex : ∀ g, ∃ c : K, (∀ w ∈ height_bound_system K t, w g ≤ w (ι c)) ∧ ∃ w ∈ height_bound_system K t, w g = w (ι c)

variable {K} in
theorem Frame.field_is {D : Derivation K F F} {t : F} (Φ : Frame D t) : approximation_class_valuation_derivation_core K t := ⟨fun g => by
  haveI := Φ.finite
  haveI : Nonempty Φ.V := ⟨Φ.root⟩
  choose c hc using fun x => (Φ.S x).scale g
  obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖c x‖
  refine ⟨c x, fun w hw => ?_, _, Φ.iterated_derivation_evaluation x, hc x⟩
  obtain ⟨y, hy⟩ := Φ.surjective_cover w hw
  exact (hy _ _).1 ((hc y).le.trans (((Φ.iterated_derivation_evaluation y).1 _ _).2 (hx y)))⟩

variable (t : F) [h : approximation_class_valuation_derivation_core K t]
def valuation_lt_r (g : F) : ℝ := ‖(h.ex g).choose‖
variable {K t}
theorem approximation_norm_is_field_norm (g : F) : ∃ c : K, valuation_lt_r K t g = ‖c‖ := ⟨_, rfl⟩
theorem approximation_norm_nonneg (g : F) : 0 ≤ valuation_lt_r K t g := norm_nonneg _
theorem approximation_norm_le_iff {g : F} {c : K} : valuation_lt_r K t g ≤ ‖c‖ ↔ ∀ w ∈ height_bound_system K t, w g ≤ w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  exact ⟨fun a v boolean_component_weight => (h1 v boolean_component_weight).trans ((boolean_component_weight.1 _ _).2 a), fun a => (hw.1 _ _).1 (e ▸ a w hw)⟩
theorem approximation_norm_lt_iff {g : F} {c : K} : valuation_lt_r K t g < ‖c‖ ↔ ∀ w ∈ height_bound_system K t, w g < w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  refine ⟨fun a v boolean_component_weight => (h1 v boolean_component_weight).trans_lt (lt_of_not_ge fun b => a.not_ge ((boolean_component_weight.1 _ _).1 b)), fun a => ?_⟩
  exact lt_of_not_ge fun b => (a w hw).not_ge (e ▸ (hw.1 _ _).2 b)
theorem approximation_norm_le_one_iff {g : F} : valuation_lt_r K t g ≤ 1 ↔ ∀ w ∈ height_bound_system K t, w g ≤ 1 := by simpa using approximation_norm_le_iff (g := g) (c := (1 : K))
theorem approximation_norm_lt_one_iff {g : F} : valuation_lt_r K t g < 1 ↔ ∀ w ∈ height_bound_system K t, w g < 1 := by simpa using approximation_norm_lt_iff (g := g) (c := (1 : K))
theorem approximation_norm_of_embedding (c : K) : valuation_lt_r K t (ι c) = ‖c‖ := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  exact le_antisymm (approximation_norm_le_iff.2 fun _ _ => le_rfl) (le_of_not_gt fun a => (approximation_norm_lt_iff.1 a w hw).false)
theorem zero_is_origin : valuation_lt_r K t 0 = 0 := by simpa using approximation_norm_of_embedding (t := t) (0 : K)
theorem approximation_norm_one : valuation_lt_r K t 1 = 1 := by simpa using approximation_norm_of_embedding (t := t) (1 : K)
theorem valuation_two_eq_norm_two_valuation_derivation_core_3 : valuation_lt_r K t 2 = ‖(2 : K)‖ := by simpa [map_ofNat] using approximation_norm_of_embedding (t := t) (2 : K)
theorem valuation_nonpos_implies_zero {g : F} (e : valuation_lt_r K t g ≤ 0) : g = 0 := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  simpa using approximation_norm_le_iff (c := (0 : K)).1 (by simpa using e) w hw
theorem valuation_neg_valuation_derivation_core (g : F) : valuation_lt_r K t (-g) = valuation_lt_r K t g := by
  obtain ⟨c, e⟩ := approximation_norm_is_field_norm (K := K) (t := t) g
  obtain ⟨c', e'⟩ := approximation_norm_is_field_norm (K := K) (t := t) (-g)
  exact le_antisymm (e ▸ approximation_norm_le_iff.2 fun w hw => by simpa using approximation_norm_le_iff.1 e.le w hw)
    (e' ▸ approximation_norm_le_iff.2 fun w hw => by simpa using approximation_norm_le_iff.1 e'.le w hw)
theorem subadditivity_bound_valuation_dichotomy_main (f g : F) : valuation_lt_r K t (f + g) ≤ max (valuation_lt_r K t f) (valuation_lt_r K t g) := by
  obtain ⟨c, e⟩ : ∃ c : K, max (valuation_lt_r K t f) (valuation_lt_r K t g) = ‖c‖ := by
    rcases max_choice (valuation_lt_r K t f) (valuation_lt_r K t g) with a | a <;> rw [a] <;> exact approximation_norm_is_field_norm _
  rw [e]
  exact approximation_norm_le_iff.2 fun w hw => w.map_add_le (approximation_norm_le_iff.1 (e ▸ le_max_left _ _) w hw) (approximation_norm_le_iff.1 (e ▸ le_max_right _ _) w hw)
theorem valuation_mul_le_mul_valuation_derivation_core (f g : F) : valuation_lt_r K t (f * g) ≤ valuation_lt_r K t f * valuation_lt_r K t g := by
  obtain ⟨c, e⟩ := approximation_norm_is_field_norm (K := K) (t := t) f
  obtain ⟨c', e'⟩ := approximation_norm_is_field_norm (K := K) (t := t) g
  rw [e, e', ← norm_mul]
  exact approximation_norm_le_iff.2 fun w hw => by
    rw [map_mul, map_mul, map_mul]; exact mul_le_mul' (approximation_norm_le_iff.1 e.le w hw) (approximation_norm_le_iff.1 e'.le w hw)
theorem valuation_pow_eq_pow_valuation_derivation_core (f : F) (n : ℕ) : valuation_lt_r K t (f ^ n) = valuation_lt_r K t f ^ n := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex f).choose_spec
  show _ = ‖_‖ ^ n
  rw [← norm_pow]
  refine le_antisymm (approximation_norm_le_iff.2 fun v boolean_component_weight => ?_) (le_of_not_gt fun a => ?_)
  · rw [map_pow, map_pow, map_pow]; exact pow_le_pow_left' (h1 v boolean_component_weight) n
  · have := approximation_norm_lt_iff.1 a w hw
    rw [map_pow, map_pow, map_pow, ← e] at this; exact this.false
theorem embed_equivariant (c : K) (g : F) : valuation_lt_r K t (ι c * g) = ‖c‖ * valuation_lt_r K t g := by
  refine le_antisymm (by simpa [approximation_norm_of_embedding] using valuation_mul_le_mul_valuation_derivation_core (K := K) (t := t) (ι c) g) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using approximation_norm_nonneg _
  · have := valuation_mul_le_mul_valuation_derivation_core (K := K) (t := t) (ι c⁻¹) (ι c * g)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, approximation_norm_of_embedding, norm_inv] at this
    rwa [← le_inv_mul_iff₀ (norm_pos_iff.2 hc)]
theorem division_formula (c : K) (g : F) : valuation_lt_r K t (g / ι c) = valuation_lt_r K t g / ‖c‖ := by
  rw [div_eq_inv_mul, ← map_inv₀, embed_equivariant, norm_inv, div_eq_inv_mul]
theorem valuation_t_le_one : valuation_lt_r K t t ≤ 1 := approximation_norm_le_one_iff.2 fun w hw => by
  have := hw.2 Polynomial.X
  simp at this; exact this.le
theorem Le_implies_valuation_le {g : F} {r : ℝ} (a : valuation_lt_r K t g ≤ r) : Le K t g r := fun w hw _ hc => approximation_norm_le_iff.1 (a.trans hc) w hw
theorem implies_valuation_lt {g : F} {r : ℝ} (a : valuation_lt_r K t g < r) : Lt_relation K t g r := ⟨_, a, Le_implies_valuation_le le_rfl⟩
theorem Le.valuation_lt_r {g : F} {c : K} (a : Le K t g ‖c‖) : valuation_lt_r K t g ≤ ‖c‖ := approximation_norm_le_iff.2 fun w hw => a w hw c le_rfl
theorem Le.Le_one_valuation_le_one {g : F} (a : Le K t g 1) : valuation_derivation_core.valuation_lt_r K t g ≤ 1 := by simpa using Le.valuation_lt_r (c := (1 : K)) (by simpa using a)

omit h in
theorem exists_element_with_norm_in_interval [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {x : ℝ} (hx : x < 1) : ∃ u : K, x ≤ ‖u‖ ∧ ‖u‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx
  have n0 : n ≠ 0 := by rintro rfl; norm_num at hn
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (Nat.pos_of_ne_zero n0)
  have e : ‖u‖ ^ n = 1 / 2 := by rw [← norm_pow, hu, h2]
  exact ⟨u, (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (e ▸ hn)).le,
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [e]; norm_num)⟩
theorem Le.Le_valuation_le_max_r_zero [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (a : Le K t g r) :
    valuation_derivation_core.valuation_lt_r K t g ≤ max r 0 := by
  by_contra b
  obtain ⟨c, e⟩ := approximation_norm_is_field_norm (K := K) (t := t) g
  rw [e, not_le, max_lt_iff] at b
  obtain ⟨u, u1, primrec_snd_unpair⟩ := exists_element_with_norm_in_interval h2 ((div_lt_one b.2).2 b.1)
  have := approximation_norm_le_iff.2 fun w hw => a w hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ b.2).1 u1)
  rw [e, norm_mul] at this; nlinarith [b.2]
theorem Lt_relation.valuation_lt_r [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (hr : 0 < r) (a : Lt_relation K t g r) :
    valuation_derivation_core.valuation_lt_r K t g < r := by
  obtain ⟨r', h1, h3⟩ := a
  exact (h3.Le_valuation_le_max_r_zero h2).trans_lt (max_lt h1 hr)
omit h in
theorem norm_of_root_of_unity_power (h2 : ‖(2 : K)‖ = 1 / 2) {c : K} (hc : c ^ 16 = 2) (m : ℕ) (q : ℝ) (hq : q = m / 16) :
    pair_lift_map q = ‖c ^ m‖ := by
  have e : ‖c‖ = (2 : ℝ) ^ (-(1 / 16 : ℝ)) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : 16 ≠ 0)).1 ?_
    rw [← norm_pow, hc, h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [norm_pow, e, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), pair_lift_map, hq]; congr 1; ring

theorem ad {f g : F} {r : ℝ} (a : valuation_lt_r K t f ≤ r) (b : valuation_lt_r K t g ≤ r) : valuation_lt_r K t (f + g) ≤ r := (subadditivity_bound_valuation_dichotomy_main f g).trans (max_le a b)
theorem valuation_add_lt_valuation_derivation_core {f g : F} {r : ℝ} (a : valuation_lt_r K t f < r) (b : valuation_lt_r K t g < r) : valuation_lt_r K t (f + g) < r :=
  (subadditivity_bound_valuation_dichotomy_main f g).trans_lt (max_lt a b)
theorem valuation_sub_le_valuation_derivation_core {f g : F} {r : ℝ} (a : valuation_lt_r K t f ≤ r) (b : valuation_lt_r K t g ≤ r) : valuation_lt_r K t (f - g) ≤ r := by
  rw [sub_eq_add_neg]; exact ad a (by rwa [valuation_neg_valuation_derivation_core])
theorem valuation_sub_lt_valuation_derivation_core {f g : F} {r : ℝ} (a : valuation_lt_r K t f < r) (b : valuation_lt_r K t g < r) : valuation_lt_r K t (f - g) < r := by
  rw [sub_eq_add_neg]; exact valuation_add_lt_valuation_derivation_core a (by rwa [valuation_neg_valuation_derivation_core])
theorem valuation_mul_le_valuation_derivation_core {f g : F} {r s : ℝ} (a : valuation_lt_r K t f ≤ r) (b : valuation_lt_r K t g ≤ s) : valuation_lt_r K t (f * g) ≤ r * s :=
  (valuation_mul_le_mul_valuation_derivation_core f g).trans (mul_le_mul a b (approximation_norm_nonneg _) ((approximation_norm_nonneg _).trans a))
theorem power_2 {f : F} {r : ℝ} (a : valuation_lt_r K t f ≤ r) (n : ℕ) : valuation_lt_r K t (f ^ n) ≤ r ^ n := by
  rw [valuation_pow_eq_pow_valuation_derivation_core]; exact pow_le_pow_left₀ (approximation_norm_nonneg _) a n

variable (K t)
def unit_ball_subring_valuation_derivation_core : Subring F where
  carrier := {g | valuation_lt_r K t g ≤ 1}
  mul_mem' a b := by simpa using valuation_mul_le_valuation_derivation_core a b
  one_mem' := approximation_norm_one.le
  add_mem' a b := ad a b
  zero_mem' := zero_is_origin.le.trans zero_le_one
  neg_mem' a := (valuation_neg_valuation_derivation_core _).le.trans a
def option_product_coproduct_index (r : ℝ) (hr : 0 < r) : Ideal (unit_ball_subring_valuation_derivation_core K t) where
  carrier := {g | valuation_lt_r K t g < r}
  add_mem' a b := valuation_add_lt_valuation_derivation_core a b
  zero_mem' := zero_is_origin.le.trans_lt hr
  smul_mem' c x a := lt_of_le_of_lt (by simpa using valuation_mul_le_valuation_derivation_core c.2 (le_refl (valuation_lt_r K t (x : F)))) a
variable {K t}
theorem mem_maximal_ideal_iff_valuation_derivation_core {r : ℝ} {hr : 0 < r} {g : unit_ball_subring_valuation_derivation_core K t} : g ∈ option_product_coproduct_index K t r hr ↔ valuation_lt_r K t g < r := Iff.rfl

omit h
theorem bounded_by_power_set.c (c : K) : ι c ∈ bounded_by_power_set K t 0 := fun u hu => by
  rcases eq_or_ne (u (ι c)) 0 with e | e
  · simp [e]
  · have a := hu.1 (ι c); have b := hu.2 c
    obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 e
    rw [← hx] at a b ⊢
    simp [log_cubed_bound, valuation_int_part] at a b
    have : x = 1 := by
      apply Multiplicative.toAdd.injective; apply ofLex.injective; ext <;> simp [a, b]
    simp [this]
theorem bounded_by_power_set.mono {g : F} {j k : ℕ} (a : g ∈ bounded_by_power_set K t j) (e : j ≤ k) : g ∈ bounded_by_power_set K t k :=
  fun u hu => (a u hu).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem bounded_by_power_set.twentieth_root_of_J : t ∈ bounded_by_power_set K t 1 := fun u _ => by simp
theorem bounded_by_power_set.one_2 : (1 : F) ∈ bounded_by_power_set K t 0 := fun u _ => by simp
theorem bounded_by_power_set.mul {f g : F} {j k : ℕ} (a : f ∈ bounded_by_power_set K t j) (b : g ∈ bounded_by_power_set K t k) : f * g ∈ bounded_by_power_set K t (j + k) :=
  fun u hu => by rw [map_mul, pow_add]; exact mul_le_mul' (a u hu) (b u hu)
theorem bounded_by_power_set.pow {f : F} {j : ℕ} (a : f ∈ bounded_by_power_set K t j) (n : ℕ) : f ^ n ∈ bounded_by_power_set K t (j * n) :=
  fun u hu => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (a u hu) n
theorem bounded_by_power_set.add {f g : F} {j k : ℕ} (a : f ∈ bounded_by_power_set K t j) (b : g ∈ bounded_by_power_set K t k) : f + g ∈ bounded_by_power_set K t (max j k) :=
  fun u hu => u.map_add_le (bounded_by_power_set.mono a (le_max_left _ _) u hu) (bounded_by_power_set.mono b (le_max_right _ _) u hu)
theorem bounded_by_power_set.sub_2 {f g : F} {j k : ℕ} (a : f ∈ bounded_by_power_set K t j) (b : g ∈ bounded_by_power_set K t k) : f - g ∈ bounded_by_power_set K t (max j k) :=
  fun u hu => u.map_sub_le (bounded_by_power_set.mono a (le_max_left _ _) u hu) (bounded_by_power_set.mono b (le_max_right _ _) u hu)
theorem bounded_by_power_set.val_le_neg {f : F} {j : ℕ} (a : f ∈ bounded_by_power_set K t j) : -f ∈ bounded_by_power_set K t j := fun u hu => by simpa using a u hu
theorem bounded_by_power_set.log_level_div {f : F} {j : ℕ} (a : f ∈ bounded_by_power_set K t j) (c : K) : f / ι c ∈ bounded_by_power_set K t j := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact bounded_by_power_set.mul a (bounded_by_power_set.c _)
theorem bounded_by_power_set.unit_of_nat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ bounded_by_power_set K t 0 := by
  simpa [map_ofNat] using bounded_by_power_set.c (t := t) (OfNat.ofNat n : K)

macro "advance_and_pair" : tactic => `(tactic| ((with_reducible apply bounded_by_power_set.mono); (focus (repeat' with_reducible first | assumption | exact bounded_by_power_set.twentieth_root_of_J | exact bounded_by_power_set.c _ | exact bounded_by_power_set.one_2 | apply bounded_by_power_set.add | apply bounded_by_power_set.sub_2 | apply bounded_by_power_set.val_le_neg | apply bounded_by_power_set.log_level_div | apply bounded_by_power_set.mul | apply bounded_by_power_set.pow | exact bounded_by_power_set.unit_of_nat _)); decide))

example (s : F) (c : K) (hs : s ∈ bounded_by_power_set K t 1) : ι c ^ 2 * s * t ^ 2 + 3 * (s - 1) / ι c ∈ bounded_by_power_set K t 3 := by advance_and_pair

end bounded_height_framework.valuation_derivation_core
