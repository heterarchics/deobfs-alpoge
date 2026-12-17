import Proofs.integral_element_ring

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "ι" => algebraMap K F
local notation "A" => unit_ball_subring_valuation_derivation_core K t
local notation "T" => twentieth_root_of_J K t

def cross_pair_norm (g : A) : ℝ := valuation_lt_r K t g
def mem_gauss_valuation_set (k : ℕ) (g : A) : Prop := (g : F) ∈ bounded_by_power_set K t k
def unit_ball_embedding (c : K) (h : ‖c‖ ≤ 1) : A := ⟨ι c, (approximation_norm_of_embedding c).le.trans h⟩
variable {f g c : unit_ball_subring_valuation_derivation_core K t} {r s : ℝ} {j k : ℕ}
theorem unit_ball_embedding_is_integral (c : K) (h : ‖c‖ ≤ 1) : element_in_image_of_embedding (unit_ball_embedding c h : A) := ⟨c, rfl⟩
theorem norm_of_unit_ball_embedding (c : K) (h : ‖c‖ ≤ 1) : cross_pair_norm (unit_ball_embedding c h : A) = ‖c‖ := approximation_norm_of_embedding c
theorem norm_nonneg_valuation_derivation_core (g : A) : 0 ≤ cross_pair_norm g := approximation_norm_nonneg _
theorem norm_le_one_valuation_derivation_core (g : A) : cross_pair_norm g ≤ 1 := g.2
theorem norm_of_one : cross_pair_norm (1 : A) = 1 := approximation_norm_one
theorem norm_of_zero_valuation_derivation_core : cross_pair_norm (0 : A) = 0 := zero_is_origin
theorem norm_neg_eq_norm_valuation_derivation_core (g : A) : cross_pair_norm (-g) = cross_pair_norm g := valuation_neg_valuation_derivation_core _
theorem norm_pow_valuation_derivation_core (g : A) (n : ℕ) : cross_pair_norm (g ^ n) = cross_pair_norm g ^ n := valuation_pow_eq_pow_valuation_derivation_core _ n
theorem norm_pos_of_ne_zero_valuation_derivation_core (h : g ≠ 0) : 0 < cross_pair_norm g := lt_of_not_ge fun a => h (Subtype.ext (valuation_nonpos_implies_zero a))
theorem ne_zero_of_norm_pos (h : 0 < cross_pair_norm g) : g ≠ 0 := by rintro rfl; exact h.ne' norm_of_zero_valuation_derivation_core
theorem valuation_mul_nonneg (f g : A) : cross_pair_norm (f * g) ≤ cross_pair_norm f * cross_pair_norm g := valuation_mul_le_mul_valuation_derivation_core _ _
theorem valuation_mul_le_left (f g : A) : cross_pair_norm (f * g) ≤ cross_pair_norm f := (valuation_mul_nonneg f g).trans (mul_le_of_le_one_right (norm_nonneg_valuation_derivation_core f) (norm_le_one_valuation_derivation_core g))
theorem valuation_mul_le_right_valuation_derivation_core (f g : A) : cross_pair_norm (f * g) ≤ cross_pair_norm g := mul_comm g f ▸ valuation_mul_le_left g f
theorem valuation_add_le_max_valuation_derivation_core_2 (a : cross_pair_norm f ≤ r) (b : cross_pair_norm g ≤ r) : cross_pair_norm (f + g) ≤ r := ad a b
theorem valuation_add_lt_max (a : cross_pair_norm f < r) (b : cross_pair_norm g < r) : cross_pair_norm (f + g) < r := valuation_add_lt_valuation_derivation_core a b
theorem valuation_sub_le_max_valuation_derivation_core (a : cross_pair_norm f ≤ r) (b : cross_pair_norm g ≤ r) : cross_pair_norm (f - g) ≤ r := valuation_sub_le_valuation_derivation_core a b
theorem valuation_sub_lt_max (a : cross_pair_norm f < r) (b : cross_pair_norm g < r) : cross_pair_norm (f - g) < r := valuation_sub_lt_valuation_derivation_core a b
theorem valuation_eq_of_sub_lt (a : cross_pair_norm (f - g) < cross_pair_norm g) : cross_pair_norm f = cross_pair_norm g := by
  refine le_antisymm (by simpa using valuation_add_le_max_valuation_derivation_core_2 a.le (le_refl (cross_pair_norm g))) (le_of_not_gt fun b => ?_)
  simpa using valuation_sub_lt_max b a
theorem element_in_image_of_embedding.valuation_mul_nonneg (h : element_in_image_of_embedding c) (g : A) : cross_pair_norm (c * g) = cross_pair_norm c * cross_pair_norm g := by
  obtain ⟨k, e⟩ := h
  show valuation_lt_r K t (c * g) = valuation_lt_r K t c * valuation_lt_r K t g
  rw [e, embed_equivariant, approximation_norm_of_embedding]
theorem element_in_image_of_embedding.lower_tail_sup (h : element_in_image_of_embedding c) (h0 : c ≠ 0) (a : cross_pair_norm g < 1) : cross_pair_norm (c * g) < cross_pair_norm c := by
  rw [h.valuation_mul_nonneg]; exact mul_lt_of_lt_one_right (norm_pos_of_ne_zero_valuation_derivation_core h0) a
theorem element_in_image_of_embedding.valuation_lt_of_unit_mul (h : element_in_image_of_embedding c) (a : cross_pair_norm (c * g) < cross_pair_norm c) : cross_pair_norm g < 1 := by
  rw [h.valuation_mul_nonneg] at a; exact lt_of_not_ge fun b => a.not_ge (le_mul_of_one_le_right (norm_nonneg_valuation_derivation_core c) b)
theorem element_in_image_of_embedding.val_le_neg (a : element_in_image_of_embedding f) : element_in_image_of_embedding (-f) := by obtain ⟨c, a⟩ := a; exact ⟨-c, by simp [a]⟩
theorem element_in_image_of_embedding.zero_2 : element_in_image_of_embedding (0 : A) := ⟨0, by simp⟩
theorem element_in_image_of_embedding.unit_of_nat (n : ℕ) [n.AtLeastTwo] : element_in_image_of_embedding (OfNat.ofNat n : A) :=
  ⟨OfNat.ofNat n, by rw [map_ofNat]; exact map_ofNat (unit_ball_subring_valuation_derivation_core K t).subtype n⟩
theorem valuation_two_eq_norm_two_valuation_derivation_core_2 : cross_pair_norm (2 : A) = ‖(2 : K)‖ := by
  rw [← valuation_two_eq_norm_two_valuation_derivation_core_3 (t := t)]; exact congrArg _ (map_ofNat (unit_ball_subring_valuation_derivation_core K t).subtype 2)
theorem exists_unit_with_same_valuation (g : A) : ∃ c : A, element_in_image_of_embedding c ∧ cross_pair_norm c = cross_pair_norm g := by
  obtain ⟨c, e⟩ := approximation_norm_is_field_norm (K := K) (t := t) g
  exact ⟨unit_ball_embedding c (e ▸ g.2), unit_ball_embedding_is_integral _ _, (norm_of_unit_ball_embedding _ _).trans e.symm⟩
theorem exists_unit_with_max_valuation (f g : A) : ∃ c : A, element_in_image_of_embedding c ∧ cross_pair_norm c = max (cross_pair_norm f) (cross_pair_norm g) := by
  rcases max_choice (cross_pair_norm f) (cross_pair_norm g) with a | a <;> rw [a] <;> exact exists_unit_with_same_valuation _
theorem element_in_image_of_embedding.factor_unit_valuation_le (h : element_in_image_of_embedding c) (a : cross_pair_norm g ≤ cross_pair_norm c) : ∃ r, g = c * r ∧ (element_in_image_of_embedding g → element_in_image_of_embedding r) ∧ ∀ k, mem_gauss_valuation_set k g → mem_gauss_valuation_set k r := by
  rcases eq_or_ne c 0 with rfl | h0
  · have : g = 0 := Subtype.ext (valuation_nonpos_implies_zero (a.trans norm_of_zero_valuation_derivation_core.le))
    exact ⟨g, by rw [this, mul_zero], id, fun _ => id⟩
  have p := norm_pos_of_ne_zero_valuation_derivation_core h0
  obtain ⟨k, e⟩ := h
  have e' : cross_pair_norm c = ‖k‖ := by rw [cross_pair_norm, e, approximation_norm_of_embedding]
  have drop_first_var_aeval : ι k ≠ 0 := e ▸ fun z => h0 (Subtype.ext z)
  refine ⟨⟨g / ι k, ?_⟩, Subtype.ext ?_, fun ⟨b, hb⟩ => ⟨b / k, ?_⟩, fun _ h => bounded_by_power_set.log_level_div h k⟩
  · show valuation_lt_r K t _ ≤ 1
    rw [division_formula, ← e', div_le_one p]; exact a
  · show (g : F) = c * (g / ι k)
    rw [e, mul_div_cancel₀ _ drop_first_var_aeval]
  · show (g : F) / ι k = _
    rw [hb, map_div₀]
theorem element_in_image_of_embedding.H_sq_root [IsAlgClosed K] (h : element_in_image_of_embedding c) {n : ℕ} (hn : 0 < n) : ∃ r : A, element_in_image_of_embedding r ∧ r ^ n = c := by
  obtain ⟨k, e⟩ := h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq k hn
  have : ‖b‖ ^ n ≤ 1 := by rw [← norm_pow, hb, ← approximation_norm_of_embedding (t := t), ← e]; exact c.2
  refine ⟨unit_ball_embedding b ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this), unit_ball_embedding_is_integral _ _, Subtype.ext ?_⟩
  show (ι b) ^ n = c
  rw [← map_pow, hb, e]
theorem mem_gauss_valuation_set.count_ones (h : element_in_image_of_embedding c) : mem_gauss_valuation_set 0 c := by obtain ⟨k, e⟩ := h; rw [mem_gauss_valuation_set, e]; exact bounded_by_power_set.c k
theorem mem_gauss_valuation_set.twentieth_root_of_J : mem_gauss_valuation_set 1 T := bounded_by_power_set.twentieth_root_of_J
theorem mem_gauss_valuation_set.mono (a : mem_gauss_valuation_set j g) (e : j ≤ k) : mem_gauss_valuation_set k g := bounded_by_power_set.mono a e
theorem mem_gauss_valuation_set.add (a : mem_gauss_valuation_set j f) (b : mem_gauss_valuation_set k g) : mem_gauss_valuation_set (max j k) (f + g) := bounded_by_power_set.add a b
theorem mem_gauss_valuation_set.sub_2 (a : mem_gauss_valuation_set j f) (b : mem_gauss_valuation_set k g) : mem_gauss_valuation_set (max j k) (f - g) := bounded_by_power_set.sub_2 a b
theorem mem_gauss_valuation_set.val_le_neg (a : mem_gauss_valuation_set j f) : mem_gauss_valuation_set j (-f) := bounded_by_power_set.val_le_neg a
theorem mem_gauss_valuation_set.mul (a : mem_gauss_valuation_set j f) (b : mem_gauss_valuation_set k g) : mem_gauss_valuation_set (j + k) (f * g) := bounded_by_power_set.mul a b
theorem mem_gauss_valuation_set.pow (a : mem_gauss_valuation_set j f) (n : ℕ) : mem_gauss_valuation_set (j * n) (f ^ n) := bounded_by_power_set.pow a n
macro "cn" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact element_in_image_of_embedding.one_2 | exact element_in_image_of_embedding.zero_2 | apply element_in_image_of_embedding.add | apply element_in_image_of_embedding.sub_2 | apply element_in_image_of_embedding.val_le_neg | apply element_in_image_of_embedding.mul | apply element_in_image_of_embedding.pow | exact element_in_image_of_embedding.unit_of_nat _))
macro "gg" : tactic => `(tactic| ((with_reducible apply mem_gauss_valuation_set.mono); (focus (repeat' with_reducible first | exact mem_gauss_valuation_set.count_ones (by assumption) | assumption | exact mem_gauss_valuation_set.twentieth_root_of_J | exact mem_gauss_valuation_set.count_ones element_in_image_of_embedding.one_2 | apply mem_gauss_valuation_set.add | apply mem_gauss_valuation_set.sub_2 | apply mem_gauss_valuation_set.val_le_neg | apply mem_gauss_valuation_set.mul | apply mem_gauss_valuation_set.pow | exact mem_gauss_valuation_set.count_ones (element_in_image_of_embedding.unit_of_nat _))); decide))

theorem data_struct.z (R : data_struct K t) (a : cross_pair_norm g < 1) (x : R.V) : R.ρ x g = 0 := (R.ker g).1 a x
theorem data_struct.nz (R : data_struct K t) (h : element_in_image_of_embedding c) (a : cross_pair_norm c = 1) (x : R.V) : R.ρ x c ≠ 0 := fun z => (R.scale_selection_lt_one c h x z).ne a
theorem ramsey_all_set_countable (hr : 0 < r) : ∃ (B : Type) (_ : CommRing B) (φ : A →+* B), ∀ g, φ g = 0 ↔ cross_pair_norm g < r :=
  ⟨A ⧸ option_product_coproduct_index K t r hr, inferInstance, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem ratio_coefficient_in_image (R : data_struct K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → K) (i : Fin n) : ‖c i‖ ≤ valuation_lt_r K t (∑ i, ι (c i) * f i) := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => ‖c i‖
  refine (hm i).trans (le_of_not_gt fun b => ?_)
  have p : 0 < ‖c m‖ := (approximation_norm_nonneg _).trans_lt b
  have q : ∀ i, ‖c i / c m‖ ≤ 1 := fun i => by rw [norm_div, div_le_one p]; exact hm i
  have e : cross_pair_norm (∑ i, unit_ball_embedding _ (q i) * f i) < 1 := by
    have : ((∑ i, unit_ball_embedding _ (q i) * f i : A) : F) = (∑ i, ι (c i) * f i) / ι (c m) := by
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        show ι (c i / c m) * f i = _
        rw [map_div₀]; ring
    rw [cross_pair_norm, this, division_formula, div_lt_one p]; exact b
  have := R.z e x
  rw [map_sum] at this
  refine R.nz (unit_ball_embedding_is_integral _ (q m)) ?_ x (h _ (fun i => data_struct.case_analysis_map (unit_ball_embedding_is_integral _ (q i)) x) (by simpa only [map_mul] using this) m)
  rw [norm_of_unit_ball_embedding, div_self (norm_pos_iff.1 p), norm_one]
theorem valuation_lower_bound_independent (R : data_struct K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → A) (hc : ∀ i, element_in_image_of_embedding (c i)) (i : Fin n) : cross_pair_norm (c i) ≤ cross_pair_norm (∑ i, c i * f i) := by
  choose k hk using hc
  have := ratio_coefficient_in_image R f x h k i
  rw [cross_pair_norm, cross_pair_norm, hk, approximation_norm_of_embedding, AddSubmonoidClass.coe_finset_sum]
  simpa only [MulMemClass.coe_mul, hk] using this
theorem opt [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) (hS : Spec K t) (R : data_struct K t) {n : ℕ} (f : Fin n → A)
    (hf : ∀ i, mem_gauss_valuation_set k (f i)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0) (hg : mem_gauss_valuation_set k g) :
    ∃ c : Fin n → A, (∀ i, element_in_image_of_embedding (c i) ∧ cross_pair_norm (c i) ≤ cross_pair_norm g) ∧ ∀ (π s : A) (c' : Fin n → A), element_in_image_of_embedding π → π ≠ 0 →
      g - ∑ i, c i * f i = π * s → (∀ i, element_in_image_of_embedding (c' i)) → cross_pair_norm (s - ∑ i, c' i * f i) < 1 → cross_pair_norm s < 1 := by
  obtain ⟨c, hc⟩ := hS.opt k n (fun i => f i) g hg (fun i => ⟨hf i, Le_implies_valuation_le (f i).2⟩)
    fun c a i => (ratio_coefficient_in_image R f x h c i).trans_lt (a.valuation_lt_r h2 one_pos)
  have b : ∀ i, ‖c i‖ ≤ cross_pair_norm g := fun i => le_of_not_gt fun a => by
    have p : 0 < ‖c i‖ := (norm_nonneg_valuation_derivation_core g).trans_lt a
    have := hc (c i) (fun j => -c j / c i) (implies_valuation_lt (by
      have : ((g : F) - ∑ j, ι (c j) * f j) / ι (c i) - ∑ j, ι (-c j / c i) * f j = g / ι (c i) := by
        simp only [map_div₀, map_neg, sub_div, Finset.sum_div, neg_div, neg_mul, Finset.sum_neg_distrib,
          div_mul_eq_mul_div]
        ring
      rw [this, division_formula, div_lt_one p]; exact a)) i
    rw [norm_div, norm_neg, div_self p.ne'] at this; exact this.false
  refine ⟨fun i => unit_ball_embedding (c i) ((b i).trans (norm_le_one_valuation_derivation_core g)), fun i => ⟨unit_ball_embedding_is_integral _ _, (norm_of_unit_ball_embedding _ _).le.trans (b i)⟩, ?_⟩
  rintro π s c' ⟨p, hp⟩ h0 e hc' a
  choose k hk using hc'
  have p0 : ι p ≠ 0 := hp ▸ fun z => h0 (Subtype.ext z)
  have e' : (g : F) - ∑ j, ι (c j) * f j = ι p * s := by
    have := congrArg Subtype.val e
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, hp] at this
    exact this
  have := hc p k (implies_valuation_lt (by
    rw [e', mul_div_cancel_left₀ _ p0]
    rw [cross_pair_norm, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum] at a
    simpa only [MulMemClass.coe_mul, hk] using a))
  have z : cross_pair_norm (∑ i, c' i * f i) < 1 := (R.ker _).2 fun x => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, R.z (g := c' i) (by rw [cross_pair_norm, hk, approximation_norm_of_embedding]; exact this i), zero_mul]
  simpa using valuation_add_lt_max a z

end bounded_height_framework.valuation_derivation_core
