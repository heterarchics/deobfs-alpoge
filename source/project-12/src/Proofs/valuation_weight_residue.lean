import Proofs.valuation_frame_bounds
import Proofs.valuation_bounded_power

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex

theorem lex_order_le_iff_lex_order_valuation_injectivity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : x ≤ y ↔ log_cubed_bound x < log_cubed_bound y ∨ log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y ≤ valuation_int_part x := by
  lift x to Multiplicative (ℝ ×ₗ ℤ) using hx
  lift y to Multiplicative (ℝ ×ₗ ℤ) using hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [log_cubed_bound, valuation_int_part]

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
local notation "ι" => algebraMap K F

theorem w_monotone_in_direction {g h : F} (d : S.Dir) (a : S.w d g ≤ S.w d h) : S.base_valuation g ≤ S.base_valuation h := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hh : h ≠ 0 := by rintro rfl; simp [hg] at a
  rw [lex_order_le_iff_lex_order_valuation_injectivity (by simpa using hg) (by simpa using hh)] at a ⊢
  rw [S.size, S.size] at a
  rw [S.valuation_int_zero, S.valuation_int_zero]
  exact a.imp id fun b => ⟨b.1, le_rfl⟩
theorem strict_implies_w_strict {g h : F} (d : S.Dir) (a : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h :=
  lt_of_not_ge fun b => a.not_ge (w_monotone_in_direction S d b)
theorem lt_one_implies_w_lt_one {g : F} (d : S.Dir) (a : S.base_valuation g < 1) : S.w d g < 1 := by
  simpa using strict_implies_w_strict S (h := 1) d (by simpa using a)
theorem weight_comparison_with_embedding {g : F} {c : K} (d : S.Dir) (hg : g ≠ 0) (a : S.base_valuation g = S.base_valuation (ι c)) :
    S.w d g ≤ S.w d (ι c) ↔ 0 ≤ valuation_int_part (S.w d g) := by
  have hc : ι c ≠ 0 := fun e => by simp [e, hg] at a
  rw [lex_order_le_iff_lex_order_valuation_injectivity (by simpa using hg) ((S.w d).ne_zero_iff.2 hc), S.size, S.size, a, S.const]
  simp

abbrev eta_inequality_chain_bound : Type := IsLocalRing.ResidueField S.base_valuation.valuationSubring
def int_to_zmod_reduction (f : F) : eta_inequality_chain_bound S := if h : S.base_valuation f ≤ 1 then IsLocalRing.residue S.base_valuation.valuationSubring ⟨f, h⟩ else 0
variable {S} {f g : F}
theorem residue_map_of_le_one (a : S.base_valuation f ≤ 1) : int_to_zmod_reduction S f = IsLocalRing.residue S.base_valuation.valuationSubring ⟨f, a⟩ := dif_pos a
theorem residue_map_add_valuation_derivation_core (a : S.base_valuation f ≤ 1) (b : S.base_valuation g ≤ 1) : int_to_zmod_reduction S (f + g) = int_to_zmod_reduction S f + int_to_zmod_reduction S g := by
  rw [residue_map_of_le_one a, residue_map_of_le_one b, residue_map_of_le_one (S.base_valuation.map_add_le a b), ← map_add]; rfl
theorem le_triple_mul_bound (a : S.base_valuation f ≤ 1) (b : S.base_valuation g ≤ 1) : S.base_valuation (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' a b
theorem residue_map_mul_valuation_derivation_core (a : S.base_valuation f ≤ 1) (b : S.base_valuation g ≤ 1) : int_to_zmod_reduction S (f * g) = int_to_zmod_reduction S f * int_to_zmod_reduction S g := by
  rw [residue_map_of_le_one a, residue_map_of_le_one b, residue_map_of_le_one (le_triple_mul_bound a b), ← map_mul]; rfl
theorem residue_map_one_valuation_derivation_core : int_to_zmod_reduction S 1 = 1 := by rw [residue_map_of_le_one (by simp)]; exact map_one _
theorem residue_map_eq_zero_iff_lt_one_valuation_derivation_core (a : S.base_valuation f ≤ 1) : int_to_zmod_reduction S f = 0 ↔ S.base_valuation f < 1 := by
  rw [residue_map_of_le_one a, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem residue_map_of_lt_one (a : S.base_valuation f < 1) : int_to_zmod_reduction S f = 0 := (residue_map_eq_zero_iff_lt_one_valuation_derivation_core a.le).2 a
theorem residue_map_sub_valuation_derivation_core (a : S.base_valuation f ≤ 1) (b : S.base_valuation g ≤ 1) : int_to_zmod_reduction S (f - g) = int_to_zmod_reduction S f - int_to_zmod_reduction S g := by
  rw [eq_sub_iff_add_eq, ← residue_map_add_valuation_derivation_core (S.base_valuation.map_sub_le a b) b, sub_add_cancel]
theorem residue_map_eq_iff_lt_one (a : S.base_valuation f ≤ 1) (b : S.base_valuation g ≤ 1) : int_to_zmod_reduction S f = int_to_zmod_reduction S g ↔ S.base_valuation (f - g) < 1 := by
  rw [← residue_map_eq_zero_iff_lt_one_valuation_derivation_core (S.base_valuation.map_sub_le a b), residue_map_sub_valuation_derivation_core a b, sub_eq_zero]
theorem residue_map_surjective_valuation_derivation_core (x : eta_inequality_chain_bound S) : ∃ f, S.base_valuation f ≤ 1 ∧ int_to_zmod_reduction S f = x := by
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨f, f.2, residue_map_of_le_one f.2⟩
def up (x : eta_inequality_chain_bound S) : F := (residue_map_surjective_valuation_derivation_core x).choose
theorem residue_lift_le_one (x : eta_inequality_chain_bound S) : S.base_valuation (up x) ≤ 1 := (residue_map_surjective_valuation_derivation_core x).choose_spec.1
theorem residue_lift_close_to_original (a : S.base_valuation f ≤ 1) : S.base_valuation (up (int_to_zmod_reduction S f) - f) < 1 := (residue_map_eq_iff_lt_one (residue_lift_le_one _) a).1 (residue_map_surjective_valuation_derivation_core _).choose_spec.2
def psi_beta (d : S.Dir) (x : eta_inequality_chain_bound S) : Γ := if x = 0 then 0 else S.w d (up x)
theorem valuation_aux_unit (d : S.Dir) (a : S.base_valuation f = 1) : psi_beta d (int_to_zmod_reduction S f) = S.w d f := by
  rw [psi_beta, if_neg (fun e => ((residue_map_eq_zero_iff_lt_one_valuation_derivation_core a.le).1 e).ne a)]
  exact (S.w d).map_eq_of_sub_lt (strict_implies_w_strict S d (a ▸ residue_lift_close_to_original a.le))
theorem valuation_aux_zero (d : S.Dir) : psi_beta d 0 = 0 := if_pos rfl
theorem valuation_aux_le (d : S.Dir) (a : S.base_valuation f ≤ 1) : psi_beta d (int_to_zmod_reduction S f) ≤ S.w d f := by
  rcases a.lt_or_eq with b | b
  · rw [residue_map_of_lt_one b, valuation_aux_zero]; exact zero_le'
  · exact (valuation_aux_unit d b).le
theorem element_decomposition_valuation_derivation_core (x : eta_inequality_chain_bound S) : x = 0 ∨ ∃ f, S.base_valuation f = 1 ∧ int_to_zmod_reduction S f = x := by
  obtain ⟨f, a, rfl⟩ := residue_map_surjective_valuation_derivation_core x
  exact a.lt_or_eq.imp residue_map_of_lt_one fun b => ⟨f, b, rfl⟩
def val (d : S.Dir) : Valuation (eta_inequality_chain_bound S) Γ where
  toFun := psi_beta d
  map_zero' := valuation_aux_zero d
  map_one' := by rw [← residue_map_one_valuation_derivation_core, valuation_aux_unit d (by simp), map_one]
  map_mul' x y := by
    rcases element_decomposition_valuation_derivation_core x with rfl | ⟨f, a, rfl⟩
    · rw [zero_mul, valuation_aux_zero, zero_mul]
    rcases element_decomposition_valuation_derivation_core y with rfl | ⟨g, b, rfl⟩
    · rw [mul_zero, valuation_aux_zero, mul_zero]
    rw [← residue_map_mul_valuation_derivation_core a.le b.le, valuation_aux_unit d a, valuation_aux_unit d b, valuation_aux_unit d (by rw [map_mul, a, b, one_mul]), map_mul]
  map_add_le_max' x y := by
    show psi_beta d (x + y) ≤ max (psi_beta d x) (psi_beta d y)
    rcases element_decomposition_valuation_derivation_core x with rfl | ⟨f, a, rfl⟩
    · rw [zero_add]; exact le_max_right _ _
    rcases element_decomposition_valuation_derivation_core y with rfl | ⟨g, b, rfl⟩
    · rw [add_zero]; exact le_max_left _ _
    rw [← residue_map_add_valuation_derivation_core a.le b.le, valuation_aux_unit d a, valuation_aux_unit d b]
    exact (valuation_aux_le d (S.base_valuation.map_add_le a.le b.le)).trans ((S.w d).map_add f g)
theorem valuation_eq_aux (d : S.Dir) (x : eta_inequality_chain_bound S) : val d x = psi_beta d x := rfl
variable (S) in
def subfield_x : Subfield (eta_inequality_chain_bound S) where
  carrier := {x | ∃ c : K, S.base_valuation (ι c) ≤ 1 ∧ int_to_zmod_reduction S (ι c) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact le_triple_mul_bound ha hb, by rw [map_mul, residue_map_mul_valuation_derivation_core ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, residue_map_one_valuation_derivation_core]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact S.base_valuation.map_add_le ha hb, by rw [map_add, residue_map_add_valuation_derivation_core ha hb]⟩
  zero_mem' := ⟨0, by simp, residue_map_of_lt_one (by simp)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simpa using ha, ?_⟩
    rw [map_neg, ← zero_sub, residue_map_sub_valuation_derivation_core (by simp) ha, residue_map_of_lt_one (by simp), zero_sub]
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha.lt_or_eq with b | b
    · exact ⟨0, by simp, by rw [residue_map_of_lt_one b, inv_zero, residue_map_of_lt_one (by simp)]⟩
    · have h0 : ι a ≠ 0 := fun e => by simp [e] at b
      have h1 : S.base_valuation (ι a⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, b, inv_one]
      refine ⟨a⁻¹, h1, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← residue_map_mul_valuation_derivation_core h1 ha, map_inv₀, inv_mul_cancel₀ h0, residue_map_one_valuation_derivation_core]

theorem two_has_norm_lt_one : S.base_valuation 2 < 1 := by simpa using S.small
theorem norm_mul_lt_one (a : S.base_valuation f < 1) (b : S.base_valuation g ≤ 1) : S.base_valuation (f * g) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le a b

theorem derivation_existence_valuation_derivation_core (h : valuation_dichotomy_main.set_derivative_valuation_condition S ∅) : ∃ c : K, c ≠ 0 ∧ (∀ g, S.base_valuation (D g / ι c) ≤ S.base_valuation g) ∧
    (∀ g, S.base_valuation g ≤ 1 → S.base_valuation (D g / ι c) < 1 → ∃ a, S.base_valuation a ≤ 1 ∧ S.base_valuation (g - a * a) < 1) ∧
    ∀ g d, S.base_valuation g = 1 → S.base_valuation (D g / ι c) = 1 → S.w d g ≤ 1 → S.w d (D g / ι c) ≤ 1 := by
  obtain ⟨τ, ⟨⟨h0, h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := S.scale (D τ / τ)
  have c0 : ι c ≠ 0 := fun e => by simp [e, h0, h4] at hc
  have p1 : 0 < S.base_valuation (ι c) := zero_lt_iff.2 (S.base_valuation.ne_zero_iff.2 c0)
  have p2 : 0 < S.base_valuation τ := zero_lt_iff.2 (S.base_valuation.ne_zero_iff.2 h0)
  have e : S.base_valuation (D τ) = S.base_valuation (ι c) * S.base_valuation τ := by rw [← hc, ← map_mul, div_mul_cancel₀ _ h0]
  have hE : ∀ g, S.base_valuation (D g / ι c) ≤ S.base_valuation g := fun g => by
    have := h3 g
    rw [map_mul, e, ← mul_assoc] at this
    rw [map_div₀, div_le_iff₀ p1]; exact le_of_mul_le_mul_right this p2
  refine ⟨c, fun z => c0 (by rw [z, map_zero]), hE, fun g hg hD => ?_, fun g d hg hD hd => ?_⟩
  · obtain ⟨a, b, hr⟩ := h2 g
    have r1 : S.base_valuation (g - a ^ 2 - τ * b ^ 2) < 1 := hr.trans_lt (mul_lt_one_of_lt_of_le two_has_norm_lt_one hg)
    have r2 : S.base_valuation (a ^ 2 + τ * b ^ 2) ≤ 1 := by
      have := S.base_valuation.map_sub_le hg r1.le
      rwa [show g - (g - a ^ 2 - τ * b ^ 2) = a ^ 2 + τ * b ^ 2 by ring] at this
    rw [h1, max_le_iff] at r2
    have ha : S.base_valuation a ≤ 1 := (pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1 r2.1
    have hb : S.base_valuation (τ * b * (D b / ι c)) ≤ 1 := by
      refine le_trans ?_ r2.2
      rw [map_mul, map_mul, mul_assoc, pow_two]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hE b))
    have real_inequality_convexity : S.base_valuation (D τ / ι c * b ^ 2) < 1 := by
      have := S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt hD ((hE _).trans_lt r1))
        (norm_mul_lt_one two_has_norm_lt_one (le_triple_mul_bound ha ((hE a).trans ha)))) (norm_mul_lt_one two_has_norm_lt_one hb)
      convert this using 2
      simp only [map_sub, pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [map_mul, map_div₀, e, mul_div_cancel_left₀ _ p1.ne', ← map_mul] at real_inequality_convexity
    refine ⟨a, ha, ?_⟩
    have := S.base_valuation.map_add_lt r1 real_inequality_convexity
    rwa [show g - a ^ 2 - τ * b ^ 2 + τ * b ^ 2 = g - a * a by ring] at this
  · have permuted_u_nonzero : g ≠ 0 := fun z => by simp [z] at hg
    rw [map_div₀, div_eq_one_iff_eq      p1.ne'] at hD
    have d0 : D g ≠ 0 := fun z => by     rw [z, map_zero] at hD; exact p1.ne hD
    have := (h5 g permuted_u_nonzero (by rw [map_mul, hD, hg, one_mul, e]) d).2.1
      ((weight_comparison_with_embedding S (c := 1) d permuted_u_nonzero (by simpa using hg)).1 (by simpa using hd))
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 c0))]
    exact (weight_comparison_with_embedding S d d0 hD).2 this

theorem derivation_up_commute {c : K} (hE : ∀ g, S.base_valuation (D g / ι c) ≤ S.base_valuation g) (a : S.base_valuation f ≤ 1) :
    int_to_zmod_reduction S (D (up (int_to_zmod_reduction S f)) / ι c) = int_to_zmod_reduction S (D f / ι c) := by
  rw [residue_map_eq_iff_lt_one ((hE _).trans (residue_lift_le_one _)) ((hE _).trans a), ← sub_div, ← map_sub]
  exact (hE _).trans_lt (residue_lift_close_to_original a)

def tovaluation_structure_valuation_derivation_core (h : valuation_dichotomy_main.set_derivative_valuation_condition S ∅) : valuation_structure_valuation_derivation_core (eta_inequality_chain_bound S) where
  D := S.Dir
  v := val
  C := subfield_x S
  two := by rw [← one_add_one_eq_two, ← residue_map_one_valuation_derivation_core, ← residue_map_add_valuation_derivation_core (by simp) (by simp), one_add_one_eq_two, residue_map_of_lt_one two_has_norm_lt_one]
  const := by
    rintro d _ ⟨c, hc, rfl⟩
    refine (valuation_aux_le d hc).trans ?_
    rcases hc.lt_or_eq with b | b
    · exact (lt_one_implies_w_lt_one S d b).le
    · simpa using (weight_comparison_with_embedding S (c := 1) d (fun z => by simp [z] at b) (by simpa using b)).2 (S.const d c).ge
  reg x hx := by
    rcases element_decomposition_valuation_derivation_core x with rfl | ⟨f, a, rfl⟩
    · exact (subfield_x S).zero_mem
    obtain ⟨c, hc⟩ := S.regular f fun d => valuation_aux_unit d a ▸ hx d
    have h1 : S.base_valuation (ι c) ≤ 1 := by simpa using S.base_valuation.map_sub_le a.le hc.le
    exact ⟨c, h1, ((residue_map_eq_iff_lt_one a.le h1).2 hc).symm⟩
  shift_deriv x := int_to_zmod_reduction S (D (up x) / ι (derivation_existence_valuation_derivation_core h).choose)
  evaluation_map_additivity x y := by
    have hE := (derivation_existence_valuation_derivation_core h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := residue_map_surjective_valuation_derivation_core x
    obtain ⟨g, b, rfl⟩ := residue_map_surjective_valuation_derivation_core y
    rw [← residue_map_add_valuation_derivation_core a b, derivation_up_commute hE a, derivation_up_commute hE b, derivation_up_commute hE (S.base_valuation.map_add_le a b), map_add, add_div,
      residue_map_add_valuation_derivation_core ((hE _).trans a) ((hE _).trans b)]
  shift_deriv_sq x y := by
    have hE := (derivation_existence_valuation_derivation_core h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := residue_map_surjective_valuation_derivation_core x
    obtain ⟨g, b, rfl⟩ := residue_map_surjective_valuation_derivation_core y
    have a2 := le_triple_mul_bound a a
    rw [pow_two, ← residue_map_mul_valuation_derivation_core a a, ← residue_map_mul_valuation_derivation_core a2 b, derivation_up_commute hE b, derivation_up_commute hE (le_triple_mul_bound a2 b), ← residue_map_mul_valuation_derivation_core a2 ((hE _).trans b),
      residue_map_eq_iff_lt_one ((hE _).trans (le_triple_mul_bound a2 b)) (le_triple_mul_bound a2 ((hE _).trans b))]
    convert norm_mul_lt_one two_has_norm_lt_one (le_triple_mul_bound (le_triple_mul_bound a b) ((hE f).trans a)) using 2
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  derivation_vanishes_at_one := by
    rw [← residue_map_one_valuation_derivation_core, derivation_up_commute (derivation_existence_valuation_derivation_core h).choose_spec.2.1 (by simp)]; exact residue_map_of_lt_one (by simp)
  ker x hx := by
    obtain ⟨-, hE, h2, -⟩ := (derivation_existence_valuation_derivation_core h).choose_spec
    obtain ⟨f, a, rfl⟩ := residue_map_surjective_valuation_derivation_core x
    rw [derivation_up_commute hE a, residue_map_eq_zero_iff_lt_one_valuation_derivation_core ((hE _).trans a)] at hx
    obtain ⟨b, hb, e⟩ := h2 f a hx
    exact ⟨int_to_zmod_reduction S b, by rw [pow_two, ← residue_map_mul_valuation_derivation_core hb hb, residue_map_eq_iff_lt_one a (le_triple_mul_bound hb hb)]; exact e⟩
  derivation_val_bound_by_generator d x hx := by
    obtain ⟨-, hE, -, h3⟩ := (derivation_existence_valuation_derivation_core h).choose_spec
    obtain ⟨f, a, rfl⟩ := residue_map_surjective_valuation_derivation_core x
    rw [derivation_up_commute hE a]
    refine (valuation_aux_le d ((hE _).trans a)).trans ?_
    rcases ((hE f).trans a).lt_or_eq with b | b
    · exact (lt_one_implies_w_lt_one S d b).le
    · have a1 : S.base_valuation f = 1 := le_antisymm a (b ▸ hE f)
      exact h3 f d a1 b (valuation_aux_unit d a1 ▸ hx)

end bounded_height_framework.valuation_derivation_core
