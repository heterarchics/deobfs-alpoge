module

public import Proofs.factorization_triple_complex
public import Proofs.eta_product_ratio
public import Proofs.qexp_modular_form
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

variable {l : ℕ}

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S]

def algebraic_expression_lxyz (l : ℕ) (x y z : R) (w : ℕ → R) : R :=
  (x ^ (l * (l - 1)) * y - z) * ∏ b ∈ Finset.range l, (y - x ^ (l - 1) * w b) +
    (y ^ l - x ^ (l * (l - 1)) * y) ^ 2

theorem ring_hom_commutes_with_expression {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) (x y z : R)
    (w : ℕ → R) :
    φ (algebraic_expression_lxyz l x y z w) = algebraic_expression_lxyz l (φ x) (φ y) (φ z) fun b ↦ φ (w b) := by
  simp [algebraic_expression_lxyz, map_prod]

def integer_sequence_to_power_series (R : Type*) [CommRing R] (c : ℕ → ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R)

def scaled_integer_power_series (c : ℕ → ℤ) (ζ : R) (l b : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R) * ζ ^ (b * (n + l - 1))

theorem map_integer_power_series (φ : R →+* S) (c : ℕ → ℤ) : PowerSeries.map φ (integer_sequence_to_power_series R c) = integer_sequence_to_power_series S c := by
  ext n; simp [integer_sequence_to_power_series]

theorem map_scaled_power_series (φ : R →+* S) (c : ℕ → ℤ) (ζ : R) (l b : ℕ) :
    PowerSeries.map φ (scaled_integer_power_series c ζ l b) = scaled_integer_power_series c (φ ζ) l b := by
  ext n; simp [scaled_integer_power_series]

theorem eval_eq_subst_modular_forms_q_expansion (c : ℕ → ℤ) (l b : ℕ) : scaled_integer_power_series c (1 : R) l b = integer_sequence_to_power_series R c := by
  ext n; simp [scaled_integer_power_series, integer_sequence_to_power_series]

theorem teichmuller_expansion_vanishes (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    algebraic_expression_lxyz l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  unfold algebraic_expression_lxyz
  rw [Finset.prod_const, Finset.card_range,
    ← frob (PowerSeries.expand l hl.ne_zero Y - PowerSeries.X ^ (l - 1) * Y),
    ← frob (PowerSeries.expand l hl.ne_zero Y)]
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X]
  ring

end Algebra

section Disc

def unit_disk_convergent_subring : Subring (PowerSeries ℂ) where
  carrier := {f | ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n}
  zero_mem' _ _ _ := by simp
  one_mem' _ _ _ := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn]
  add_mem' {f g} hf hg r h0 h1 := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((hf r h0 h1).add (hg r h0 h1))
    rw [map_add, ← add_mul]
    gcongr
    exact norm_add_le _ _
  neg_mem' {f} hf r h0 h1 := by simpa using hf r h0 h1
  mul_mem' {f g} hf hg r h0 h1 := by
    have key := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n) (g := fun n ↦ ‖PowerSeries.coeff n g‖ * r ^ n)
      (by simpa [abs_of_nonneg h0] using hf r h0 h1) (by simpa [abs_of_nonneg h0] using hg r h0 h1)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) key
    rw [PowerSeries.coeff_mul]
    calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * r ^ n
        ≤ (∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖) * r ^ n := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
      _ = ∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * r ^ p.1 * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hp, pow_add]
          ring
      _ ≤ _ := Real.le_norm_self _

variable {u : ℂ}

theorem summable_on_unit_disk {f : PowerSeries ℂ} (hf : f ∈ unit_disk_convergent_subring)
    (hu : ‖u‖ < 1) : Summable fun n ↦ ‖PowerSeries.coeff n f * u ^ n‖ := by
  simpa [norm_mul, norm_pow] using hf ‖u‖ (norm_nonneg u) hu

def eval_unit_disk (u : ℂ) (hu : ‖u‖ < 1) : unit_disk_convergent_subring →+* ℂ where
  toFun f := ∑' n, PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [PowerSeries.coeff_one, hn]]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_on_unit_disk f.2 hu) (summable_on_unit_disk g.2 hu)]
    refine tsum_congr fun n ↦ ?_
    rw [MulMemClass.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  map_zero' := by simp
  map_add' f g := by
    rw [← (summable_on_unit_disk f.2 hu).of_norm.tsum_add
      (summable_on_unit_disk g.2 hu).of_norm]
    refine tsum_congr fun n ↦ ?_
    simp [add_mul]

theorem has_sum_eval_unit_disk (hu : ‖u‖ < 1) (f : unit_disk_convergent_subring) :
    HasSum (fun n ↦ PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n) (eval_unit_disk u hu f) :=
  (summable_on_unit_disk f.2 hu).of_norm.hasSum

theorem X_in_unit_disk_subring : (PowerSeries.X : PowerSeries ℂ) ∈ unit_disk_convergent_subring :=
  fun _ _ _ ↦ summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    simp [PowerSeries.coeff_X, Finset.mem_singleton.not.mp hn]

theorem has_sum_X_eval :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) u := by
  simpa using hasSum_single
    (f := fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) 1
    fun n hn ↦ by simp [PowerSeries.coeff_X, hn]

theorem expand_preserves_unit_disk {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ}
    (hf : f ∈ unit_disk_convergent_subring) : PowerSeries.expand k hk f ∈ unit_disk_convergent_subring := by
  intro r h0 h1
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.summable_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using
      hf (r ^ k) (by positivity) (pow_lt_one₀ h0 h1 hk)

theorem expand_eval_eq_subst {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ} {s : ℂ}
    (h : HasSum (fun n ↦ PowerSeries.coeff n f * (u ^ k) ^ n) s) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.expand k hk f) * u ^ n) s := by
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using h

theorem dominated_by_unit_disk {f g : PowerSeries ℂ} (hf : f ∈ unit_disk_convergent_subring)
    (h : ∀ n, ‖PowerSeries.coeff n g‖ ≤ ‖PowerSeries.coeff n f‖) : g ∈ unit_disk_convergent_subring :=
  fun r h0 h1 ↦ (hf r h0 h1).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by gcongr; exact h n

theorem modular_form_in_unit_disk {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n ↦ a n * Function.Periodic.qParam 1 τ ^ n) :
    PowerSeries.mk a ∈ unit_disk_convergent_subring := by
  intro r h0 h1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, r < ‖Function.Periodic.qParam 1 τ‖ := by
    have hy0 : (0 : ℝ) < (1 - r) / 16 := by linarith
    refine ⟨⟨((1 - r) / 16 : ℝ) * Complex.I, by simpa using hy0⟩, ?_⟩
    rw [Function.Periodic.norm_qParam]
    calc r < -2 * Real.pi * ((1 - r) / 16) / 1 + 1 := by nlinarith [Real.pi_le_four]
      _ ≤ Real.exp (-2 * Real.pi * ((1 - r) / 16) / 1) := Real.add_one_le_exp _
      _ = _ := by simp
  set s := ‖Function.Periodic.qParam 1 τ‖
  have hs0 : 0 < s := h0.trans_lt hτ
  have ht := (h τ).tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ (r / s) ^ n)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hτ)) ?_
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  rw [norm_mul, norm_pow] at hn
  rw [Real.norm_of_nonneg (by positivity), PowerSeries.coeff_mk]
  calc ‖a n‖ * r ^ n = ‖a n‖ * s ^ n * (r / s) ^ n := by
        rw [div_pow]; field_simp
    _ ≤ 1 * (r / s) ^ n := by gcongr
    _ = (r / s) ^ n := one_mul _

end Disc

section Expansion

theorem product_decomposition_modular_forms_q_expansion (hl : l.Prime) (g : ℕ × ℕ × ℕ → ℂ) :
    ∏ x ∈ divisors_antidiagonal_triple_set l, g x = g (l, 0, 1) * ∏ b ∈ Finset.range l, g (1, b, l) := by
  have h_set_eq_singleton : divisors_antidiagonal_triple_set l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
    ext ⟨a, b, d⟩
    simp only [mem_factorization_set_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨block_sign_matrix, -, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩
      rcases hl.eq_one_or_self_of_dvd a ⟨d, block_sign_matrix.symm⟩ with ha | ha
      · subst ha
        exact Or.inr ⟨b, by omega, rfl, rfl, by omega⟩
      · subst ha
        have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (block_sign_matrix.trans (mul_one a).symm)
        exact Or.inl ⟨rfl, by omega, hd⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨b', hb', rfl, rfl, rfl⟩)
      · exact ⟨mul_one _, hl.ne_zero, zero_lt_one⟩
      · exact ⟨one_mul _, hl.ne_zero, hb'⟩
  rw [h_set_eq_singleton, Finset.prod_insert, Finset.prod_image]
  · intro x _ y _ h
    simpa using h
  · rintro h
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hb
    exact hl.one_lt.ne hb.1

theorem teichmuller_has_sum_formula (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * e4_cubed_over_discriminant τ)) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (algebraic_expression_lxyz l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series ℂ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series ℂ c)))
        (fun b ↦ scaled_integer_power_series c (Complex.exp (2 * Real.pi * Complex.I / l)) l b)) *
          Function.Periodic.qParam l τ ^ n)
      (Function.Periodic.qParam l τ ^ (2 * l * l) *
        ((∏ x ∈ divisors_antidiagonal_triple_set l, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ))) +
          (e4_cubed_over_discriminant τ ^ l - e4_cubed_over_discriminant τ) ^ 2)) := by
  have h_last_bound_2 := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l h_last_bound_2
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with ht_def
  have h_kernel_2 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_last_bound_2
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have left_kernel_of_one_minus_eps : integer_sequence_to_power_series ℂ c ∈ unit_disk_convergent_subring := modular_form_in_unit_disk fun τ ↦ (hc τ).summable
  have hE := expand_preserves_unit_disk h_last_bound_2 left_kernel_of_one_minus_eps
  have h_idempotent := expand_preserves_unit_disk h_last_bound_2 hE
  have hW (b : ℕ) : scaled_integer_power_series c ζ l b ∈ unit_disk_convergent_subring :=
    dominated_by_unit_disk left_kernel_of_one_minus_eps fun n ↦ by
      simp [scaled_integer_power_series, integer_sequence_to_power_series, hprim.norm'_eq_one h_last_bound_2]
  let quaternion_lie_algebra_lift : unit_disk_convergent_subring := algebraic_expression_lxyz l ⟨_, X_in_unit_disk_subring⟩ ⟨_, hE⟩ ⟨_, h_idempotent⟩
    fun b ↦ ⟨_, hW b⟩
  have k_subset_s := ring_hom_commutes_with_expression (l := l) unit_disk_convergent_subring.subtype ⟨_, X_in_unit_disk_subring⟩
    ⟨_, hE⟩ ⟨_, h_idempotent⟩ fun b ↦ ⟨_, hW b⟩
  simp only [Subring.subtype_apply] at k_subset_s
  rw [← k_subset_s]
  convert has_sum_eval_unit_disk hT quaternion_lie_algebra_lift using 1
  have h_residual_in_adjoin_2 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ divisors_antidiagonal_triple_set l :=
    mem_factorization_set_iff.mpr ⟨mul_one l, h_last_bound_2, zero_lt_one⟩
  have quotient_mv_poly_prop {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ divisors_antidiagonal_triple_set l :=
    mem_factorization_set_iff.mpr ⟨one_mul l, h_last_bound_2, hb⟩
  have integral_valued_implies_bounded_denominator : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [ht_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h_q_ne_zero : Function.Periodic.qParam 1 (triple_to_upper_half_plane (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [ht_def, Function.Periodic.qParam, factorization_triple_to_complex h_residual_in_adjoin_2, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have h_choose_property (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (triple_to_upper_half_plane (1, b, l) τ) = ζ ^ b * T := by
    simp only [ht_def, ζ, Function.Periodic.qParam, factorization_triple_to_complex (quotient_mv_poly_prop hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have subtype_injection : eval_unit_disk T hT ⟨_, X_in_unit_disk_subring⟩ = T :=
    (has_sum_eval_unit_disk hT _).unique has_sum_X_eval
  have modular_function_lifted_from_index : eval_unit_disk T hT ⟨_, hE⟩ = T ^ l * e4_cubed_over_discriminant τ :=
    (has_sum_eval_unit_disk hT _).unique <| expand_eval_eq_subst h_last_bound_2 <| by
      simpa [integer_sequence_to_power_series, integral_valued_implies_bounded_denominator] using hc τ
  have eval_unit_disk_eq : eval_unit_disk T hT ⟨_, h_idempotent⟩ = (T ^ l) ^ l * e4_cubed_over_discriminant (triple_to_upper_half_plane (l, 0, 1) τ) :=
    (has_sum_eval_unit_disk hT _).unique <| expand_eval_eq_subst h_last_bound_2 <| expand_eval_eq_subst h_last_bound_2 <| by
      simpa [integer_sequence_to_power_series, h_q_ne_zero] using hc (triple_to_upper_half_plane (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have case_q_with_opaque_pair (b : ℕ) (hb : b < m + 1) :
      eval_unit_disk T hT ⟨_, hW b⟩ = T * e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ) := by
    refine (has_sum_eval_unit_disk hT _).unique ?_
    have := (hc (triple_to_upper_half_plane (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [h_choose_property b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [scaled_integer_power_series, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [ring_hom_commutes_with_expression, subtype_injection, modular_function_lifted_from_index, eval_unit_disk_eq, product_decomposition_modular_forms_q_expansion hl]
  unfold algebraic_expression_lxyz
  simp only [Nat.add_sub_cancel]
  have H_product_rule : ∏ b ∈ Finset.range (m + 1),
      (T ^ (m + 1) * e4_cubed_over_discriminant τ - T ^ m * eval_unit_disk T hT ⟨_, hW b⟩) =
      (T ^ (m + 1)) ^ (m + 1) *
        ∏ b ∈ Finset.range (m + 1), (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1),
          T ^ (m + 1) * (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [case_q_with_opaque_pair b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [H_product_rule]
  ring

theorem coeff_in_ideal_span (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (n : ℕ) :
    PowerSeries.coeff n (algebraic_expression_lxyz l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series _ c)))
        (fun b ↦ scaled_integer_power_series c ζ l b)) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have h_root_unity : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have l_eq_x : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, h_root_unity] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr l_eq_x
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h : PowerSeries.map π (algebraic_expression_lxyz l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series _ c)))
        (fun b ↦ scaled_integer_power_series c ζ l b)) =
      PowerSeries.map ι (algebraic_expression_lxyz l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (integer_sequence_to_power_series _ c)))
        (fun _ ↦ integer_sequence_to_power_series _ c)) := by
    simp only [ring_hom_commutes_with_expression, PowerSeries.map_expand, PowerSeries.map_X, map_integer_power_series,
      map_scaled_power_series, h_root_unity, eval_eq_subst_modular_forms_q_expansion]
  rw [h, teichmuller_expansion_vanishes hl, map_zero, map_zero]

end Expansion

theorem exists_teichmuller_integral_construction (hl : l.Prime) :
    ∃ ζ : integralClosure ℤ ℂ, (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l) ∧
      ∃ c : ℕ → integralClosure ℤ ℂ, (∀ n, c n ∈ Ideal.span {1 - ζ}) ∧
        hasSum_qexp_modular_form l (2 * l * l) c fun τ ↦
          (∏ x ∈ divisors_antidiagonal_triple_set l, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ))) +
            (e4_cubed_over_discriminant τ ^ l - e4_cubed_over_discriminant τ) ^ 2 := by
  obtain ⟨c, -, -, hc⟩ := j_function_integer_coefficients
  have hint : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / l)) :=
    (Complex.isPrimitiveRoot_exp l hl.ne_zero).isIntegral hl.pos
  let ζ : integralClosure ℤ ℂ := ⟨_, hint⟩
  refine ⟨ζ, rfl, _, coeff_in_ideal_span hl c rfl, fun τ ↦ ?_⟩
  convert teichmuller_has_sum_formula hl hc τ using 3 with n
  rw [← PowerSeries.coeff_map, ring_hom_commutes_with_expression]
  simp only [PowerSeries.map_expand, PowerSeries.map_X, map_integer_power_series, map_scaled_power_series]
  rfl

end modular_forms_q_expansion
