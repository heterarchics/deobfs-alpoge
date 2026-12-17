import Mathlib

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

class has_nat_size (α : Type) where
  sz : α → ℕ

export has_nat_size (sz)

instance : has_nat_size ℕ := ⟨id⟩
instance : has_nat_size ℤ := ⟨Int.natAbs⟩
instance : has_nat_size ℝ := ⟨fun x => ⌈|x|⌉₊⟩
instance : has_nat_size Unit := ⟨fun _ => 0⟩
instance {α β : Type} [has_nat_size α] [has_nat_size β] : has_nat_size (α × β) := ⟨fun p => sz p.1 + sz p.2⟩
instance {α : Type} [has_nat_size α] {J : α → Type} : has_nat_size (Σ a, J a) := ⟨fun p => sz p.1⟩
instance {α : Type} [has_nat_size α] {p : α → Prop} : has_nat_size (Subtype p) := ⟨fun a => sz a.1⟩

variable {α β γ : Type} [has_nat_size α] [has_nat_size β] [has_nat_size γ]

@[fun_prop]
def admissible_growth (f : α → β) : Prop := ∃ B : ℕ → ℕ, Computable B ∧ Monotone B ∧ ∀ a, sz (f a) ≤ B (sz a)

def uniform_measure_bound (J : α → Type) : Prop := (∀ a, Finite (J a)) ∧ admissible_growth fun a => Nat.card (J a)

def mv_poly_size {σ : Type} (p : MvPolynomial σ ℤ) : ℕ := p.totalDegree + ∑ m ∈ p.support, (p.coeff m).natAbs

@[simp] theorem size_nat_eq_self (n : ℕ) : sz n = n := rfl
theorem size_int_eq_natAbs (n : ℤ) : sz n = n.natAbs := rfl
theorem size_real_eq_ceil_abs (x : ℝ) : sz x = ⌈|x|⌉₊ := rfl
@[simp] theorem size_prod_eq_add (p : α × β) : sz p = sz p.1 + sz p.2 := rfl
@[simp] theorem size_sigma_eq_fst {J : α → Type} (p : Σ a, J a) : sz p = sz p.1 := rfl
theorem abs_le_size_real (x : ℝ) : |x| ≤ (sz x : ℕ) := Nat.le_ceil _
theorem size_real_le_iff_abs_le {x : ℝ} {n : ℕ} : sz x ≤ n ↔ |x| ≤ n := Nat.ceil_le

theorem partial_sum_computable {B : ℕ → ℕ} (h : Computable B) : Computable fun n => ∑ i ∈ Finset.range (n + 1), B i := by
  have : Computable fun n : ℕ => (Nat.rec (B 0) (fun i s => s + B (i + 1)) n : ℕ) :=
    Computable.nat_rec Computable.id (Computable.const (B 0))
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (h.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine this.of_eq fun n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

namespace admissible_growth

theorem bounded_measurable_implies_lp2_nonneg {f : α → β} {B : ℕ → ℕ} (h : Computable B) (le : ∀ a, sz (f a) ≤ B (sz a)) : admissible_growth f :=
  ⟨_, partial_sum_computable h, fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h)), fun a =>
    (le a).trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _))⟩

theorem computable_nat_implies {B : ℕ → ℕ} (h : Computable B) : admissible_growth B := bounded_measurable_implies_lp2_nonneg h fun _ => le_rfl

theorem of_size_dominated {f : α → β} {g : α → γ} (h : admissible_growth g) (le : ∀ a, sz (f a) ≤ sz (g a)) : admissible_growth f :=
  let ⟨B, c, m, b⟩ := h; ⟨B, c, m, fun a => (le a).trans (b a)⟩

theorem weight_dominate {f g : α → ℕ} (h : admissible_growth g) (le : ∀ a, f a ≤ g a) : admissible_growth f := h.of_size_dominated le

theorem of_abs_le_dominated {f g : α → ℝ} (h : admissible_growth g) (le : ∀ a, |f a| ≤ g a) : admissible_growth f :=
  h.of_size_dominated fun a => Nat.ceil_mono ((le a).trans (le_abs_self _))

@[fun_prop] theorem id' : admissible_growth fun a : α => a := ⟨id, Computable.id, monotone_id, fun _ => le_rfl⟩

@[fun_prop] theorem const (b : β) : admissible_growth fun _ : α => b :=
  ⟨fun _ => sz b, Computable.const _, monotone_const, fun _ => le_rfl⟩

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => f (g a) :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B (B' n), c.comp c', m.comp m', fun a => (b _).trans (m (b' a))⟩

@[fun_prop] theorem size {f : α → β} (h : admissible_growth f) : admissible_growth fun a => sz (f a) := h

@[fun_prop] theorem fst_3 {f : α → β × γ} (h : admissible_growth f) : admissible_growth fun a => (f a).1 := h.of_size_dominated fun _ => Nat.le_add_right _ _

@[fun_prop] theorem snd {f : α → β × γ} (h : admissible_growth f) : admissible_growth fun a => (f a).2 := h.of_size_dominated fun _ => Nat.le_add_left _ _

@[fun_prop] theorem add {f g : α → ℕ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => f a + g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n + B' n, Primrec.nat_add.to_comp.comp c c', m.add m', fun a => Nat.add_le_add (b a) (b' a)⟩

@[fun_prop] theorem prod_mk_2 {f : α → β} {g : α → γ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => (f a, g a) :=
  hf.size.add hg.size

@[fun_prop] theorem approx_pi {J : β → Type} {f : α → Σ b, J b} (h : admissible_growth f) : admissible_growth fun a => (f a).1 := h

theorem sigma_mk {J : β → Type} {f : α → β} (h : admissible_growth f) (j : ∀ a, J (f a)) :
    admissible_growth fun a => (⟨f a, j a⟩ : Σ b, J b) := h

@[fun_prop] theorem val {p : β → Prop} {f : α → Subtype p} (h : admissible_growth f) : admissible_growth fun a => (f a).1 := h

@[fun_prop] theorem mul {f g : α → ℕ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => f a * g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n * B' n, Primrec.nat_mul.to_comp.comp c c', m.mul' m', fun a => Nat.mul_le_mul (b a) (b' a)⟩

@[fun_prop] theorem pow {f g : α → ℕ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => f a ^ g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  have le {x y x' y' : ℕ} (h : x ≤ x' + 1) (h' : y ≤ y') : x ^ y ≤ (x' + 1) ^ y' :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h')
  ⟨fun n => (B n + 1) ^ B' n, (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.succ.comp c) c',
    fun _ _ h => le (Nat.succ_le_succ (m h)) (m' h), fun a => le ((b a).trans (Nat.le_succ _)) (b' a)⟩

@[fun_prop] theorem sub_2 {f g : α → ℕ} (hf : admissible_growth f) : admissible_growth fun a => f a - g a := hf.weight_dominate fun _ => Nat.sub_le _ _

@[fun_prop] theorem property_closed_under_division {f g : α → ℕ} (hf : admissible_growth f) : admissible_growth fun a => f a / g a := hf.weight_dominate fun _ => Nat.div_le_self _ _

@[fun_prop] theorem max {f g : α → ℕ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => max (f a) (g a) :=
  (hf.add hg).weight_dominate fun _ => by omega

@[fun_prop] theorem nat_factorial {f : α → ℕ} (hf : admissible_growth f) : admissible_growth fun a => (f a).factorial :=
  (hf.pow hf).weight_dominate fun _ => Nat.factorial_le_pow _

@[fun_prop] theorem nat_coe_real {f : α → ℕ} (hf : admissible_growth f) : admissible_growth fun a => (f a : ℝ) :=
  hf.of_size_dominated fun _ => size_real_le_iff_abs_le.2 (by simp)

@[fun_prop] theorem nat_coe_int {f : α → ℕ} (hf : admissible_growth f) : admissible_growth fun a => (f a : ℤ) := hf

@[fun_prop] theorem int_neg {f : α → ℤ} (hf : admissible_growth f) : admissible_growth fun a => -f a :=
  hf.of_size_dominated fun _ => (Int.natAbs_neg _).le

@[fun_prop] theorem int_nat_abs {f : α → ℤ} (hf : admissible_growth f) : admissible_growth fun a => (f a).natAbs := hf

@[fun_prop] theorem ceil_power_op {f : α → ℝ} (hf : admissible_growth f) : admissible_growth fun a => ⌈f a⌉₊ :=
  hf.of_size_dominated fun a => Nat.ceil_mono (le_abs_self (f a))

@[fun_prop] theorem real_abs {f : α → ℝ} (hf : admissible_growth f) : admissible_growth fun a => |f a| := hf.of_size_dominated fun _ => by simp [size_real_eq_ceil_abs]

@[fun_prop] theorem neg_mem_2 {f : α → ℝ} (hf : admissible_growth f) : admissible_growth fun a => -f a := hf.of_size_dominated fun _ => by simp [size_real_eq_ceil_abs]

@[fun_prop] theorem real_add {f g : α → ℝ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => f a + g a :=
  (hf.size.add hg.size).of_size_dominated fun _ => size_real_le_iff_abs_le.2 ((abs_add_le _ _).trans (by
    simpa using add_le_add (abs_le_size_real _) (abs_le_size_real _)))

@[fun_prop] theorem real_sub {f g : α → ℝ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => f a - g a := by
  simpa [sub_eq_add_neg] using hf.real_add hg.neg_mem_2

@[fun_prop] theorem real_mul {f g : α → ℝ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => f a * g a :=
  (hf.size.mul hg.size).of_size_dominated fun _ => size_real_le_iff_abs_le.2 (by
    simpa [abs_mul] using mul_le_mul (abs_le_size_real _) (abs_le_size_real _) (abs_nonneg _) (Nat.cast_nonneg _))

@[fun_prop] theorem real_rpow_nat {f : α → ℝ} {g : α → ℕ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => f a ^ g a :=
  (hf.size.pow hg).of_size_dominated fun _ => size_real_le_iff_abs_le.2 (by
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_le_size_real _) _)

@[fun_prop] theorem max_of_two {f g : α → ℝ} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => Max.max (f a) (g a) :=
  (hf.real_abs.real_add hg.real_abs).of_abs_le_dominated fun _ => (abs_max_le_max_abs_abs).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

@[fun_prop] theorem exp {f : α → ℝ} (hf : admissible_growth f) : admissible_growth fun a => Real.exp (f a) :=
  ((const (Real.exp 1)).real_rpow_nat hf.size).of_abs_le_dominated fun a => by
    rw [Real.abs_exp, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (abs_le_size_real _))

@[fun_prop] theorem div_const_of_bounded {f : α → ℝ} (hf : admissible_growth f) (c : ℝ) : admissible_growth fun a => f a / c := hf.real_mul (const c⁻¹)

theorem log_of_nat_bounded {f : α → ℕ} (hf : admissible_growth f) : admissible_growth fun a => Real.log (f a) :=
  hf.nat_coe_real.of_abs_le_dominated fun a => by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)

theorem log_of_bounded {f : α → ℝ} (hf : admissible_growth f) (hi : admissible_growth fun a => (f a)⁻¹) : admissible_growth fun a => Real.log (f a) :=
  (hf.real_abs.real_add hi.real_abs).of_abs_le_dominated fun a => by
    have h1 := Real.log_le_self (abs_nonneg (f a))
    have h2 := Real.log_le_self (abs_nonneg (f a)⁻¹)
    rw [Real.log_abs] at h1 h2
    rw [Real.log_inv] at h2
    have := abs_nonneg (f a)
    have := abs_nonneg (f a)⁻¹
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_bound_on_sigma {J : α → Type} {f : (Σ a, J a) → β} (h : admissible_growth f) :
    ∃ c : α → ℕ, admissible_growth c ∧ ∀ a j, sz (f ⟨a, j⟩) ≤ c a :=
  let ⟨B, c, m, b⟩ := h; ⟨fun a => B (sz a), ⟨B, c, m, fun _ => le_rfl⟩, fun a j => b ⟨a, j⟩⟩

theorem bound {f : α → ℝ} (h : admissible_growth f) : ∃ B : ℕ → ℕ, admissible_growth B ∧ Monotone B ∧ ∀ a, |f a| ≤ B (sz a) :=
  let ⟨B, c, m, b⟩ := h; ⟨B, computable_nat_implies c, m, fun a => size_real_le_iff_abs_le.1 (b a)⟩

theorem iterate {G : ℕ → ℕ} (h : admissible_growth G) : ∃ H : ℕ → ℕ, admissible_growth H ∧ Monotone H ∧ ∀ (x : ℕ → ℕ) (n b : ℕ), n ≤ b → x 0 ≤ b →
    (∀ i < n, ∃ c ≤ x i + b, x (i + 1) ≤ G c) → x n ≤ H b := by
  obtain ⟨B, c, m, le⟩ := h
  let F : ℕ → ℕ → ℕ := fun b n => Nat.rec b (fun _ s => s + B (s + b)) n
  have cF : Computable fun b => F b b := Computable.nat_rec Computable.id Computable.id
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (c.comp
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) Computable.fst))).to₂
  obtain ⟨H, cH, scaled_square_minus_one, scaled_square_minus_linear_minus_one⟩ := computable_nat_implies cF
  refine ⟨H, computable_nat_implies cH, scaled_square_minus_one, fun x n b hn h0 hs => le_trans ?_ (scaled_square_minus_linear_minus_one b)⟩
  have mono : Monotone (F b) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
  refine le_trans ?_ (mono hn)
  clear hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := hs n (Nat.lt_succ_self n)
    have := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    exact h2.trans ((le c).trans ((m (h1.trans (Nat.add_le_add_right this b))).trans (Nat.le_add_left _ _)))

end admissible_growth

namespace uniform_measure_bound
variable {J J' : α → Type}

theorem fin {n : α → ℕ} (h : admissible_growth n) : uniform_measure_bound fun a => Fin (n a) := ⟨fun _ => inferInstance, by simpa using h⟩

theorem const (ι : Type) [Finite ι] : uniform_measure_bound fun _ : α => ι := ⟨fun _ => inferInstance, .const _⟩

theorem comp (h : uniform_measure_bound J) {f : β → α} (hf : admissible_growth f) : uniform_measure_bound fun b => J (f b) := ⟨fun _ => h.1 _, h.2.comp hf⟩

theorem injective_transfer (h : uniform_measure_bound J) (e : ∀ a, J' a → J a) (he : ∀ a, Function.Injective (e a)) : uniform_measure_bound J' :=
  have := h.1; ⟨fun a => .of_injective _ (he a), h.2.weight_dominate fun a => Nat.card_le_card_of_injective _ (he a)⟩

theorem subtype_bounded (h : uniform_measure_bound J) (p : ∀ a, J a → Prop) : uniform_measure_bound fun a => {j // p a j} :=
  h.injective_transfer (fun _ j => j.1) fun _ => Subtype.val_injective

theorem finprod_2 (h : uniform_measure_bound J) (h' : uniform_measure_bound J') : uniform_measure_bound fun a => J a × J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.mul h'.2⟩

theorem growth_bound_finset_sum (h : uniform_measure_bound J) (h' : uniform_measure_bound J') : uniform_measure_bound fun a => J a ⊕ J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.add h'.2⟩

theorem option (h : uniform_measure_bound J) : uniform_measure_bound fun a => Option (J a) :=
  have := h.1; ⟨fun _ => inferInstance, by simpa using h.2.add (.const 1)⟩

theorem measurable_fun_imp (h : uniform_measure_bound J) (h' : uniform_measure_bound J') : uniform_measure_bound fun a => J a → J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa [Nat.card_fun] using h'.2.pow h.2⟩

theorem finite_witness_for_adjoin (h : uniform_measure_bound J) : uniform_measure_bound fun a => Finset (J a) :=
  (h.measurable_fun_imp (const Prop)).injective_transfer (fun _ s j => j ∈ s) fun _ _ _ e => Finset.ext fun j => iff_of_eq (congrFun e j)

theorem approx_pi (h : uniform_measure_bound J) {I : ∀ a, J a → Type} (h' : uniform_measure_bound fun p : Σ a, J a => I p.1 p.2) : uniform_measure_bound fun a => Σ j, I a j := by
  have := h.1
  have f : ∀ a j, Finite (I a j) := fun a j => h'.1 ⟨a, j⟩
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := h'.2.exists_bound_on_sigma
  refine ⟨fun _ => inferInstance, (h.2.mul matrix_product_identity_implication).weight_dominate fun a => ?_⟩
  have := Fintype.ofFinite (J a)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => hc a j).trans (by simp)

end uniform_measure_bound

example (f : ℕ × ℝ → ℝ) (hf : admissible_growth f) : admissible_growth fun p : ℕ × ℕ × ℝ => f (p.1 ^ 2 + p.2.1, p.2.2 * (p.1 + 1)) + 3 * p.1 := by
  fun_prop

end bounded_height_framework.algebraic_independence_bounding
