import Proofs.nat_size_typeclass

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

structure positive_real where
  val : ℝ

abbrev mk_positive_real (x : ℝ) : positive_real := ⟨x⟩

instance : has_nat_size positive_real := ⟨fun x => sz x.val + sz x.val⁻¹⟩

namespace admissible_growth
variable {α : Type} [has_nat_size α]

theorem measurable_inv_of_measurable {f : α → ℝ} (h : admissible_growth f) (h' : admissible_growth fun a => (f a)⁻¹) : admissible_growth fun a => mk_positive_real (f a) := h.prod_mk_2 h'

@[fun_prop] theorem measurable_val_of_positive_real {f : α → positive_real} (h : admissible_growth f) : admissible_growth fun a => (f a).val :=
  h.of_size_dominated fun _ => Nat.le_add_right _ _

theorem measurable_inv_val_of_positive_real {f : α → positive_real} (h : admissible_growth f) : admissible_growth fun a => (f a).val⁻¹ := h.of_size_dominated fun _ => Nat.le_add_left _ _

theorem measurable_div_positive_real {f : α → ℝ} {g : α → positive_real} (hf : admissible_growth f) (hg : admissible_growth g) : admissible_growth fun a => f a / (g a).val :=
  hf.real_mul hg.measurable_inv_val_of_positive_real

theorem measurable_inv_of_ge_one (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : admissible_growth fun a => (f a)⁻¹ := (const (1 : ℝ)).of_abs_le_dominated fun a => by
  rw [abs_inv, abs_of_nonneg (zero_le_one.trans (h a))]
  exact inv_le_one_of_one_le₀ (h a)

theorem nat_to_real_inverse_is_bounded (f : α → ℕ) : admissible_growth fun a => (f a : ℝ)⁻¹ := (const (1 : ℝ)).of_abs_le_dominated fun a => by
  rw [abs_inv, Nat.abs_cast]
  exact Nat.cast_inv_le_one _

theorem bounded_ratio_of_bounded_functions {f : α → positive_real} {g : α → ℝ} (hf : admissible_growth f) (hg : admissible_growth g) (h : ∀ a, 1 ≤ g a) :
    admissible_growth fun a => mk_positive_real ((f a).val / g a) :=
  measurable_inv_of_measurable (hf.measurable_val_of_positive_real.real_mul (measurable_inv_of_ge_one g h)) (by simpa using hg.measurable_div_positive_real hf)

theorem choose {β : Type} [has_nat_size β] {Q : α → β → Prop} {B : α → ℕ} (hB : admissible_growth B) (h : ∀ a, ∃ b, sz b ≤ B a ∧ Q a b) :
    ∃ c : α → β, admissible_growth c ∧ ∀ a, Q a (c a) := by
  choose c h1 h2 using h
  exact ⟨c, hB.of_size_dominated h1, h2⟩

end admissible_growth

end bounded_height_framework.algebraic_independence_bounding
