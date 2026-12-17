module

public import Mathlib

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y : V → Type}

def tensor_contraction [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ y : ∀ v, Y v, (∏ v, A v (x v) (y v)) * T y

def approximation_data_structure_inner_product_convergence [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, ∀ x, S x = tensor_contraction A T x

def integer_representable [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℤ, ∀ x, S x = tensor_contraction (fun v a b => (A v a b : ℚ)) T x

def add_params (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (z : ∀ v, X v × Y v) : ℚ :=
  S (fun v => (z v).1) * T fun v => (z v).2

def indexed_mul {ι : Type} [Fintype ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ) (z : ∀ v, ∀ i, X i v) : ℚ :=
  ∏ i, T i fun v => z v i

def power_2 (n : ℕ) (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin n → X v) : ℚ := ∏ i, T fun v => z v i

def push (h : V → V') (T : (∀ v, X v) → ℚ) (z : V' → ∀ v, X v) : ℚ := T fun v => z (h v) v

def constant_on_finset_indicator {A : Type} [DecidableEq A] (S : Finset V) (z : V → A) : ℚ :=
  if ∀ u ∈ S, ∀ v ∈ S, z u = z v then 1 else 0

def eval_at_o {A : Type} (u : V) (G : A → (∀ v, X v) → ℚ) (z : ∀ v, X v × A) : ℚ := G (z u).2 fun v => (z v).1

def Integral (T : (∀ v, X v) → ℚ) : Prop := ∀ x, ∃ n : ℤ, T x = n

def sign_type_apply [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → SignType)
    (T : (∀ v, Y v) → ℚ) : (∀ v, X v) → ℚ :=
  tensor_contraction (fun v a b => (A v a b : ℚ)) T

def approximation_property_entropy_decomposition_determinant_2 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (θ acc : ℝ) (J : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (A : Fin J → ∀ v, X v → Y v → SignType) (h : Fin J → ℕ) (Z : (∀ v, X v) → ℤ), ∀ x,
    |θ * S x - ∑ j, (sign_type_apply (A j) T x : ℝ) / 2 ^ h j - Z x| ≤ acc

structure growth_class_entropy_decomposition_determinant_2 where
  mem : Set (ℝ → ℝ)
  const : ∀ n₀ : ℝ, (fun _ => n₀) ∈ mem
  max : ∀ f ∈ mem, ∀ g ∈ mem, ∃ h ∈ mem, ∀ C ≥ 1, f C ≤ h C ∧ g C ≤ h C
  lin : ∀ f ∈ mem, ∀ K ≥ (1 : ℝ), ∃ h ∈ mem, ∀ C ≥ 1, K * f (K * C) + K * C ≤ h C

def growth_class_entropy_decomposition_determinant_2.growth_class_universal_entropy_decomposition_determinant_2 : growth_class_entropy_decomposition_determinant_2 where
  mem := Set.univ
  const _ := trivial
  max f _ g _ := ⟨fun C => Max.max (f C) (g C), trivial, fun _ _ => ⟨le_max_left .., le_max_right ..⟩⟩
  lin f _ K _ := ⟨fun C => K * f (K * C) + K * C, trivial, fun _ _ => le_rfl⟩

def growth_class_entropy_decomposition_determinant_2.growth_class_polynomial_entropy_decomposition_determinant_2 (A : ℕ) (hA : 1 ≤ A) : growth_class_entropy_decomposition_determinant_2 where
  mem := {f | ∃ n₀ : ℝ, ∀ C ≥ 1, f C ≤ n₀ * C ^ A}
  const n₀ := ⟨|n₀|, fun C hC => (le_abs_self n₀).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hC))⟩
  max := by
    rintro f ⟨a, ha⟩ g ⟨b, hb⟩
    refine ⟨fun C => Max.max a b * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have hp : 0 ≤ C ^ A := by positivity
    exact ⟨(ha C hC).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp),
      (hb C hC).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)⟩
  lin := by
    rintro f ⟨a, ha⟩ K hK
    refine ⟨fun C => (K * (a * K ^ A) + K) * C ^ A, ⟨_, fun _ _ => le_rfl⟩, fun C hC => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (ha (K * C) (one_le_mul_of_one_le_of_one_le hK hC)) (zero_le_one.trans hK)
    have h2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hC (by omega : A ≠ 0)) (zero_le_one.trans hK)
    rw [mul_pow] at h1
    show _ ≤ (K * (a * K ^ A) + K) * C ^ A
    linarith

def subexponential_approximation (O : growth_class_entropy_decomposition_determinant_2) [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    Prop :=
  ∀ η : ℝ, 0 < η → ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ approximation_property_entropy_decomposition_determinant_2 θ (Real.exp (-C * n)) J (power_2 n S) (power_2 n T)

def polynomial_interpolation_condition_entropy_decomposition_determinant_2 [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∀ x, ∀ i ≤ e, (∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * Polynomial.C (T z)).coeff i = if i = e then S x else 0

structure valuation_data_entropy_decomposition_determinant_3 (P : Type) : Type 1 where
  V : Type
  X : V → Type
  [fintype_v : Fintype V]
  [decidable_eq_val : DecidableEq V]
  [mul_fintype : ∀ v, Fintype (X v)]
  T : (∀ v, X v) → ℚ
  y : V → P

attribute [instance] valuation_data_entropy_decomposition_determinant_3.fintype_v valuation_data_entropy_decomposition_determinant_3.decidable_eq_val valuation_data_entropy_decomposition_determinant_3.mul_fintype

abbrev mk_valuation_data_entropy_decomposition_determinant {P : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ) (y : V → P) :
    valuation_data_entropy_decomposition_determinant_3 P :=
  ⟨V, X, T, y⟩

noncomputable def valuation_data_entropy_decomposition_determinant_3.log_card_sum {P : Type} (x : valuation_data_entropy_decomposition_determinant_3 P) : ℝ := ∑ v, Real.log (Fintype.card (x.X v))

def valuation_data_entropy_decomposition_determinant_3.support_bounded {P : Type} (x : valuation_data_entropy_decomposition_determinant_3 P) (N : ℝ) : Prop :=
  ∃ A : ∀ v, Finset (x.X v), (∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) ∧ ∑ v, Real.log (A v).card ≤ N

structure valuation_class_entropy_decomposition_determinant_2 (P : Type) where
  val : valuation_data_entropy_decomposition_determinant_3 P → ℝ
  zero : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (y : V → P),
    val (mk_valuation_data_entropy_decomposition_determinant (0 : (∀ v, X v) → ℚ) y) = 0
  mono : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), approximation_data_structure_inner_product_convergence S T → S ≠ 0 → val (mk_valuation_data_entropy_decomposition_determinant S y) ≤ val (mk_valuation_data_entropy_decomposition_determinant T y)
  mul : ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), S ≠ 0 → T ≠ 0 →
    val (mk_valuation_data_entropy_decomposition_determinant (add_params S T) y) = val (mk_valuation_data_entropy_decomposition_determinant S y) + val (mk_valuation_data_entropy_decomposition_determinant T y)
  push : ∀ {V V' : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X v)] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P), T ≠ 0 →
    val (mk_valuation_data_entropy_decomposition_determinant (push h T) y) = val (mk_valuation_data_entropy_decomposition_determinant T (y ∘ h))
  add : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (S T : (∀ v, X v) → ℚ)
    (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 → val (mk_valuation_data_entropy_decomposition_determinant (S + T) y) ≤ max (val (mk_valuation_data_entropy_decomposition_determinant S y)) (val (mk_valuation_data_entropy_decomposition_determinant T y)) +
      val (mk_valuation_data_entropy_decomposition_determinant (constant_on_finset_indicator (A := Bool) (univ : Finset V)) y)
  main_conclusion_from_eleven_hypotheses_integral_section_main : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (mk_valuation_data_entropy_decomposition_determinant T y) = 0

namespace valuation_class_entropy_decomposition_determinant_2
variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P)

noncomputable def g [Fintype V] [DecidableEq V] (y : V → P) : ℝ :=
  F.val (mk_valuation_data_entropy_decomposition_determinant (constant_on_finset_indicator (A := Bool) (univ : Finset V)) y) / Real.log 2

noncomputable def d (p q : P) : ℝ := F.g ![p, q]

def valuation_data_structure_bounded_ackermann_dependence_framework (O : growth_class_entropy_decomposition_determinant_2) : Prop :=
  ∀ {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P), Integral S → Integral T → S ≠ 0 → T ≠ 0 → subexponential_approximation O S T →
    F.val (mk_valuation_data_entropy_decomposition_determinant S y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y)

abbrev universal_approximation_implies_ordering : Prop := F.valuation_data_structure_bounded_ackermann_dependence_framework growth_class_entropy_decomposition_determinant_2.growth_class_universal_entropy_decomposition_determinant_2

def equiv_structure (F G : valuation_class_entropy_decomposition_determinant_2 P) : Prop := ∀ x, F.val x ≤ G.val x

end valuation_class_entropy_decomposition_determinant_2

structure convex_space (P : Type) extends valuation_class_entropy_decomposition_determinant_2 P where
  property_transfer_to_module : P → P → ℝ → P
  d_convex_comb : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, tovaluation_class_entropy_decomposition_determinant_2.d p (property_transfer_to_module p q r) = r * tovaluation_class_entropy_decomposition_determinant_2.d p q ∧
    tovaluation_class_entropy_decomposition_determinant_2.d (property_transfer_to_module p q r) q = (1 - r) * tovaluation_class_entropy_decomposition_determinant_2.d p q

def has_four_point_property (O : growth_class_entropy_decomposition_determinant_2) : Prop :=
  ∃ F : valuation_class_entropy_decomposition_determinant_2 (Fin 4), F.valuation_data_structure_bounded_ackermann_dependence_framework O ∧ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) < F.d 0 2 + F.d 1 3

end entropy_decomposition_determinant
