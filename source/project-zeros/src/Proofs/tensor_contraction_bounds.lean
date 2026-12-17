module

public import Proofs.tensor_table_approximation
public import Proofs.entropy_decomposition_sign

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.tensor_sign_decomposition

variable {X Y R A B A' B' : Type}

def row_update_pair [DecidableEq X] (x : Fin 4 → X) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def dual_base_change [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) : ℤ :=
  ∑ y_sum_var_2, ∑ i₂₃, ∑ w_sum_idx, ∑ idx_sum_four, (T 0 (x 0) y_sum_var_2 w_sum_idx : ℤ) * (T 1 (x 1) y_sum_var_2 idx_sum_four : ℤ) *
    (T 2 (x 2) i₂₃ idx_sum_four : ℤ) * (T 3 (x 3) i₂₃ w_sum_idx : ℤ)

theorem multilinear_expansion_formula {N : ℕ} (t : tensor_table_structure N) (x : Fin 4 → Fin (2 ^ N)) :
    t.tensor_table_evaluate x = dual_base_change t.table x / 2 ^ t.h := by
  simp [tensor_table_structure.tensor_table_evaluate, dual_base_change]

theorem sign_type_sum_bounded [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    (x : Fin 4 → X) :
    |dual_base_change T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have key : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) c, (∀ i, |f i| ≤ c) →
      |∑ i, f i| ≤ Fintype.card ι * c := fun f c h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => h i).trans (by simp))
  unfold dual_base_change
  refine (key _ _ fun _ => key _ _ fun _ => key _ _ fun _ => key _ 1 fun _ => ?_).trans_eq
    (by push_cast; ring)
  simp only [← SignType.coe_mul]
  exact (by decide : ∀ s : SignType, |(s : ℤ)| ≤ 1) _

private theorem sum_over_injective_embedding [Fintype A] [Fintype A'] {e : A → A'} (he : Function.Injective e)
    (f : A' → ℤ) (h : ∀ a', a' ∉ Set.range e → f a' = 0) : ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ f h fun _ => rfl).symm

private theorem extend_B_invariant [Fintype A] [Fintype B] [Fintype B']
    (T : Fin 4 → X → A → B → SignType) {e : B → B'} (he : Function.Injective e) :
    dual_base_change (fun v x i => Function.extend e (T v x i) 0) = dual_base_change T := by
  funext x
  simp only [dual_base_change]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_over_injective_embedding he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_over_injective_embedding he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  simp [he.extend_apply]

private theorem extend_A_invariant [Fintype A] [Fintype A'] [Fintype B]
    (T : Fin 4 → X → A → B → SignType) {e : A → A'} (he : Function.Injective e) :
    dual_base_change (fun v x => Function.extend e (T v x) 0) = dual_base_change T := by
  funext x
  simp only [dual_base_change]
  rw [sum_over_injective_embedding he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_over_injective_embedding he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  simp [he.extend_apply]

def representable_by_tensor (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = dual_base_change T

theorem represents_sign_pattern [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ}
    (hN : p + q ≤ N) (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) :
    representable_by_tensor N (dual_base_change T) := by
  obtain ⟨eA⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨eB⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((extend_A_invariant _ eA.injective).trans
    (extend_B_invariant T eB.injective)).symm⟩

theorem representable_by_tensor.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : representable_by_tensor N f) (hN : N ≤ N') :
    representable_by_tensor N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact represents_sign_pattern T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem representable_by_tensor.comp_2 {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : representable_by_tensor N f) (a : Fin 4 → Y → SignType)
    (g : Y → X) : representable_by_tensor N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y * T v (g y) i k, funext fun y => ?_⟩
  simp only [dual_base_change, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  ring_nf

def approximable_by_representable (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, representable_by_tensor N (f i)) ∧
    ∀ x, |θ * row_update_pair x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

theorem approximable_by_representable.bound_reduction (h : approximable_by_representable (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ approximable_by_tables n J' θ acc := by
  obtain ⟨ι, _, f, hh, Z, left_kernel_of_one_minus_eps, hf, one_point_weighted_sum_probabilistic_independence_bounds⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t : ι → tensor_table_structure n := fun i => ⟨p i, hp i, hh i, T i⟩
  refine ⟨_, left_kernel_of_one_minus_eps, t ∘ (Fintype.equivFin ι).symm, Z, fun x => ?_⟩
  have := one_point_weighted_sum_probabilistic_independence_bounds x
  rw [← (Fintype.equivFin ι).symm.sum_comp] at this
  simpa [multilinear_expansion_formula, t, hT, row_update_pair, quadruple_equality_indicator] using this

private theorem sum_product_indicator_eq [Fintype R] [DecidableEq R] (x : Fin 4 → R) :
    ∑ a : R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0 : SignType) : ℤ))
      = row_update_pair x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · rw [row_update_pair, if_congr (and_congr eq_comm eq_comm) rfl rfl]
    by_cases h2 : x 2 = x 0 <;> by_cases h3 : x 3 = x 1 <;> simp [Fin.prod_univ_four, h2, h3]
  · rintro ⟨a, b⟩ hab
    by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = b <;> simp [Fin.prod_univ_four, h0, h1] at hab ⊢

theorem approximable_by_representable.box_expand [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R]
    (h : approximable_by_representable X N J θ acc) (e : Y ≃ X × R) :
    approximable_by_representable Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, hh, Z, left_kernel_of_one_minus_eps, hf, one_point_weighted_sum_probabilistic_independence_bounds⟩ := h
  let s (a : R × R) (v : Fin 4) (r : R) : SignType := if r = ![a.1, a.2, a.1, a.2] v then 1 else 0
  let p1 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).1
  let p2 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).2
  refine ⟨ι × (R × R), inferInstance, fun ia y => (∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y),
    fun ia => hh ia.1, fun y => row_update_pair (p2 y) * Z (p1 y), ?_,
    fun ia => (hf ia.1).comp_2 (fun v y => s ia.2 v (e y).2) fun y => (e y).1, fun y => ?_⟩
  · push_cast [Fintype.card_prod, sq]; gcongr
  have hc : (row_update_pair y : ℝ) = row_update_pair (p2 y) * row_update_pair (p1 y) := by
    simp only [row_update_pair, p1, p2, ← e.injective.eq_iff, Prod.ext_iff]
    split_ifs <;> simp_all
  have key : ∑ ia : ι × (R × R), (((∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y) : ℤ) : ℝ) /
      2 ^ hh ia.1 = row_update_pair (p2 y) * ∑ i, (f i (p1 y) : ℝ) / 2 ^ hh i := by
    rw [Fintype.sum_prod_type, mul_sum, ← sum_product_indicator_eq (p2 y)]
    push_cast [s, sum_mul, mul_div_assoc]
    rfl
  have h1 : |(row_update_pair (p2 y) : ℝ)| ≤ 1 := by unfold row_update_pair; split_ifs <;> simp
  rw [key, hc]
  exact Eq.trans_le (by rw [← abs_mul]; push_cast; congr 1; ring)
    ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (one_point_weighted_sum_probabilistic_independence_bounds (p1 y)))

end entropy_decomposition_determinant.approximation_lower_bounds.tensor_sign_decomposition
