module

public import Proofs.embedding_entropy_monotonicity
import Proofs.height_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
open embedding_scheme_construction
variable {V : Type} [Fintype V] [DecidableEq V] (φ : valuation_structure_indexed_norm_entropy_fiber V)

section section_start_5
variable {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem restriction_preserves_weighted_val {S T : (∀ v, X v) → ℚ} (d : ∀ v, X v → ℕ) (e : ℕ) (hT : ∀ x, T x ≠ 0 → e ≤ ∑ v, d v (x v))
    (hS : ∀ x, S x = if ∑ v, d v (x v) = e then T x else 0) (h0 : S ≠ 0) (wt : ∀ v, X v → ℝ) :
    φ.sup_valuation_ratio S wt ≤ φ.sup_valuation_ratio T wt := by
  classical
  refine φ.entropy_transfer_via_polynomial (A := fun v a b => if a = b then Polynomial.X ^ d v a else 0) (e := e)
    (divisibility_iff_factorization.2 fun x => ?_) h0 fun x z _ h => ?_
  · have h_zero_locus_prop : sum_product_eval_indexed_norm_entropy_fiber (fun v a b => if a = b then Polynomial.X ^ d v a else 0) T x =
        Polynomial.X ^ (∑ v, d v (x v)) * Polynomial.C (T x) := by
      rw [sum_product_eval_indexed_norm_entropy_fiber, sum_eq_single x (fun z _ hz => ?_) (by simp)]
      · simp [prod_pow_eq_pow_sum]
      · obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 hz
        rw [prod_eq_zero (mem_univ v) (by simp [boolean_component_weight.symm]), zero_mul]
    rw [h_zero_locus_prop, hS]
    rcases eq_or_ne (T x) 0 with hx | hx
    · exact ⟨0, by simp [hx], by simp [hx]⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hT x hx)
    refine ⟨Polynomial.X ^ k * Polynomial.C (T x), by rw [hk, pow_add, mul_assoc], ?_⟩
    rcases k with _ | k <;> simp [hk]
  · rw [show x = z from funext fun v => (ite_ne_right_iff.1 (h v)).1]

theorem entropy_bound_from_multiset_sup {Λ : V → Type} [∀ v, Fintype (Λ v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (c : ∀ v, X v → Λ v) (c' : ∀ v, Y v → Λ v) (β β' : ∀ v, Λ v → ℝ) (h0 : S ≠ 0)
    (h : ∀ n τ, color_indicator c S n τ ≠ 0 → color_indicator c' T n τ ≠ 0 ∧
      φ.val (color_indicator c S n τ) + weighted_type_sum β τ ≤ φ.val (color_indicator c' T n τ) + weighted_type_sum β' τ) :
    (φ.sup_valuation_ratio S fun v a => β v (c v a)) ≤ φ.sup_valuation_ratio T fun v a => β' v (c' v a) := by
  refine log_correction_inequality_limit (C := φ.G * ∑ v, (Fintype.card (Λ v) : ℝ)) (n := 1) fun m _ => ?_
  obtain ⟨τ, hτ, htop⟩ := φ.common_top_time_exists c β h0 m
  rw [mul_one, mul_assoc]
  linarith [(h m τ hτ).2, φ.entropy_bound_with_coefficients c' β' T m τ (h m τ hτ).1]

theorem scalar_power_val_decrement {a : ℚ} (ha : a ≠ 0) (h : ∀ T : (∀ v, X v) → ℚ, T ≠ 0 → φ.val (a • T) = φ.val T - 1)
    {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (k : ℕ) : φ.val (a ^ k • T) = φ.val T - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, h _ (smul_ne_zero (pow_ne_zero k ha) h0), ih, Nat.cast_succ, sub_sub]

end section_start_5

section section_disjoint
variable {N N' : embedding_data_embedding_scheme_construction V} (o : V)

theorem val_shift_constant (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) (c : ℝ) :
    N.val φ o (fun a => w a + c) = N.val φ o w + c :=
  le_antisymm (embedding_data_embedding_scheme_construction.val_monotone_additive_bound φ o h0 fun _ => le_rfl)
    (le_sub_iff_add_le.1 ((embedding_data_embedding_scheme_construction.val_monotone_additive_bound φ o h0 (c := -c) fun _ => by simp).trans_eq (sub_eq_add_neg _ _).symm))

section unit
variable {o} {M : Type} [Fintype M] {S : Finset V} (ho : o ∈ S) (m₀ : M)

omit [Fintype V] [Fintype M] in
include ho in
theorem product_injectivity (N : embedding_data_embedding_scheme_construction V) :
    Function.Injective fun (p : N.U × M) (v : V) => (N.l p.1 v, if v ∈ S then p.2 else m₀) := fun p q h =>
  Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v)))
    (by simpa [ho] using congrArg Prod.snd (congrFun h o))

def product_lattice (N : embedding_data_embedding_scheme_construction V) : embedding_data_embedding_scheme_construction V where
  U := N.U × M
  X := N.X × M
  c p := N.c p.1
  l p v := (N.l p.1 v, if v ∈ S then p.2 else m₀)
  inj := product_injectivity ho m₀ N

theorem val_product_formula_height_pairing_valuation_bounds_2 (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) : (product_lattice ho m₀ N).val φ o (fun a => w a.1) =
    N.val φ o w + φ.g S * Real.log (Fintype.card M) := by
  classical
  refine Eq.trans ?_ ((embedding_data_embedding_scheme_construction.cat_val_formula (b := fun _ => true) φ ho m₀ (fun _ _ => rfl) h0 w).trans
    (val_shift_constant φ o h0 w _))
  exact embedding_data_embedding_scheme_construction.basic_pair_val_eq_real (N := N.cat (fun _ => true) ho m₀) (N' := product_lattice ho m₀ N) φ o (fun p => ⟨p, .inl rfl⟩)
    (fun p => ⟨p.1, rfl⟩) (fun _ => rfl) (fun _ _ _ => Iff.rfl) (h0.elim fun u hu => ⟨(u, m₀), hu⟩) fun _ => rfl

end unit

open Classical in
theorem val_monotone_transfer (A : V → N'.X → N.X → ℤ) (k : N'.U → N.U → ℤ)
    (hA : ∀ u x, ∏ v, A v (x v) (N.l u v) = ∑ u', if x = N'.l u' then k u' u else 0)
    (hc : ∀ u', N'.c u' = ∑ u, k u' u * N.c u) (h0 : ∃ u, N'.c u ≠ 0) {w' : N'.X → ℝ} {w : N.X → ℝ}
    (hw : ∀ u' u, k u' u ≠ 0 → w' (N'.l u' o) ≤ w (N.l u o)) : N'.val φ o w' ≤ N.val φ o w := by
  refine φ.entropy_transfer_via_matrix A (fun x => ?_) (embedding_data_embedding_scheme_construction.to_function_ne_zero h0) fun x z hz hx => ?_
  · have h1 : tensor_contraction (fun v a b => (A v a b : ℚ)) N.to_function x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [tensor_contraction, embedding_data_embedding_scheme_construction.to_function, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    simp only [h1, ← Int.cast_prod, hA, Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    split_ifs <;> simp [hc]
  · obtain ⟨u, rfl⟩ := embedding_data_embedding_scheme_construction.nonzero_weight_implies_in_range hz
    obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero (hA u x ▸ prod_ne_zero_iff.2 fun v _ => hx v)
    obtain ⟨rfl, hk⟩ := ite_ne_right_iff.1 hu'
    simpa using hw u' u hk

end section_disjoint
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
