module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

namespace nonvanishing_linear_factors

theorem mono {f : lie_adjoint_and_bilinear_forms} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hs : bounded_value_set_cardinality f S') : bounded_value_set_cardinality f S := by
  obtain ⟨H, δ, C, hH, hδ, hT⟩ := hs
  exact ⟨H, δ, C, hH, hδ, fun N hN T hTS => hT N hN T fun z hz =>
    ⟨h (hTS z hz).1, (hTS z hz).2.1, (hTS z hz).2.2⟩⟩

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations (H H' : lie_adjoint_and_bilinear_forms) (z : ℤ × ℤ) : val (H * H') z = val H z * val H' z := by
  simp [val, ev]

theorem stab_union {f : lie_adjoint_and_bilinear_forms} {S S' : Set (ℚ × ℚ)} (hs : bounded_value_set_cardinality f S) (hs' : bounded_value_set_cardinality f S') :
    bounded_value_set_cardinality f (S ∪ S') := by
  classical
  obtain ⟨H, δ, C, hH, hδ, hT⟩ := hs
  obtain ⟨H', δ', C', h_apply_8, h_delta_prime_bound, hT'⟩ := hs'
  refine ⟨H * H', min δ δ', max C 0 + max C' 0, mul_ne_zero hH h_apply_8, lt_min hδ h_delta_prime_bound,
    fun N hN T hTS => ?_⟩
  let P : ℤ × ℤ → Prop := fun z => ((z.1 : ℚ), (z.2 : ℚ)) ∈ S
  have h₁ := hT N hN (T.filter P) fun z hz => by
    rw [Finset.mem_filter] at hz
    obtain ⟨-, h₂, h₃⟩ := hTS z hz.1
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations] at h₂
    exact ⟨hz.2, left_ne_zero_of_mul h₂, h₃⟩
  have h₂ := hT' N hN (T.filter fun z => ¬ P z) fun z hz => by
    rw [Finset.mem_filter] at hz
    obtain ⟨h₁, h₂, h₃⟩ := hTS z hz.1
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations] at h₂
    exact ⟨h₁.resolve_left hz.2, right_ne_zero_of_mul h₂, h₃⟩
  have hc := Finset.card_filter_add_card_filter_not (s := T) P
  have hN₀ : (0 : ℝ) ≤ N := by linarith
  have hp : N ^ (1 - δ) ≤ N ^ (1 - min δ δ') :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left δ δ'])
  have hp' : N ^ (1 - δ') ≤ N ^ (1 - min δ δ') :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right δ δ'])
  calc (T.card : ℝ) = ((T.filter P).card : ℝ) + ((T.filter fun z => ¬ P z).card : ℝ) := by
        rw [← hc]; push_cast; ring
    _ ≤ C * N ^ (1 - δ) + C' * N ^ (1 - δ') := add_le_add h₁ h₂
    _ ≤ max C 0 * N ^ (1 - min δ δ') + max C' 0 * N ^ (1 - min δ δ') := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hN₀ _)).trans
            (mul_le_mul_of_nonneg_left hp (le_max_right C 0))
        · exact (mul_le_mul_of_nonneg_right (le_max_left C' 0) (Real.rpow_nonneg hN₀ _)).trans
            (mul_le_mul_of_nonneg_left hp' (le_max_right C' 0))
    _ = (max C 0 + max C' 0) * N ^ (1 - min δ δ') := by ring

theorem nonvanishing_via_integer_vanishing {f H : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)} (hH : H ≠ 0)
    (h : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z = 0) : bounded_value_set_cardinality f S := by
  refine ⟨H, 1, 0, hH, one_pos, fun N _ T hT => ?_⟩
  have : T = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => (hT z hz).2.1 (h z (hT z hz).1)
  simp [this]

def linear_factor_product (i : Fin 2) (A : ℚ) : lie_adjoint_and_bilinear_forms := ∏ n ∈ Finset.Icc (-⌈A⌉) ⌈A⌉, (X i - C (n : ℚ))

theorem linear_factor_product_ne_zero (i : Fin 2) (A : ℚ) : linear_factor_product i A ≠ 0 := by
  rw [linear_factor_product, Finset.prod_ne_zero_iff]
  intro n _ h
  have := congrArg (eval fun _ => (n : ℚ) + 1) h
  simp at this

theorem linear_factor_product_eval_zero {i : Fin 2} {A : ℚ} {x : Fin 2 → ℚ} {n : ℤ} (hx : x i = n)
    (hn : |(n : ℚ)| ≤ A) :
    eval x (linear_factor_product i A) = 0 := by
  rw [linear_factor_product, map_prod]
  refine Finset.prod_eq_zero (i := n) ?_ (by simp [hx])
  have h₁ : (n : ℚ) ≤ (⌈A⌉ : ℤ) := (le_abs_self _).trans (hn.trans (Int.le_ceil A))
  have h₂ : (-n : ℚ) ≤ (⌈A⌉ : ℤ) := (neg_le_abs _).trans (hn.trans (Int.le_ceil A))
  have h₁' : n ≤ ⌈A⌉ := by exact_mod_cast h₁
  have h₂' : -n ≤ ⌈A⌉ := by exact_mod_cast h₂
  rw [Finset.mem_Icc]
  constructor <;> omega

end nonvanishing_linear_factors

open nonvanishing_linear_factors in
theorem bounded_value_set_cardinality_main : filter_properties_axiom := fun f =>
  ⟨fun _ _ h hs => mono h hs, fun _ _ hs hs' => stab_union hs hs', fun A =>
    ⟨nonvanishing_via_integer_vanishing (linear_factor_product_ne_zero 0 A) fun z hz => linear_factor_product_eval_zero (by simp) hz,
      nonvanishing_via_integer_vanishing (linear_factor_product_ne_zero 1 A) fun z hz => linear_factor_product_eval_zero (by simp) hz⟩⟩

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
