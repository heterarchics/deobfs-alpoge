module

public import Proofs.entropy_decomposition_sign

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {H θ acc J : ℝ}

private def slice_function (z : ℤ) (k : ℕ) : SignType := if z / 2 ^ k % 2 = 1 then 1 else 0

private theorem binary_digit_decomposition (z : ℤ) (a : ℕ) :
    ∑ k : Fin a, 2 ^ (k : ℕ) * (slice_function z k : ℤ) + 2 ^ a * (z / 2 ^ a) = z := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hd : (slice_function z a : ℤ) = z / 2 ^ a % 2 := by
      rcases Int.emod_two_eq_zero_or_one (z / 2 ^ a) with h | h <;> simp [slice_function, h]
    rw [Fin.sum_univ_castSucc, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
    simp only [Fin.val_castSucc, Fin.val_last, hd]
    linear_combination ih + 2 ^ a * Int.emod_add_mul_ediv (z / 2 ^ a) 2

private theorem integral_binary_expansion (hT : Integral T) (A : ∀ v, X v → Y v → ℤ) (a : ℕ) (x : ∀ v, X v) :
    ∃ w : ℤ, factor_sum_product (fun v x y => (A v x y : ℚ)) T x =
      ∑ k : V → Fin a, 2 ^ (∑ v, (k v : ℕ)) *
        tensor_scaling (fun v x y => slice_function (A v x y) (k v)) T x + 2 ^ a * w := by
  choose n hn using hT
  have infimum_related_value : ∑ y, (∏ v, ∑ k : Fin a, 2 ^ (k : ℕ) * (slice_function (A v (x v) (y v)) k : ℤ)) * n y ≡
      ∑ y, (∏ v, A v (x v) (y v)) * n y [ZMOD 2 ^ a] :=
    Int.ModEq.sum fun y _ => (Int.ModEq.prod fun v _ => Int.modEq_iff_dvd.2
      ⟨A v (x v) (y v) / 2 ^ a, by linarith [binary_digit_decomposition (A v (x v) (y v)) a]⟩).mul_right _
  obtain ⟨w, hw⟩ := infimum_related_value.dvd
  refine ⟨w, ?_⟩
  have hc : ∀ z k, ((slice_function z k : ℤ) : ℚ) = (slice_function z k : ℚ) := fun z k => by
    unfold slice_function; split_ifs <;> simp
  have e := congrArg (Int.cast : ℤ → ℚ) hw
  push_cast [hc] at e
  simp only [tensor_scaling, factor_sum_product, hn, Fintype.prod_sum, sum_mul, mul_sum, prod_mul_distrib,
    prod_pow_eq_pow_sum, mul_assoc] at e ⊢
  rw [sum_comm] at e
  linarith

private theorem real_binary_fraction_decomposition (z : ℤ) (a : ℕ) :
    (z : ℝ) / 2 ^ a =
      ∑ j : Fin a with slice_function z j.val = 1, (1 : ℝ) / 2 ^ (a - j.val) + (z / 2 ^ a : ℤ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (binary_digit_decomposition z a)
  push_cast at h
  rw [← h, add_div, mul_div_cancel_left₀ _ (by positivity), sum_div, sum_filter]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have : (2 : ℝ) ^ a = 2 ^ (a - j) * 2 ^ (j : ℕ) := by rw [← pow_add, Nat.sub_add_cancel j.2.le]
  rcases Int.emod_two_eq_zero_or_one (z / 2 ^ (j : ℕ)) with h' | h' <;> simp [slice_function, h', this]
  field_simp

private theorem scaled_integral_binary_decomposition (hT : Integral T) (A : ∀ v, X v → Y v → ℤ) (z : ℤ) (a : ℕ)
    (x : ∀ v, X v) :
    ∃ w : ℤ, (z : ℝ) / 2 ^ a * factor_sum_product (fun v x y => (A v x y : ℚ)) T x =
      ∑ p : (V → Fin a) × Fin a with slice_function (z * 2 ^ ∑ v, (p.1 v : ℕ)) p.2 = 1,
        (tensor_scaling (fun v x y => slice_function (A v x y) (p.1 v)) T x : ℝ) / 2 ^ (a - p.2) + w := by
  obtain ⟨w, hw⟩ := integral_binary_expansion hT A a x
  choose s hs using fun k : V → Fin a =>
    (tensor_operator_satisfies_property (fun v x y => slice_function (A v x y) (k v)) T).filtration_element_integral hT x
  have hd := fun k : V → Fin a => real_binary_fraction_decomposition (z * 2 ^ ∑ v, (k v : ℕ)) a
  refine ⟨∑ k, (z * 2 ^ ∑ v, (k v : ℕ)) / 2 ^ a * s k + z * w, ?_⟩
  have e : (z : ℝ) / 2 ^ a * (∑ k : V → Fin a, 2 ^ (∑ v, (k v : ℕ)) * (s k : ℝ) + 2 ^ a * w) =
      ∑ k : V → Fin a, (z * 2 ^ (∑ v, (k v : ℕ)) / 2 ^ a) * (s k : ℝ) + z * w := by
    rw [mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · field_simp
  push_cast at hd
  rw [hw]
  push_cast [hs]
  rw [e]
  simp only [hd, add_mul, sum_add_distrib, sum_mul, sum_filter, Fintype.sum_prod_type,
    one_div_mul_eq_div, ite_mul, zero_mul]
  ring

private theorem approximation_bound_from_finite_expansion {κ : Type} (s : Finset κ) (A : κ → ∀ v, X v → Y v → SignType)
    (e : κ → ℕ) (W : (∀ v, X v) → ℤ)
    (h : ∀ x, |θ * S x - ∑ j ∈ s, (tensor_scaling (A j) T x : ℝ) / 2 ^ e j - W x| ≤ acc) :
    approximation_condition_entropy_decomposition_determinant θ acc #s S T := by
  refine ⟨fun j => A (s.equivFin.symm j), fun j => e (s.equivFin.symm j), W, fun x => ?_⟩
  have := h x
  rwa [← sum_coe_sort, ← Equiv.sum_comp s.equivFin.symm] at this

theorem approximation_property_entropy_decomposition_determinant_3.approximation_with_adjusted_error (hT : Integral T) (h : approximation_property_entropy_decomposition_determinant_3 θ acc J H S T) (a : ℕ) :
    ∃ J₁ : ℕ, (J₁ : ℝ) ≤ J * a ^ (Fintype.card V + 1) ∧
      approximation_condition_entropy_decomposition_determinant θ (acc + J * H ^ 2 / 2 ^ a) J₁ S T := by
  obtain ⟨ι, _, R, c, Z, left_kernel_of_one_minus_eps, hR, hE⟩ := h
  simp only [bounded_approximation_entropy_decomposition_determinant, integer_factorizable] at hR
  choose hR' h_poly_identity using hR
  choose q zero_character_bounded_denominator h_remainder_bound A hA using hR'
  choose w hw using fun i x => scaled_integral_binary_decomposition hT (A i) ⌊c i / q i * 2 ^ a⌋ a x
  refine ⟨#(univ.sigma fun i => univ.filter fun p : (V → Fin a) × Fin a =>
      slice_function (⌊c i / q i * 2 ^ a⌋ * 2 ^ ∑ v, (p.1 v : ℕ)) p.2 = 1), ?_,
    approximation_bound_from_finite_expansion _ (fun p v x y => slice_function (A p.1 v x y) (p.2.1 v)) (fun p => a - p.2.2)
      (fun x => Z x + ∑ i, w i x) fun x => ?_⟩
  · refine (Nat.cast_le.2 (card_le_univ _)).trans ?_
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      sum_const, card_univ, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, pow_succ]
    gcongr
  · rw [sum_sigma]
    have hw' := fun i => eq_sub_of_add_eq (hw i x).symm
    simp only [hw']
    have ht : ∀ i, |c i * R i x - ⌊c i / q i * 2 ^ a⌋ / 2 ^ a *
        (factor_sum_product (fun v x y => (A i v x y : ℚ)) T x : ℝ)| ≤ H ^ 2 / 2 ^ a := by
      intro i
      have hq : (0 : ℝ) < q i := by exact_mod_cast zero_character_bounded_denominator i
      rw [← hA i x, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast,
        show c i * R i x - ⌊c i / q i * 2 ^ a⌋ / 2 ^ a * (q i * R i x) =
          Int.fract (c i / q i * 2 ^ a) / 2 ^ a * q i * R i x by
            rw [Int.fract]; field_simp,
        abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos hq]
      calc _ ≤ 1 / 2 ^ a * H * H := by
            have : 0 ≤ H := hq.le.trans (h_remainder_bound i)
            gcongr
            exacts [(Int.fract_lt_one _).le, h_remainder_bound i, h_poly_identity i x]
        _ = _ := by ring
    calc _ = |(θ * S x - ∑ i, c i * R i x - Z x) + ∑ i, (c i * R i x - ⌊c i / q i * 2 ^ a⌋ / 2 ^ a *
          (factor_sum_product (fun v x y => (A i v x y : ℚ)) T x : ℝ))| := by
          congr 1; push_cast; simp only [sum_sub_distrib]; ring
      _ ≤ acc + ∑ _i : ι, H ^ 2 / 2 ^ a :=
          (abs_add_le _ _).trans (add_le_add (hE x) ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun i _ => ht i)))
      _ ≤ _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]
          gcongr

end entropy_decomposition_determinant
