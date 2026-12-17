module

public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

namespace evaluation_degree_partial_deriv

lemma valuation_preserves_multiplication_valuation_ring_hom_and_derivations (p q : lie_adjoint_and_bilinear_forms) (z : ℤ × ℤ) : val (p * q) z = val p z * val q z := by
  simp [val, ev]

lemma val_finprod {ι : Type*} (s : Finset ι) (p : ι → lie_adjoint_and_bilinear_forms) (z : ℤ × ℤ) :
    val (∏ i ∈ s, p i) z = ∏ i ∈ s, val (p i) z := by
  unfold val ev
  exact map_prod (MvPolynomial.eval _) _ _

lemma evaluation_X_zero (z : ℤ × ℤ) : val (X 0) z = z.1 := by simp [val, ev]

lemma evaluation_X_one (z : ℤ × ℤ) : val (X 1) z = z.2 := by simp [val, ev]

def degree_bound_in_variable (i : Fin 2) (k : ℕ) (p : lie_adjoint_and_bilinear_forms) : Prop := ∀ s ∈ p.support, s i < k

lemma degree_bound_preserved_under_pderiv_other (i j : Fin 2) (k : ℕ) (p : lie_adjoint_and_bilinear_forms) (hp : degree_bound_in_variable j k p) :
    degree_bound_in_variable j k (pderiv i p) := by
  intro s hs
  rw [mem_support_iff, coeff_pderiv] at hs
  have h1 : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, zero_mul])
  calc s j ≤ (s + Finsupp.single i 1 : Fin 2 →₀ ℕ) j := by simp
    _ < k := hp _ h1

lemma degree_bound_decreases_under_pderiv (i : Fin 2) (k : ℕ) (p : lie_adjoint_and_bilinear_forms) (hp : degree_bound_in_variable i (k + 1) p) :
    degree_bound_in_variable i k (pderiv i p) := by
  intro s hs
  rw [mem_support_iff, coeff_pderiv] at hs
  have h1 : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, zero_mul])
  have := hp _ h1
  simp at this
  omega

lemma degree_bound_iterated_pderiv (i j : Fin 2) (k m : ℕ) (p : lie_adjoint_and_bilinear_forms) (hp : degree_bound_in_variable j k p) :
    degree_bound_in_variable j k ((pderiv i)^[m] p) := by
  induction m generalizing p with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (degree_bound_preserved_under_pderiv_other i j k p hp)

lemma iterated_pderiv_vanishes (i : Fin 2) (k : ℕ) (p : lie_adjoint_and_bilinear_forms) (hp : degree_bound_in_variable i k p) :
    (pderiv i)^[k] p = 0 := by
  induction k generalizing p with
  | zero =>
    exact support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm =>
      Nat.not_lt_zero _ (hp m hm))
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (degree_bound_decreases_under_pderiv i k p hp)

lemma iterated_pderiv_vanishes_above_degree (i : Fin 2) (k m : ℕ) (p : lie_adjoint_and_bilinear_forms) (hp : degree_bound_in_variable i k p)
    (hm : k ≤ m) :
    (pderiv i)^[m] p = 0 :=
  iterated_pderiv_vanishes i m p (fun s hs => (hp s hs).trans_le hm)

lemma degree_lt_implies_degree_bound (i : Fin 2) (k : ℕ) (p : lie_adjoint_and_bilinear_forms) (hk : degreeOf i p < k) : degree_bound_in_variable i k p :=
  fun _ hs => (monomial_le_degreeOf i hs).trans_lt hk

lemma pderiv_zero_bound (left_kernel_of_one_minus_eps : wronskian_subgrowth_bound) (ε : ℝ) (hε : 0 < ε) (g : lie_adjoint_and_bilinear_forms) : ∃ (H : lie_adjoint_and_bilinear_forms) (C : ℝ), H ≠ 0 ∧
    ∀ z, val H z ≠ 0 →
      |(val (pderiv 0 g) z : ℝ)| ≤ C * S_bound z ^ ε * (|(z.2 : ℝ)| * |(val g z : ℝ)|) := by
  obtain ⟨H, C, hH, hb⟩ := left_kernel_of_one_minus_eps g (X 1) ε hε
  refine ⟨H, C, hH, fun z hz => ?_⟩
  have h := hb z hz
  rw [pderiv_X_self, pderiv_X_of_ne (by decide), mul_one, mul_zero, sub_zero, valuation_preserves_multiplication_valuation_ring_hom_and_derivations,
    evaluation_X_one] at h
  calc _ ≤ _ := h
    _ = _ := by push_cast; rw [abs_mul]; ring

lemma mixed_sub (left_kernel_of_one_minus_eps : wronskian_subgrowth_bound) (ε : ℝ) (hε : 0 < ε) (g : lie_adjoint_and_bilinear_forms) : ∃ (H : lie_adjoint_and_bilinear_forms) (C : ℝ), H ≠ 0 ∧
    ∀ z, val H z ≠ 0 →
      |(val (pderiv 1 g) z : ℝ)| ≤ C * S_bound z ^ ε * (|(z.1 : ℝ)| * |(val g z : ℝ)|) := by
  obtain ⟨H, C, hH, hb⟩ := left_kernel_of_one_minus_eps (X 0) g ε hε
  refine ⟨H, C, hH, fun z hz => ?_⟩
  have h := hb z hz
  rw [pderiv_X_self, pderiv_X_of_ne (by decide), one_mul, zero_mul, sub_zero, valuation_preserves_multiplication_valuation_ring_hom_and_derivations,
    evaluation_X_zero] at h
  calc _ ≤ _ := h
    _ = _ := by push_cast; rw [abs_mul]

lemma weight_function_lower_bound_evaluation_degree_partial_deriv (z : ℤ × ℤ) : 1 ≤ S_bound z := by
  unfold S_bound
  have := abs_nonneg (z.1 : ℝ)
  have := abs_nonneg (z.2 : ℝ)
  linarith

end evaluation_degree_partial_deriv

open evaluation_degree_partial_deriv in
theorem sequential_box_construction : wronskian_bound_implies_admissible_path := by
  intro left_kernel_of_one_minus_eps f ε hε
  choose H0 C0 h_alg_indep_apply corollary_Q using pderiv_zero_bound left_kernel_of_one_minus_eps ε hε
  choose H1 C1 one_le_h hb1 using mixed_sub left_kernel_of_one_minus_eps ε hε
  set n := degreeOf 0 f + degreeOf 1 f + 1 with hn
  set G : ℕ → ℕ → lie_adjoint_and_bilinear_forms := fun a b => (pderiv 0)^[a] ((pderiv 1)^[b] f) with hG
  set F : ℕ → lie_adjoint_and_bilinear_forms := fun b => (pderiv 1)^[b] f with hF
  have hF0 : ∀ b, n ≤ b → F b = 0 := fun b hb =>
    iterated_pderiv_vanishes_above_degree 1 n b f (degree_lt_implies_degree_bound 1 n f (by omega)) hb
  have h_min_spec : ∀ a b, n ≤ a → G a b = 0 := fun a b ha =>
    iterated_pderiv_vanishes_above_degree 0 n a _ (degree_bound_iterated_pderiv 1 0 n b f (degree_lt_implies_degree_bound 0 n f (by omega))) ha
  set C : ℝ := 1 + ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| +
    ∑ b ∈ Finset.range n, |C1 (F b)| with hC
  have hS0 : 0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| := by positivity
  have hS1 : 0 ≤ ∑ b ∈ Finset.range n, |C1 (F b)| := by positivity
  have valuation_compat_3 : ∀ a b, a < n → b < n → C0 (G a b) ≤ C := by
    intro a b ha hb
    have h1 : |C0 (G a b)| ≤ ∑ b ∈ Finset.range n, |C0 (G a b)| :=
      Finset.single_le_sum (f := fun b => |C0 (G a b)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hb)
    have h2 : ∑ b ∈ Finset.range n, |C0 (G a b)| ≤
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| :=
      Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range n, |C0 (G a b)|)
        (fun _ _ => by positivity) (Finset.mem_range.2 ha)
    have := le_abs_self (C0 (G a b))
    linarith
  have spectrum_map_comp : ∀ b, b < n → C1 (F b) ≤ C := by
    intro b hb
    have h1 : |C1 (F b)| ≤ ∑ b ∈ Finset.range n, |C1 (F b)| :=
      Finset.single_le_sum (f := fun b => |C1 (F b)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hb)
    have := le_abs_self (C1 (F b))
    linarith
  refine ⟨(∏ a ∈ Finset.range n, ∏ b ∈ Finset.range n, H0 (G a b)) *
    ∏ b ∈ Finset.range n, H1 (F b), C, ?_, by linarith, ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2
      fun b _ => h_alg_indep_apply _) (Finset.prod_ne_zero_iff.2 fun b _ => one_le_h _)
  intro z hz i j
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations, val_finprod, val_finprod] at hz
  simp_rw [val_finprod] at hz
  obtain ⟨norm_nonneg_z, coordinate_satisfies_H⟩ := mul_ne_zero_iff.1 hz
  have cons_le_sum_pairs : ∀ a b, a < n → b < n → val (H0 (G a b)) z ≠ 0 := fun a b ha hb =>
    Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 norm_nonneg_z a (Finset.mem_range.2 ha)) b
      (Finset.mem_range.2 hb)
  have hv1 : ∀ b, b < n → val (H1 (F b)) z ≠ 0 := fun b hb =>
    Finset.prod_ne_zero_iff.1 coordinate_satisfies_H b (Finset.mem_range.2 hb)
  set s := S_bound z ^ ε with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith [weight_function_lower_bound_evaluation_degree_partial_deriv z]) _
  have hK : 0 ≤ C * s := mul_nonneg (by linarith) hs0
  have hu : 0 ≤ 1 + |(z.1 : ℝ)| := by positivity
  have boolean_component_weight : 0 ≤ 1 + |(z.2 : ℝ)| := by positivity
  have c1 : ∀ b, |(val (F b) z : ℝ)| ≤
      (C * s) ^ b * (1 + |(z.1 : ℝ)|) ^ b * |(val f z : ℝ)| := by
    intro b
    induction b with
    | zero => simp [hF]
    | succ b ih =>
      by_cases hb : b < n
      · have hFs : F (b + 1) = pderiv 1 (F b) := Function.iterate_succ_apply' _ _ _
        rw [hFs]
        calc _ ≤ C1 (F b) * s * (|(z.1 : ℝ)| * |(val (F b) z : ℝ)|) := hb1 _ z (hv1 b hb)
          _ ≤ C * s * ((1 + |(z.1 : ℝ)|) * |(val (F b) z : ℝ)|) := by
            gcongr
            · exact spectrum_map_comp b hb
            · linarith
          _ ≤ C * s * ((1 + |(z.1 : ℝ)|) *
              ((C * s) ^ b * (1 + |(z.1 : ℝ)|) ^ b * |(val f z : ℝ)|)) := by gcongr
          _ = _ := by ring
      · rw [hF0 (b + 1) (by omega)]
        simp only [val, ev, map_zero, Rat.cast_zero, abs_zero]
        positivity
  have c0 : ∀ a b, |(val (G a b) z : ℝ)| ≤
      (C * s) ^ a * (1 + |(z.2 : ℝ)|) ^ a * |(val (F b) z : ℝ)| := by
    intro a b
    induction a with
    | zero => simp [hG, hF]
    | succ a ih =>
      by_cases hab : a < n ∧ b < n
      · have h_q_2 : G (a + 1) b = pderiv 0 (G a b) := Function.iterate_succ_apply' _ _ _
        rw [h_q_2]
        calc _ ≤ C0 (G a b) * s * (|(z.2 : ℝ)| * |(val (G a b) z : ℝ)|) :=
              corollary_Q _ z (cons_le_sum_pairs a b hab.1 hab.2)
          _ ≤ C * s * ((1 + |(z.2 : ℝ)|) * |(val (G a b) z : ℝ)|) := by
            gcongr
            · exact valuation_compat_3 a b hab.1 hab.2
            · linarith
          _ ≤ C * s * ((1 + |(z.2 : ℝ)|) *
              ((C * s) ^ a * (1 + |(z.2 : ℝ)|) ^ a * |(val (F b) z : ℝ)|)) := by gcongr
          _ = _ := by ring
      · have hz : G (a + 1) b = 0 := by
          rcases not_and_or.1 hab with ha | hb
          · exact h_min_spec _ _ (by omega)
          · have : F b = 0 := hF0 b (by omega)
            simp only [hG]
            rw [show (pderiv 1)^[b] f = F b from rfl, this]
            exact Function.iterate_fixed (map_zero _) _
        rw [hz]
        simp only [val, ev, map_zero, Rat.cast_zero, abs_zero]
        positivity
  calc _ ≤ (C * s) ^ i * (1 + |(z.2 : ℝ)|) ^ i * |(val (F j) z : ℝ)| := c0 i j
    _ ≤ (C * s) ^ i * (1 + |(z.2 : ℝ)|) ^ i *
        ((C * s) ^ j * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|) := by gcongr; exact c1 j
    _ = _ := by ring

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
