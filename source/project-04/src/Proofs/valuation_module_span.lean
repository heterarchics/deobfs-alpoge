import Proofs.integral_poly_small_valuation
import Proofs.valuation_subring_polynomial_eval
import Proofs.valuation_power_ratio

noncomputable section

open Polynomial

namespace bounded_height_framework.schneider_transcendence_height.valuation_module_set_properties

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem valuation_additive_multiplication {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : log_derivatives k (x * y) = log_derivatives k x + log_derivatives k y := by
  simp only [log_derivatives, Derivation.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> field_simp

theorem valuation_additive_power {x : L} (hx : x ≠ 0) (e : ℕ) : log_derivatives k (x ^ e) = (e : L) • log_derivatives k x := by
  rcases e with _ | e
  · simp [log_derivatives]
  simp only [log_derivatives, Derivation.leibniz_pow, smul_smul, ← Nat.cast_smul_eq_nsmul L]
  congr 1
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

theorem valuation_log_val_on_power {O : ValuationSubring L} {l : L → ℚ} (hl : valuation_function_property O l) {x : L} (hx : x ≠ 0) (e : ℕ) :
    l (x ^ e) = e * l x := by
  induction e with
  | zero => simpa using hl.2 1 (by simp)
  | succ e ih =>
    rw [pow_succ, hl.1 _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem module_set_closed_smul {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : c ∈ O)
    {v : Ω[L⁄k] × L} (fatou_component : v ∈ extended_span k O l E) : c • v ∈ extended_span k O l E :=
  Submodule.smul_mem _ (⟨c, hc⟩ : O) fatou_component

theorem module_set_contains_zero {O : ValuationSubring L} {l : L → ℚ} {E : Set L} :
    ((0 : Ω[L⁄k]), (0 : L)) ∈ extended_span k O l E :=
  (extended_span k O l E).zero_mem

theorem rational_in_ring_of_integers {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L) q]; exact hk _

theorem small_valuation_element_in_set {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ extended_span k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem valuation_log_pair_in_set {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {a : L} (ha : a ∈ E) (ha0 : a ≠ 0) :
    (log_derivatives k a, (l a : L)) ∈ extended_span k O l E :=
  Submodule.subset_span (Or.inl ⟨a, ⟨ha, ha0⟩, rfl⟩)

theorem smul_valuation_log_pair_expansion {l : L → ℚ} {a : L} (ha0 : a ≠ 0) :
    a • (log_derivatives k a, (l a : L)) = (KaehlerDifferential.D k L a, a * (l a : L)) := by
  ext
  · simp [log_derivatives, smul_smul, mul_inv_cancel₀ ha0]
  · simp

theorem kahler_diff_in_module_set {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    (hl : valuation_function_property O l) {a : L} (ha : a ∈ E) (h_aeval_integral : a ∈ O) :
    (KaehlerDifferential.D k L a, (0 : L)) ∈ extended_span k O l E := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [map_zero]; exact module_set_contains_zero
  have h1 := module_set_closed_smul h_aeval_integral (valuation_log_pair_in_set (k := k) (l := l) (O := O) ha ha0)
  rw [smul_valuation_log_pair_expansion ha0] at h1
  have h2 : ((0 : Ω[L⁄k]), a * (l a : L)) ∈ extended_span k O l E := by
    rcases (O.valuation_le_one_iff a).2 h_aeval_integral |>.lt_or_eq with hlt | heq
    · apply small_valuation_element_in_set
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (rational_in_ring_of_integers hk _))).trans_lt hlt
    · rw [hl.2 a heq, Rat.cast_zero, mul_zero]; exact module_set_contains_zero
  have := Submodule.sub_mem _ h1 h2
  simpa using this

theorem small_valuation_smul_kahler_in_set {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {μ : L} (hμ : O.valuation μ < 1) {ω : Ω[L⁄k]} (hω : ω ∈ kahler_span k O E) :
    (μ • ω, (0 : L)) ∈ extended_span k O l E := by
  have h_mu_in_o : μ ∈ O := (O.valuation_le_one_iff _).1 hμ.le
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    by_cases ha0 : a = 0
    · subst ha0; simp only [log_derivatives, map_zero, smul_zero]; exact module_set_contains_zero
    have h1 := module_set_closed_smul h_mu_in_o (valuation_log_pair_in_set (k := k) (l := l) (O := O) ha ha0)
    have h2 : ((0 : Ω[L⁄k]), μ * (l a : L)) ∈ extended_span k O l E := by
      apply small_valuation_element_in_set
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (rational_in_ring_of_integers hk _))).trans_lt hμ
    have := Submodule.sub_mem _ h1 h2
    convert this using 1
    ext <;> simp
  | zero => simp only [smul_zero]; exact module_set_contains_zero
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    ext <;> simp [smul_add]
  | smul r x _ hx =>
    have := Submodule.smul_mem _ r hx
    convert this using 1
    ext
    · simp only [Prod.smul_fst]
      rw [smul_comm]
    · simp

theorem kahler_diff_aeval_formula {E : IntermediateField k L} (Q : E[X]) (x : L) :
    KaehlerDifferential.D k L (aeval x Q) = aeval x (derivative Q) • KaehlerDifferential.D k L x +
      ∑ i ∈ Finset.range (Q.natDegree + 1), x ^ i • KaehlerDifferential.D k L (Q.coeff i : L) := by
  set P := Q.map (algebraMap E L)
  have h1 : aeval x Q = P.eval x := by rw [aeval_def, eval₂_eq_eval_map]
  have h2 : aeval x (derivative Q) = (derivative P).eval x := by
    rw [aeval_def, eval₂_eq_eval_map, derivative_map]
  have hn : P.natDegree = Q.natDegree := natDegree_map _
  have hc : ∀ i, P.coeff i = (Q.coeff i : L) := fun i => coeff_map _ _
  rw [h1, h2, eval_eq_sum_range, derivative_eval, sum_over_range _ (by simp), hn]
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, hc, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul]

theorem algebraic_preserved_under_aeval {E : IntermediateField k L} {x : L} (hx : IsAlgebraic E x) (Q : E[X]) :
    IsAlgebraic E (aeval x Q) := by
  rw [isAlgebraic_iff_isIntegral] at hx ⊢
  have : Algebra.adjoin E {x} ≤ integralClosure E L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
  exact this (aeval_mem_adjoin_singleton E x)

theorem unit_valuation_algebraic_in_set [CharZero k] [IsAlgClosed L] (alg : alg_closed_kahler_algebraic) {O : ValuationSubring L} {l : L → ℚ}
    {E : IntermediateField k L} (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : valuation_function_property O l) {ε : L}
    (hε : O.valuation ε = 1) (h_eps_bound_4 : IsAlgebraic E ε) : (log_derivatives k ε, (0 : L)) ∈ extended_span k O l E := by
  obtain ⟨Q, poly_unit_derivative, h_witness_exists, hq_exists⟩ := exists_poly_with_unit_derivative_valuation_valuation_module_set_properties hk hε (integral_polynomial_small_valuation hε h_eps_bound_4)
  have h_eps_in_o : ε ∈ O := (O.valuation_le_one_iff _).1 hε.le
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have kaehler_in_span : (KaehlerDifferential.D k L (aeval ε Q), (0 : L)) ∈ extended_span k O l E := by
    by_cases hμ0 : aeval ε Q = 0
    · rw [hμ0, map_zero]; exact module_set_contains_zero
    have h_det_bound : log_derivatives k (aeval ε Q) ∈ kahler_span k O E := alg k L O E _ hk (algebraic_preserved_under_aeval h_eps_bound_4 Q)
    have := small_valuation_smul_kahler_in_set (l := l) hk h_witness_exists h_det_bound
    convert this using 2
    simp [log_derivatives, smul_smul, mul_inv_cancel₀ hμ0]
  have hsum : (∑ i ∈ Finset.range (Q.natDegree + 1),
      ε ^ i • (KaehlerDifferential.D k L (Q.coeff i : L), (0 : L))) ∈ extended_span k O l E :=
    Submodule.sum_mem _ fun i _ => module_set_closed_smul (pow_mem h_eps_in_o i) (kahler_diff_in_module_set hk hl (Q.coeff i).2 (poly_unit_derivative i))
  have log_bound : (aeval ε (derivative Q) • KaehlerDifferential.D k L ε, (0 : L)) ∈ extended_span k O l E := by
    have := Submodule.sub_mem _ kaehler_in_span hsum
    convert this using 1
    rw [kahler_diff_aeval_formula]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hu0 : aeval ε (derivative Q) ≠ 0 := by intro h; rw [h, map_zero] at hq_exists; exact zero_ne_one hq_exists
  have hunit : (aeval ε (derivative Q) * ε)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, hq_exists, hε]; simp
  have := module_set_closed_smul hunit log_bound
  convert this using 1
  ext
  · simp only [log_derivatives, Prod.smul_fst, smul_smul]
    congr 1
    field_simp
  · simp

end bounded_height_framework.schneider_transcendence_height.valuation_module_set_properties

namespace bounded_height_framework.schneider_transcendence_height

open valuation_module_set_properties in
theorem kahler_algebraic_implies_extended_containment : opaque_prop := by
  intro alg k L _ _ _ _ _ O l E y hk hl hy h_y_witness_2
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨e, he, a, h_root_set, ha0, fatou_component⟩ := valuation_scaling_existence_valuation_module_galois (O := O) hy h_y_witness_2
  have h_y_decomp : y ^ e ≠ 0 := pow_ne_zero _ hy
  set ε := y ^ e / a with set_eps
  have hε0 : ε ≠ 0 := div_ne_zero h_y_decomp ha0
  have hε : O.valuation ε = 1 := by
    rw [set_eps, map_div₀, fatou_component, div_self]
    exact (Valuation.ne_zero_iff _).2 ha0
  have h_is_algebraic_4 : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h_root_set⟩ : E)
  have h_eps_bound_4 : IsAlgebraic E ε := by
    rw [isAlgebraic_iff_isIntegral] at h_y_witness_2 h_is_algebraic_4 ⊢
    rw [set_eps, div_eq_mul_inv]
    exact (h_y_witness_2.pow e).mul h_is_algebraic_4.inv
  have h1 := unit_valuation_algebraic_in_set alg hk hl hε h_eps_bound_4
  have h2 : (log_derivatives k a, (l a : L)) ∈ extended_span k O l E := valuation_log_pair_in_set h_root_set ha0
  have y_pow_eq : y ^ e = a * ε := by rw [set_eps, mul_div_cancel₀ _ ha0]
  have h_log_nonpos : l ε = 0 := hl.2 ε hε
  have h_cast_ne_zero : (e : L) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have key : (log_derivatives k y, (l y : L)) = (e : L)⁻¹ • ((log_derivatives k a, (l a : L)) + (log_derivatives k ε, (0 : L))) := by
    have hd : log_derivatives k a + log_derivatives k ε = (e : L) • log_derivatives k y := by
      rw [← valuation_additive_multiplication ha0 hε0, ← y_pow_eq, valuation_additive_power hy]
    have hl' : (l a : L) = (e : L) * (l y : L) := by
      have := valuation_log_val_on_power hl hy e
      rw [y_pow_eq, hl.1 _ _ ha0 hε0, h_log_nonpos, add_zero] at this
      rw [this]; push_cast; ring
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, hd, smul_smul, inv_mul_cancel₀ h_cast_ne_zero, one_smul]
    · simp only [Prod.smul_snd, Prod.snd_add, add_zero, hl', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h_cast_ne_zero,
        one_mul]
  rw [key]
  refine module_set_closed_smul ?_ (Submodule.add_mem _ h2 h1)
  have : (e : L)⁻¹ = algebraMap k L (e : k)⁻¹ := by simp
  rw [this]; exact hk _

end bounded_height_framework.schneider_transcendence_height
