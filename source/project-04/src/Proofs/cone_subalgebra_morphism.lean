import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open Set bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation valuation_dominance_condition_main_multivariable_approximation)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem cone_nonempty_finite_dimensional {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (presentation_data_descent_data_frobenius_lifting k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem adjoin_invariant_under_zero_one {d : ℕ} (w : Fin d → K) :
    IntermediateField.adjoin k (range (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) =
      IntermediateField.adjoin k (range w) := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun p => ?_) a) a
    · simp
    · simp
    · simpa using IntermediateField.subset_adjoin k (range w) ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨p.succ.succ, by simp⟩

private def cone_element_construction {d n : ℕ} {y : Fin d → K} {ι : Type} (A : covering_data_divisor_valuation_covering_data k y n) (t : ι → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.atom_2 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.atom_2 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem cone_subalgebra_membership {d n : ℕ} {y : Fin d → K} {ι : Type} (A : covering_data_divisor_valuation_covering_data k y n) (t : ι → K)
    (R : Subalgebra k K) (h : ∀ i, cone_element_construction A t i ∈ R) : A.tendsto_cubic_bound R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem valuation_val_mul (φ : complex_points_of_subalgebra R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [complex_points_of_subalgebra.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem alg_hom_val_pow (φ : complex_points_of_subalgebra R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [complex_points_of_subalgebra.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem alg_hom_val_one (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  simp only [complex_points_of_subalgebra.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem val_zero_valuation_derivation_defect (φ : complex_points_of_subalgebra R) : φ.val (0 : K) = 0 := by
  simp only [complex_points_of_subalgebra.val, R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private theorem alg_hom_val_inv_ne_zero (φ : complex_points_of_subalgebra R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := valuation_val_mul φ hs hs'
  rw [mul_inv_cancel₀ h0, alg_hom_val_one, h, zero_mul] at this
  exact one_ne_zero this

private theorem cone_map_cons_adds_one {d : ℕ} (w : Fin d → K) (φ : complex_points_of_subalgebra R) :
    squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (Fin.cons 0 (Fin.cons 1 w) : Fin (d + 2) → K)) = 1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp w) := by
  simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.to_int_finsupp, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, val_zero_valuation_derivation_defect, alg_hom_val_one]
  simp

end Points

private theorem cone_map_quadratic_bound [Algebra k ℂ] {n d d' : ℕ} {y' : Fin d' → K} {y : Fin (d + 2) → K}
    (A : covering_data_divisor_valuation_covering_data k y' n) {R : Subalgebra k K} (hR : weak_weight_structure R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K}
    {e : ℕ} (hs : s ∈ R) (hdom : ∀ i, valuation_dominance_condition_main_multivariable_approximation k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : complex_points_of_subalgebra R, ‖φ.val s‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.next_w)) ≤ C * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp y) ^ e := by
  choose B hB using fun i : Fin (n + 1) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have coefficient_vector_from_roots : squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun a => y a ^ e) ≤ (d + 2) * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp y) ^ e := by
    calc squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [squared_norm_sum_main_multivariable_approximation, complex_points_of_subalgebra.to_int_finsupp, alg_hom_val_pow φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.to_int_finsupp y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp y) ^ e := by simp
  have hN : 0 ≤ squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.next_w)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [valuation_val_mul φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, alg_hom_val_one, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp y) ^ e) :=
        mul_le_mul_of_nonneg_left coefficient_vector_from_roots (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp y) ^ e := by ring

private theorem cone_map_cone_membership [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = complex_points_of_subalgebra.to_int_finsupp ξ) (infimum_related_value : U.polynomial_growth_holomorphic (complex_points_of_subalgebra.val s))
    (kernel_nonzero : U.Ω.Nonempty) (hs : ∀ φ : complex_points_of_subalgebra R, φ.val s ≠ 0) (hy : ∀ φ : complex_points_of_subalgebra R, 1 ≤ squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp y))
    (hC : ∀ φ : complex_points_of_subalgebra R, ‖φ.val s‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp ξ)) ≤ C * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp y) ^ e) :
    U.algebraic_independence_bounding ((e : ℝ) • teichmuller_product (complex_points_of_subalgebra.to_int_finsupp y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (complex_points_of_subalgebra.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (infimum_related_value.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < squared_norm_sum_main_multivariable_approximation (complex_points_of_subalgebra.to_int_finsupp y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have exp_nilpotent_intertiner : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • teichmuller_product (complex_points_of_subalgebra.to_int_finsupp y) - U.α) : complex_points_of_subalgebra R → ℝ) x) =
        squared_norm_sum_main_multivariable_approximation (complex_points_of_subalgebra.to_int_finsupp y x) ^ e / (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, teichmuller_product, structure_with_polynomial_data.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [exp_nilpotent_intertiner, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := kernel_nonzero
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

private theorem valuation_subring_ratio_bound (O : ValuationSubring K) {r r' : ℕ} (w₂ : Fin r → K) (w₃ : Fin r' → K)
    (l₂ : Fin r) (l₃ : Fin r') (Z : K) (h₂ : w₂ l₂ ≠ 0) (h₃ : w₃ l₃ ≠ 0) (morphism_evaluation_at_points : Z ≠ 0)
    (h_ratio_in_o_3 : ∀ j, w₃ j / w₃ l₃ ∈ O) (hq : w₃ l₃ / w₂ l₂ / Z ∈ O)
    (hdom : ∃ l', ∀ l, O.valuation (w₂ l) ≤ O.valuation (w₃ l')) : 1 ≤ O.valuation Z := by
  obtain ⟨l', hl'⟩ := hdom
  have h₁ : O.valuation (w₂ l₂) ≤ O.valuation (w₃ l₃) := by
    refine (hl' l₂).trans ?_
    calc O.valuation (w₃ l') = O.valuation (w₃ l' / w₃ l₃) * O.valuation (w₃ l₃) := by
          rw [← map_mul, div_mul_cancel₀ _ h₃]
      _ ≤ 1 * O.valuation (w₃ l₃) := mul_le_mul_left ((O.valuation_le_one_iff _).2 (h_ratio_in_o_3 l')) _
      _ = O.valuation (w₃ l₃) := one_mul _
  have h₂ : O.valuation (w₃ l₃) ≤ O.valuation (w₃ l₃) * O.valuation Z := by
    calc O.valuation (w₃ l₃) = O.valuation (w₃ l₃ / w₂ l₂ / Z) * (O.valuation (w₂ l₂) * O.valuation Z) := by
          rw [← map_mul, ← map_mul]; congr 1; field_simp
      _ ≤ 1 * (O.valuation (w₃ l₃) * O.valuation Z) :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 hq) (mul_le_mul_left h₁ _)
      _ = O.valuation (w₃ l₃) * O.valuation Z := one_mul _
  exact (le_mul_iff_one_le_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h₃))).1 h₂

theorem main_cone_theorem_cone_fundamental_theory_2 : cone_main_hypothesis_bundle := by
  intro hG h_analytic_5 height_prep_param h_main_9 h_intro_11 h_transfer_step h_equivariant_perm height_with_unity_prepended k K _ _ _ _ n E j e P D hn hfin hP
  have : CharZero k := (algebraMap k ℂ).charZero
  have := hfin
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range (P.w 4))) K :=
    Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨hm, kernel_nonzero, hdom, h_fiber_product⟩ := hP
  obtain ⟨complex_expression_le_bound, h_vanishing_lift⟩ := ((hG.shift_deriv k K n).2 D).1 P.len (P.w 4) halg
  have pred_trace : has_transcendence_basis k K n := ⟨_, h_vanishing_lift⟩
  have height_bounds_all : Nonempty (presentation_data_descent_data_frobenius_lifting k K) := cone_nonempty_finite_dimensional (P.w 4)
  obtain ⟨A, a, l, h_good_regime⟩ := h_analytic_5 k K n P height_bounds_all pred_trace kernel_nonzero hdom
  obtain ⟨c, h_triangle_ineq, h_bound_k_n, h_last_component_26⟩ := height_prep_param k K n P A a l h_good_regime
  have det_ratio_eq : witness_determinant A.D (P.w 4 ∘ complex_expression_le_bound) ≠ 0 := (((hG.shift_deriv k K n).2 A.D).2.1 pred_trace _).1 h_vanishing_lift
  let y : Fin (P.len + 2) → K := Fin.cons 0 (Fin.cons 1 (P.w 4))
  have h_algebraic_independence : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := by
    rw [adjoin_invariant_under_zero_one]; exact halg
  obtain ⟨s, e', hs, h_sigma_tendsto⟩ := hG.sigma_tendsto_at_top k K P.len (n + 1) y (A.w ∘ A.o) (by simp [y]) h_algebraic_independence
  obtain ⟨T, hT⟩ := h_fiber_product n A.next_w
  let t : (Fin 5 × Fin P.len) ⊕ (Fin 5 × Fin P.len) ⊕ T ⊕ Fin 3 → K :=
    Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun p => (P.w p.1 p.2)⁻¹)
      (Sum.elim (fun x => (x : K)) ![s, s⁻¹, (witness_determinant A.D (P.w 4 ∘ complex_expression_le_bound))⁻¹]))
  obtain ⟨R, U, hU, hu⟩ := hG.existence_of_subalgebra_and_chart_height_bound_conjectures_3 k K _ n A.next_w A.D (cone_element_construction A t) height_bounds_all A.basis A.dual
  obtain ⟨h_witt, ht⟩ := cone_subalgebra_membership A t R hu
  have h_partial_choice : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ⟨ht (.inl (i, l)), ht (.inr (.inl (i, l)))⟩
  have h_rs_bound : s ∈ R := ht (.inr (.inr (.inr 0)))
  have h_inv_in_ring : s⁻¹ ∈ R := ht (.inr (.inr (.inr 1)))
  have h_j_lt_bound : (witness_determinant A.D (P.w 4 ∘ complex_expression_le_bound))⁻¹ ∈ R := ht (.inr (.inr (.inr 2)))
  obtain ⟨⟨B, h_rotation_invariant, det_bound_divisibility⟩, gen_val_le_one, h_witness_35⟩ :=
    hT A.D R U hU A.basis (fun x hx => ht (.inr (.inr (.inl ⟨x, hx⟩)))) h_partial_choice
  have h_result := h_equivariant_perm k K n c P A a l R U h_good_regime h_triangle_ineq h_bound_k_n h_last_component_26 h_witt h_partial_choice hU hm B hn h_rotation_invariant det_bound_divisibility gen_val_le_one
  have hyR : ∀ i, y i ∈ R := fun i => Fin.cases (by simp [y]) (fun i => Fin.cases (by simp [y])
    (fun p => by simpa [y] using (h_partial_choice 4 p).1) i) i
  obtain ⟨C, hC⟩ := cone_map_quadratic_bound A hU.lift_growth_bounds_height_bound_implication_chain hyR h_witt.1 h_rs_bound h_sigma_tendsto
  have analytic_at_squared_norm : ∀ φ : complex_points_of_subalgebra R, 0 ≤ squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (P.w 4)) := fun φ => Finset.sum_nonneg fun _ _ => by positivity
  have energy_approx_eq : teichmuller_product (complex_points_of_subalgebra.to_int_finsupp (R := R) y) = P.sigma_tendsto_at_top := funext fun φ => by
    exact congrArg Real.log (cone_map_cons_adds_one (P.w 4) φ)
  have h_det_norm_lower_bound : U.algebraic_independence_bounding ((e' : ℝ) • P.sigma_tendsto_at_top - U.α) := energy_approx_eq ▸ cone_map_cone_membership U A.next_w y hU.proj (hU.weakly_differentiable_of_norm_bounded s h_rs_bound)
    hU.prime_homogeneous_ideal_from_evaluation.2.nonempty (fun φ => alg_hom_val_inv_ne_zero φ h_rs_bound h_inv_in_ring hs)
    (fun φ => by rw [cone_map_cons_adds_one (P.w 4) φ]; linarith [analytic_at_squared_norm φ]) hC
  have h_measure_bound_3 : U.Le 0 P.sigma_tendsto_at_top := ⟨0, fun φ _ => by
    simp only [Pi.zero_apply, add_zero, cone_data_cone_fundamental_theory.sigma_tendsto_at_top]; exact Real.log_nonneg (by linarith [analytic_at_squared_norm φ])⟩
  set M := j * P.m + e * E with hM
  have hm' : (P.m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htarget : target A P a U c M j e 1 =
      (M : ℝ) • (cone_log_valuation_cone_fundamental_theory A U c (cone_weight_ratio A a) - P.ψ) + (e : ℝ) • ((E : ℝ) • P.ψ - P.trdeg_eq_via_adjoin_embedding 4) + P.sigma_tendsto_at_top := by
    funext φ
    simp only [target, cone_data_cone_fundamental_theory.ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hM]
    push_cast
    field_simp
    ring
  have h_primcodable : U.algebraic_independence_bounding (target A P a U c M j e 1) := by
    rw [htarget]; exact h_intro_11 n e' M e (complex_points_of_subalgebra R) U _ _ _ hU.prime_homogeneous_ideal_from_evaluation h_result.1 h_witness_35 h_measure_bound_3 h_det_norm_lower_bound
  have hind := (hG.projection k K n R U A.next_w (P.w 4 ∘ complex_expression_le_bound) A.D hU (fun i => (h_partial_choice 4 _).1) det_ratio_eq h_j_lt_bound).1
  obtain ⟨g, hg, hg0⟩ := h_transfer_step n P.len (complex_points_of_subalgebra R) U (fun i => complex_points_of_subalgebra.val (P.w 4 i)) complex_expression_le_bound _ hU.prime_homogeneous_ideal_from_evaluation
    (fun i => hU.weakly_differentiable_of_norm_bounded _ (h_partial_choice 4 i).1) hind (h_result.2 M j e 1).1 h_primcodable
  have target_bound : target A P a U c M j e 1 + ((n : ℝ) + 1) •
      (fun φ => Real.log (1 + le_sq_bound (fun i => complex_points_of_subalgebra.val (P.w 4 i)) φ)) = target A P a U c M j e (n + 2) := by
    funext φ
    have fatou_component : (fun i => complex_points_of_subalgebra.val (P.w 4 i) φ) = complex_points_of_subalgebra.to_int_finsupp (P.w 4) φ := rfl
    simp only [target, cone_data_cone_fundamental_theory.sigma_tendsto_at_top, le_sq_bound, fatou_component, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [target_bound] at hg
  obtain ⟨f, hf, group_convolution_form⟩ := height_with_unity_prepended k K n c P A a l R U h_good_regime h_triangle_ineq h_bound_k_n h_last_component_26 h_witt h_partial_choice hU hm (M + 1) j e (n + 2)
    ⟨g, (h_result.2 M j e (n + 2)).2 hg, hg0⟩
  obtain ⟨cc, hcc, hlv⟩ := ((hG.shift_deriv k K n).2 A.D).2.2 D
  refine ⟨f * cc ^ (M + 1), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
  obtain ⟨index_three, corollary_Q⟩ := h_triangle_ineq.1 O hO
  have hz := fun i => (A.invert_coordinate index_three).2.mem i
  obtain ⟨u, hu1, hu2⟩ := h_main_9 k K n (A.z index_three) (a index_three) A.D O (fun i => ⟨corollary_Q _ (hz i).1, (hz i).2⟩)
  refine ⟨u, fun hd => hu1 ?_, fun is_good_bilinear_set_2 hB1 h_special_eigvec le_E_j p => ?_⟩
  · obtain ⟨hl, -, hq, -⟩ := h_good_regime index_three
    exact valuation_subring_ratio_bound O (P.w 2) (P.w 3) (l index_three 2) (l index_three 3) _ (hl 2).1 (hl 3).1
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2) (fun j => corollary_Q _ ((hl 3).2 j)) (corollary_Q _ hq) hd
  · obtain ⟨l', hl'⟩ := group_convolution_form O index_three corollary_Q is_good_bilinear_set_2 hB1 h_special_eigvec le_E_j p
    refine ⟨l', ?_⟩
    have fatou_component : O.valuation (cone_weight_ratio A a index_three) = O.valuation (multiplicity_limsup A.D u) := hu2.symm
    calc O.valuation (P.w 0 le_E_j ^ j * P.w 4 p ^ e * (f * cc ^ (M + 1)))
        = O.valuation (P.w 0 le_E_j ^ j * P.w 4 p ^ e * f) * O.valuation cc ^ (M + 1) := by
          rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (P.w 1 l') ^ j * is_good_bilinear_set_2 ^ (n + 2) * O.valuation (cone_weight_ratio A a index_three) ^ (M + 1) *
          O.valuation cc ^ (M + 1) := mul_le_mul_left hl' _
      _ = O.valuation (P.w 1 l') ^ j * is_good_bilinear_set_2 ^ (n + 2) * O.valuation (multiplicity_limsup D u) ^ (M + 1) := by
          rw [hlv u, fatou_component, map_mul, mul_pow, mul_assoc, mul_comm (O.valuation cc ^ (M + 1))]

end bounded_height_framework.height_bound_conjectures_2.Cone
