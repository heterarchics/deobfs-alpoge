module
public import Proofs.roth_height_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.recurrence_cost_and_monotonicity

theorem tower_base_zero (a : ℕ) : threshold_power a 0 = 1 := by simp [threshold_power]

theorem tower_succ_step_height_bound_roth_theorem (a k : ℕ) : threshold_power a (k + 1) = 1000 * (a + 1) * threshold_power a k := by
  simp only [threshold_power, pow_succ']

theorem opaque_fn_positive (a k : ℕ) : 1 ≤ threshold_power a k := Nat.one_le_pow _ _ (by omega)

theorem binomial_coefficient_positivity (a k : ℕ) : 0 < threshold_power a k := opaque_fn_positive a k

theorem function_monotone_in_k (a : ℕ) {k k' : ℕ} (h : k ≤ k') : threshold_power a k ≤ threshold_power a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem tower_monotone_base {a a' : ℕ} (k : ℕ) (h : a ≤ a') : threshold_power a k ≤ threshold_power a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem binom_mono {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : threshold_power a k ≤ threshold_power a' k' :=
  (tower_monotone_base k ha).trans (function_monotone_in_k a' hk)

theorem tower_add_split (a j k : ℕ) : threshold_power a (j + k) = threshold_power a j * threshold_power a k := pow_add _ _ _

theorem le_self_pow_recurrence_cost_and_monotonicity (a k : ℕ) : k ≤ threshold_power a k :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)

theorem le_pow_base {a k : ℕ} (hk : 1 ≤ k) : a ≤ threshold_power a k := by
  have h1 : a ≤ threshold_power a 1 := by simp only [threshold_power, pow_one]; omega
  exact h1.trans (function_monotone_in_k a hk)

theorem sum_pow_le_max_succ (a j k : ℕ) : threshold_power a j + threshold_power a k ≤ threshold_power a (max j k + 1) := by
  have hj := function_monotone_in_k a (le_max_left j k)
  have hk := function_monotone_in_k a (le_max_right j k)
  rw [tower_succ_step_height_bound_roth_theorem]
  have : 2 * threshold_power a (max j k) ≤ 1000 * (a + 1) * threshold_power a (max j k) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem floor_exp_lower_bound (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

open MvPolynomial

section Sized
variable {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K}

theorem monotone_in_L (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hL : L ≤ L') (h : conditions X L y f) : conditions X' L' y f := by
  obtain ⟨P, hP, hS, he⟩ := h
  obtain ⟨hd, hn⟩ := hS
  refine ⟨P, hP, ⟨hd.trans (size_monotone_inductive_step_arithmetic hL), hn.trans ?_⟩, he⟩
  exact (Nat.pow_le_pow_left h_idempotent_eq _).trans (Nat.pow_le_pow_right (hX.trans h_idempotent_eq) (size_monotone_inductive_step_arithmetic hL))

theorem good_approx_zero (hX : 1 ≤ X) : conditions X L y (0 : K) := by
  refine ⟨MvPolynomial.X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    exact (by norm_num : 1 ≤ 2).trans (floor_exp_lower_bound L)
  · classical
    simp [bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs, support_X, coeff_X]
    exact Nat.one_le_pow _ _ hX

theorem good_approx_one (hX : 2 ≤ X) : conditions X L y (1 : K) := by
  classical
  have kernel_nonzero : (Finsupp.single none 1 : Option σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact (by norm_num : max 1 0 ≤ 2).trans (floor_exp_lower_bound L)
  · have hs : (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro m hm
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      simp [Ne.symm hc.1, Ne.symm hc.2] at hm
    calc bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_coefficient_sum_abs (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ)
        ≤ ∑ m ∈ {Finsupp.single none 1, 0}, ((MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ = 2 := by
          rw [Finset.sum_pair kernel_nonzero]
          simp [coeff_X, coeff_one, kernel_nonzero, kernel_nonzero.symm]
      _ ≤ X := hX
      _ ≤ X ^ size L := Nat.le_self_pow (by have := floor_exp_lower_bound L; omega) X
end Sized

variable {F : Type} [Field F] {𝒢 : Germ F} {X X' L L' a a' : ℕ}

theorem germ_bound_zero (hX : 1 ≤ X) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L 0 := ⟨𝒢.z.A.zero_mem, good_approx_zero hX⟩

theorem germ_bound_one (hX : 2 ≤ X) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L 1 := ⟨𝒢.z.A.one_mem, good_approx_one hX⟩

theorem germ_monotone_in_L (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hL : L ≤ L') {f : 𝒢.K} (h : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X' L' f :=
  ⟨h.1, monotone_in_L hX h_idempotent_eq hL h.2⟩

theorem germ_deriv_approx_monotone (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hL : L ≤ L') {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (h : 𝒢.independent_pair_structure X L v) : 𝒢.independent_pair_structure X' L' v :=
  ⟨h.1, fun b i => germ_monotone_in_L hX h_idempotent_eq hL (h.2 b i)⟩

theorem derivation_family_reindex {κ κ' : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.independent_pair_structure X L v) (e : κ' → κ)
    (he : Function.Injective e) : 𝒢.independent_pair_structure X L (v ∘ e) :=
  ⟨h.1.comp e he, fun b i => h.2 (e b) i⟩

theorem finite_set_monotone (hX : 1 ≤ X) (ha : a ≤ a') (h_idempotent_eq : X ≤ X') (hL : L ≤ L') {ι : Type} [Fintype ι] {f : ι → 𝒢.K}
    (h : 𝒢.lifting_hypotheses a X L f) : 𝒢.lifting_hypotheses a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨germ_monotone_in_L hX h_idempotent_eq hL (h.2 l).1, (h.2 l).2⟩⟩

theorem iterate_grow_monotone_number_field_approximation_and_witt_vectors {𝒢 : Germ ℚ} (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hL : L ≤ L') {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.bounded_by_iterate_transcendence_lift_instances a X L J f) : 𝒢.bounded_by_iterate_transcendence_lift_instances a X' L' J f :=
  ⟨finite_set_monotone hX le_rfl h_idempotent_eq hL h.1, h.2⟩

theorem germ_finite_set_monotone_a {𝒢 : Germ ℚ} (ha : a ≤ a') {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.bounded_by_iterate_transcendence_lift_instances a X L J f) : 𝒢.bounded_by_iterate_transcendence_lift_instances a' X L J f :=
  ⟨⟨h.1.1.trans ha, h.1.2⟩, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) left_kernel_of_one_minus_eps)⟩

section Laws
variable [CharZero F]

theorem derivation_on_base_field_is_zero (hR : germ_closure_properties_height_bound_roth_theorem_2) (𝒢 : Germ F) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) :
    d = 0 := by
  rw [(hR F 𝒢 0 0 0).2.2.1 d]
  simp [h]

theorem derivation_unique_by_generators (hR : germ_closure_properties_height_bound_roth_theorem_2) (𝒢 : Germ F) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) :
    d = d' :=
  sub_eq_zero.1 (derivation_on_base_field_is_zero hR 𝒢 _ fun i => by simp [h i])

theorem derivations_commute_recurrence_cost_and_monotonicity (hR : germ_closure_properties_height_bound_roth_theorem_2) (𝒢 : Germ F) (i j : Fin 𝒢.s) : ⁅𝒢.D i, 𝒢.D j⁆ = 0 :=
  derivation_on_base_field_is_zero hR 𝒢 _ fun k => by
    rw [Derivation.commutator_apply, 𝒢.dual, 𝒢.dual]
    split_ifs <;> simp

theorem generator_is_regular_at_origin (hR : germ_closure_properties_height_bound_roth_theorem_2) (𝒢 : Germ F) (hX : 2 ≤ X) (i : Fin 𝒢.s) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (𝒢.T i) :=
  ((hR F 𝒢 0 X L).2.1 hX).2 i

theorem germ_derivation_independent_embedding (hR : germ_closure_properties_height_bound_roth_theorem_2) (𝒢 : Germ F) (hX : 2 ≤ X) : 𝒢.independent_pair_structure X L 𝒢.D :=
  ((hR F 𝒢 0 X L).2.1 hX).1
end Laws

end bounded_height_framework_2.V.height_bound_roth_theorem.recurrence_cost_and_monotonicity
