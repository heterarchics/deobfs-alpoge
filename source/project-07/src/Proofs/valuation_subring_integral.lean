module
public import Proofs.diophantine_height_bounds
public import Proofs.integral_closure_transcendental

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
namespace valuation_submodule_existence

open Polynomial IntermediateField Module valuation_height_bounds_4.heights_valuations_kahler

variable {K : Type} [Field K] [Algebra ℚ K]

theorem aeval_t_in_adjoin_t {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {a : K} (ha : a ∈ O)
    (g : ℚ[X]) : aeval a g ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO _) (O.pow_mem ha _)

theorem eval₂_mem {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {a b : K} (ha : a ∈ O)
    (hb : b ∈ O) (S : ℚ[X][X]) : S.eval₂ (aeval a : ℚ[X] →ₐ[ℚ] K).toRingHom b ∈ O := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => O.mul_mem _ _ (aeval_t_in_adjoin_t hO ha _) (O.pow_mem hb _)

omit [Algebra ℚ K] in
theorem valuation_lt_one_for_maximal_ideal_element {O : ValuationSubring K} {z : K} (hz : z⁻¹ ∉ O) : O.valuation z < 1 := by
  by_contra h
  rw [not_lt] at h
  exact hz ((O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h))

theorem algebra_map_valuation_is_one {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {c : ℚ}
    (hc : c ≠ 0) : O.valuation (algebraMap ℚ K c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have kernel_nonzero : algebraMap ℚ K c ≠ 0 := (map_ne_zero (algebraMap ℚ K)).2 hc
  have hpos : 0 < O.valuation (algebraMap ℚ K c) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 kernel_nonzero
  rw [map_inv₀ (algebraMap ℚ K), map_inv₀ O.valuation] at h2
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem valuation_one_of_coprime {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {a : K} {c : ℚ}
    (ha : a ∈ O) (hac : O.valuation (a - algebraMap ℚ K c) < 1) {g : ℚ[X]} (hg : g.eval c ≠ 0) :
    O.valuation (aeval a g) = 1 := by
  obtain ⟨W, hW⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := g)
  have e : aeval a g = algebraMap ℚ K (g.eval c) + (a - algebraMap ℚ K c) * aeval a W := by
    have := congrArg (aeval a) hW
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hu := algebra_map_valuation_is_one hO hg
  have implies_sum_bounds := (O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t hO ha W)
  rw [e, Valuation.map_add_eq_of_lt_left, hu]
  rw [hu, map_mul]
  calc O.valuation (a - algebraMap ℚ K c) * O.valuation (aeval a W)
      ≤ O.valuation (a - algebraMap ℚ K c) * 1 := mul_le_mul' le_rfl implies_sum_bounds
    _ < 1 := by rwa [mul_one]

def valuation_subring_comap_laurent (ι : K →ₐ[ℚ] LaurentSeries ℚ) : ValuationSubring K :=
  (Valued.v : Valuation (LaurentSeries ℚ) (WithZero (Multiplicative ℤ))).valuationSubring.comap ι.toRingHom

theorem mem_comap_iff_valuation_le_one_valuation_subring_integral_closure_2 {ι : K →ₐ[ℚ] LaurentSeries ℚ} {u : K} :
    u ∈ valuation_subring_comap_laurent ι ↔ Valued.v (ι u) ≤ 1 := by
  rw [valuation_subring_comap_laurent, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
  rfl

theorem rational_in_comap_subring (ι : K →ₐ[ℚ] LaurentSeries ℚ) (c : ℚ) : algebraMap ℚ K c ∈ valuation_subring_comap_laurent ι := by
  rw [mem_comap_iff_valuation_le_one_valuation_subring_integral_closure_2, ι.commutes]
  have h : algebraMap ℚ (LaurentSeries ℚ) c = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C c) := by
    rw [HahnSeries.ofPowerSeries_C]
    exact congrArg (· c) (Subsingleton.elim (algebraMap ℚ (LaurentSeries ℚ)) HahnSeries.C)
  exact (LaurentSeries.val_le_one_iff_eq_coe ℚ _).2 ⟨_, h.symm⟩

theorem exp_neg_one_lt_one_valuation_subring_integral_closure_2 : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

theorem small_valuation_inverse_not_in_subring {ι : K →ₐ[ℚ] LaurentSeries ℚ} {z : K} (hz : z ≠ 0)
    (boolean_component_weight : Valued.v (ι z) ≤ WithZero.exp (-1 : ℤ)) : z⁻¹ ∉ valuation_subring_comap_laurent ι := by
  intro h
  rw [mem_comap_iff_valuation_le_one_valuation_subring_integral_closure_2] at h
  have h1 : Valued.v (ι z⁻¹) * Valued.v (ι z) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hz, map_one, map_one]
  have h2 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (ι z⁻¹) * Valued.v (ι z) := h1.symm
      _ ≤ 1 * WithZero.exp (-1 : ℤ) := mul_le_mul' h boolean_component_weight
      _ = WithZero.exp (-1 : ℤ) := one_mul _
  exact absurd h2 (not_le.2 exp_neg_one_lt_one_valuation_subring_integral_closure_2)

theorem valuation_bound_for_positive_order_laurent_series {f : LaurentSeries ℚ} (hf : 0 < f.orderTop) :
    Valued.v f ≤ WithZero.exp (-1 : ℤ) := by
  refine (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero ℚ (D := 1)).2 fun n hn => ?_
  refine HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_le_of_lt ?_ hf)
  exact_mod_cast (Int.lt_add_one_iff.mp hn : n ≤ 0)

theorem integral_element_in_valuation_ring_order_ge_submodule {π u : K} {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (hπ : π ∈ O)
    (hu : IsIntegral (Algebra.adjoin ℚ ({π} : Set K)) u) : u ∈ O :=
  (bounded_height_framework.valuation_transcendence_main.integral_closure_module_basis.integral_closure_char_t π u).2 hu O hO hπ

theorem integral_shifted_element {P : ℚ[X][X]} {x y : K} (x₀ : ℚ) (hP : P.Monic) (hm : entropy_axioms_full P x y) :
    IsIntegral (Algebra.adjoin ℚ ({x - algebraMap ℚ K x₀} : Set K)) y := by
  set R₀ := Algebra.adjoin ℚ ({x - algebraMap ℚ K x₀} : Set K)
  have hx : x ∈ R₀ := by
    have e : x = (x - algebraMap ℚ K x₀) + algebraMap ℚ K x₀ := by ring
    rw [e]
    exact R₀.add_mem (Algebra.subset_adjoin rfl) (R₀.algebraMap_mem x₀)
  let φ : ℚ[X] →+* R₀ := (aeval (⟨x, hx⟩ : R₀)).toRingHom
  refine ⟨P.map φ, hP.map φ, ?_⟩
  rw [eval₂_map]
  convert hm.root using 2
  exact RingHom.ext fun g => by simp [φ]

theorem basis_elements_integral_over_t (𝓑 : witt_polynomial_data ℚ K) (l : Fin (𝓑.m + 1)) :
    IsIntegral (Algebra.adjoin ℚ ({𝓑.t} : Set K)) (𝓑.ω l) := by
  set R₀ := Algebra.adjoin ℚ ({𝓑.t} : Set K)
  let M : Submodule R₀ K := Submodule.span R₀ (Set.range fun l => (𝓑.ω l : K))
  have hgen : ∀ l l', (𝓑.ω l : K) * 𝓑.ω l' ∈ M := by
    intro l l'
    rw [𝓑.mul_eq]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : aeval 𝓑.t (𝓑.table l l' a) ∈ R₀ := aeval_mem_adjoin_singleton ℚ _
    have e : aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a = (⟨_, hmem⟩ : R₀) • (𝓑.ω a : K) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hmul : ∀ u v, u ∈ M → v ∈ M → u * v ∈ M := by
    intro u v hu boolean_component_weight
    have h := Submodule.mul_mem_mul hu boolean_component_weight
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact hgen a b
  have house_one_le_one_house_function_and_theta_polynomials : (1 : K) ∈ M := by
    rw [← 𝓑.omega_zero_eq_one]
    exact Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (M.toSubalgebra house_one_le_one_house_function_and_theta_polynomials hmul) (Submodule.fg_span (Set.finite_range _)) _
    (Submodule.subset_span ⟨l, rfl⟩)

def p_plus_inverse_val (P : ℚ[X][X]) (x₀ y₀ : ℚ) : ℚ[X] := P.map (evalRingHom x₀) /ₘ (X - C y₀)

theorem eval_map_eq_evalEval (P : ℚ[X][X]) (x₀ y₀ : ℚ) : (P.map (evalRingHom x₀)).eval y₀ = P.evalEval x₀ y₀ := by
  rw [evalEval, eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, eval_add, hp, hq]
  | monomial n a => simp

theorem division_identity_when_root {P : ℚ[X][X]} {x₀ y₀ : ℚ} (bounded_integral_power_and_root : P.evalEval x₀ y₀ = 0) :
    (X - C y₀) * p_plus_inverse_val P x₀ y₀ = P.map (evalRingHom x₀) :=
  mul_divByMonic_eq_iff_isRoot.2 (by rw [IsRoot, eval_map_eq_evalEval, bounded_integral_power_and_root])

theorem quotient_nonzero_when_nonsingular {P : ℚ[X][X]} {x₀ y₀ : ℚ} (bounded_integral_power_and_root : P.evalEval x₀ y₀ = 0)
    (homogeneous_poly_deriv_at_zero : (derivative P).evalEval x₀ y₀ ≠ 0) : (p_plus_inverse_val P x₀ y₀).eval y₀ ≠ 0 := by
  have h := congrArg (fun g => (derivative g).eval y₀) (division_identity_when_root bounded_integral_power_and_root)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, derivative_map, eval_map_eq_evalEval] at h
  rwa [h]

theorem existence_of_witness_polynomial_valuation_subring_integral_closure_2 {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} (hm : entropy_axioms_full P x y)
    (bounded_integral_power_and_root : P.evalEval x₀ y₀ = 0) : ∃ S : ℚ[X][X], (y - algebraMap ℚ K y₀) * aeval y (p_plus_inverse_val P x₀ y₀) =
      (x - algebraMap ℚ K x₀) * S.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  have hdvd : C (X - C x₀) ∣ P - P.map (C.comp (evalRingHom x₀)) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    simpa [coeff_map] using X_sub_C_dvd_sub_C_eval (a := x₀) (p := P.coeff i)
  obtain ⟨S, hS⟩ := hdvd
  refine ⟨-S, ?_⟩
  set e := (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom
  have key : e.comp (C.comp (evalRingHom x₀)) = (algebraMap ℚ K).comp (evalRingHom x₀) :=
    RingHom.ext fun g => by simp [e]
  have hr : eval₂ e y P = 0 := hm.root
  have h1 := congrArg (fun F => F.eval₂ e y) hS
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, hr, key, zero_sub] at h1
  calc (y - algebraMap ℚ K y₀) * aeval y (p_plus_inverse_val P x₀ y₀) = aeval y ((X - C y₀) * p_plus_inverse_val P x₀ y₀) := by simp
    _ = eval₂ ((algebraMap ℚ K).comp (evalRingHom x₀)) y P := by
      rw [division_identity_when_root bounded_integral_power_and_root, aeval_def, eval₂_map]
    _ = _ := by
      rw [eval₂_neg, mul_neg, ← neg_eq_iff_eq_neg.2 h1.symm]
      simp [e]

def integral_closure_submodule_valuation_subring_integral_closure_2 (π : K) : Submodule ℚ K where
  carrier := {u | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → π ∈ O → u ∈ O}
  add_mem' ha hb O hO hπ := O.add_mem _ _ (ha O hO hπ) (hb O hO hπ)
  zero_mem' O _ _ := O.zero_mem
  smul_mem' c u hu O hO hπ := by
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (hO c) (hu O hO hπ)

def integral_pair_set (π : K) (n : ℕ) : Submodule ℚ K where
  carrier := {f | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    (π⁻¹ ∈ O → f ∈ O) ∧ (π⁻¹ ∉ O → π ^ n * f ∈ O)}
  add_mem' ha hb O hO := ⟨fun h => O.add_mem _ _ ((ha O hO).1 h) ((hb O hO).1 h),
    fun h => by rw [mul_add]; exact O.add_mem _ _ ((ha O hO).2 h) ((hb O hO).2 h)⟩
  zero_mem' O _ := ⟨fun _ => O.zero_mem, fun _ => by rw [mul_zero]; exact O.zero_mem⟩
  smul_mem' c f hf O hO := ⟨fun h => by rw [Algebra.smul_def]; exact O.mul_mem _ _ (hO c) ((hf O hO).1 h),
    fun h => by rw [Algebra.smul_def, mul_left_comm]; exact O.mul_mem _ _ (hO c) ((hf O hO).2 h)⟩

theorem filtered_submodule_membership_iff (π : K) (n : ℕ) (f : K) : f ∈ integral_pair_set π n ↔
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ (π⁻¹ ∉ O ∧ f / π⁻¹ ^ n ∈ O) := by
  have e : f / π⁻¹ ^ n = π ^ n * f := by rw [inv_pow, div_inv_eq_mul, mul_comm]
  simp only [e]
  constructor
  · intro hf O hO
    by_cases h : π⁻¹ ∈ O
    · exact Or.inl ((hf O hO).1 h)
    · exact Or.inr ⟨h, (hf O hO).2 h⟩
  · intro hf O hO
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hf O hO with h' | h'
      · exact h'
      · exact absurd h h'.1
    · rcases hf O hO with h' | h'
      · have hπ : π ∈ O := by simpa using (O.mem_or_inv_mem π⁻¹).resolve_left h
        exact O.mul_mem _ _ (O.pow_mem hπ n) h'
      · exact h'.2

theorem scaled_element_in_integral_closure_valuation_subring_integral_closure_2 {π f : K} {n : ℕ} (hf : f ∈ integral_pair_set π n) : π ^ n * f ∈ integral_closure_submodule_valuation_subring_integral_closure_2 π := by
  intro O hO hπ
  by_cases h : π⁻¹ ∈ O
  · exact O.mul_mem _ _ (O.pow_mem hπ n) ((hf O hO).1 h)
  · exact (hf O hO).2 h

def trunc_lt (π : K) (𝓑 : witt_polynomial_data ℚ K) (n : ℕ) : Submodule ℚ K :=
  Submodule.span ℚ (Set.range fun q : Fin n × Fin (𝓑.m + 1) => π ^ (q.1 : ℕ) * 𝓑.ω q.2)

theorem integral_closure_covered_by_span {π : K} (𝓑 : witt_polynomial_data ℚ K) (ht : 𝓑.t = π)
    (hint : ∀ f : K, IsIntegral (Algebra.adjoin ℚ ({π} : Set K)) f →
      ∃ c : Fin (𝓑.m + 1) → ℚ[X], f = ∑ l, aeval π (c l) * 𝓑.ω l) (n : ℕ) :
    integral_closure_submodule_valuation_subring_integral_closure_2 π ≤ trunc_lt π 𝓑 n ⊔ (integral_closure_submodule_valuation_subring_integral_closure_2 π).map (LinearMap.mulLeft ℚ (π ^ n)) := by
  subst ht
  intro u hu
  obtain ⟨c, rfl⟩ := hint u ((bounded_height_framework.valuation_transcendence_main.integral_closure_module_basis.integral_closure_char_t _ _).1 hu)
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  by_cases hi : i < n
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨(⟨i, hi⟩, l), rfl⟩)
  · refine Submodule.mem_sup_right ⟨𝓑.t ^ (i - n) * 𝓑.ω l, fun O hO ht => ?_, ?_⟩
    · exact O.mul_mem _ _ (O.pow_mem ht _) (integral_element_in_valuation_ring_order_ge_submodule hO ht (basis_elements_integral_over_t 𝓑 l))
    · simp only [LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hi)]

theorem finite_rank_bound_valuation_subring_integral_closure_2 (π : K) (𝓑 : witt_polynomial_data ℚ K) (n : ℕ) : finrank ℚ (trunc_lt π 𝓑 n) ≤ n * (𝓑.m + 1) := by
  have h := finrank_range_le_card (R := ℚ) fun q : Fin n × Fin (𝓑.m + 1) => π ^ (q.1 : ℕ) * 𝓑.ω q.2
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  exact h

theorem rank_inequality_ker_quotient {E L : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup L] [Module ℚ L]
    [FiniteDimensional ℚ L] (S H : Submodule ℚ E) [FiniteDimensional ℚ S] (h_diff_implies_strict : H ≤ S) (φ : L →ₗ[ℚ] E)
    (hφ : ∀ v, φ v ∈ S) :
    finrank ℚ L + finrank ℚ H ≤ finrank ℚ (LinearMap.ker (H.mkQ ∘ₗ φ)) + finrank ℚ S := by
  set χ := H.mkQ ∘ₗ S.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker χ
  have h2 := LinearMap.finrank_range_add_finrank_ker (H.mkQ ∘ₗ φ)
  have existence_of_differentiable_determinant_function : finrank ℚ (LinearMap.ker χ) = finrank ℚ H := by
    have e : LinearMap.ker χ = H.comap S.subtype := by
      ext v
      simp [χ]
    rw [e]
    exact (Submodule.comapSubtypeEquivOfLe h_diff_implies_strict).finrank_eq
  have hle : LinearMap.range (H.mkQ ∘ₗ φ) ≤ LinearMap.range χ := by
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨φ v, hφ v⟩, rfl⟩
  have := Submodule.finrank_mono hle
  omega

theorem valuation_membership_and_bound_valuation_subring_integral_closure_2 {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic)
    (hm : entropy_axioms_full P x y) (hB : hensel_lift_condition_diophantine_counting_height_bounds ι x y x₀ y₀) (pi_ne_zero_2 : x - algebraMap ℚ K x₀ ≠ 0) :
    x - algebraMap ℚ K x₀ ∈ valuation_subring_comap_laurent ι ∧ (valuation_subring_comap_laurent ι).valuation (x - algebraMap ℚ K x₀) < 1 ∧
      (valuation_subring_comap_laurent ι).valuation (y - algebraMap ℚ K y₀) < 1 ∧ y ∈ valuation_subring_comap_laurent ι := by
  have h_val_lt_one : Valued.v (ι (x - algebraMap ℚ K x₀)) = WithZero.exp (-1 : ℤ) := by
    rw [hB.1]
    exact LaurentSeries.valuation_single_zpow ℚ 1
  have hπ : x - algebraMap ℚ K x₀ ∈ valuation_subring_comap_laurent ι := mem_comap_iff_valuation_le_one_valuation_subring_integral_closure_2.2 (h_val_lt_one.le.trans exp_neg_one_lt_one_valuation_subring_integral_closure_2.le)
  refine ⟨hπ, valuation_lt_one_for_maximal_ideal_element (small_valuation_inverse_not_in_subring pi_ne_zero_2 h_val_lt_one.le), ?_,
    integral_element_in_valuation_ring_order_ge_submodule (rational_in_comap_subring ι) hπ (integral_shifted_element x₀ hP hm)⟩
  by_cases h0 : y - algebraMap ℚ K y₀ = 0
  · rw [h0, map_zero]
    exact zero_lt_one
  · exact valuation_lt_one_for_maximal_ideal_element (small_valuation_inverse_not_in_subring h0 (valuation_bound_for_positive_order_laurent_series hB.2.1))

theorem polynomial_vanishing_from_valuation {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {π h r : K} (hπ : π ∈ O)
    (h_level_bound_2 : O.valuation π < 1) (pi_ne_zero_2 : π ≠ 0) (hh : O.valuation h = 1) (hr : r ∈ O) {j e : ℕ} {p : ℚ[X]}
    (hp : p ∈ degreeLT ℚ j) (heq : π ^ (j + e) * r = h ^ (j + e) * π ^ e * aeval π p) : p = 0 := by
  by_contra hp0
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hq hdvd
  set k := rootMultiplicity 0 p
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp0 hq
  have h_approx_2 : q.eval 0 ≠ 0 := fun h0 => hdvd (X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero]))
  have hkj : k < j := by
    have h1 : p.natDegree = k + q.natDegree := by
      rw [hq, natDegree_mul (pow_ne_zero _ X_ne_zero) zero_character_bounded_denominator, natDegree_X_pow]
    have h2 : p.natDegree < j := (natDegree_lt_iff_degree_lt hp0).2 (mem_degreeLT.1 hp)
    omega
  obtain ⟨i, rfl⟩ : ∃ i, j = k + 1 + i := ⟨j - (k + 1), by omega⟩
  rw [hq, map_mul, map_pow, aeval_X] at heq
  have e2 : π ^ (e + k) * (π ^ (1 + i) * r) = π ^ (e + k) * (h ^ (k + 1 + i + e) * aeval π q) := by
    calc _ = π ^ (k + 1 + i + e) * r := by ring
      _ = _ := by rw [heq]; ring
  have boolean_component_weight := congrArg O.valuation (mul_left_cancel₀ (pow_ne_zero _ pi_ne_zero_2) e2)
  have hQ : O.valuation (aeval π q) = 1 :=
    valuation_one_of_coprime hO hπ (by rwa [map_zero, sub_zero]) h_approx_2
  rw [map_mul, map_mul, map_pow, map_pow, hh, hQ, one_pow, mul_one] at boolean_component_weight
  have r_le_bound := (O.valuation_le_one_iff _).2 hr
  have hlt : O.valuation π ^ (1 + i) * O.valuation r < 1 := by
    rw [pow_add, pow_one]
    calc O.valuation π * O.valuation π ^ i * O.valuation r ≤ O.valuation π * 1 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' h_level_bound_2.le i)) r_le_bound
      _ < 1 := by rwa [mul_one, mul_one]
  exact absurd boolean_component_weight (ne_of_lt hlt)

theorem coefficient_integrality_condition {P : ℚ[X][X]} {x y : K} {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic)
    (hm : entropy_axioms_full P x y) (bounded_integral_power_and_root : P.evalEval x₀ y₀ = 0) (hB : hensel_lift_condition_diophantine_counting_height_bounds ι x y x₀ y₀)
    (pi_ne_zero_2 : x - algebraMap ℚ K x₀ ≠ 0) {j e : ℕ} {f r : K} {p : ℚ[X]}
    (hf : f ∈ integral_pair_set (x - algebraMap ℚ K x₀) (j + e)) (hr : r ∈ integral_closure_submodule_valuation_subring_integral_closure_2 (x - algebraMap ℚ K x₀))
    (heq : (x - algebraMap ℚ K x₀) ^ (j + e) * f = aeval y (p_plus_inverse_val P x₀ y₀) ^ (j + e) *
      (x - algebraMap ℚ K x₀) ^ e * aeval (x - algebraMap ℚ K x₀) p + (x - algebraMap ℚ K x₀) ^ (j + e) * r) :
    valuation_ring_order_condition ι j f := by
  set π := x - algebraMap ℚ K x₀ with pi_def_eq
  set h := aeval y (p_plus_inverse_val P x₀ y₀)
  have e1 : π ^ j * f = h ^ (j + e) * aeval π p + π ^ j * r := by
    apply mul_left_cancel₀ (pow_ne_zero e pi_ne_zero_2)
    calc π ^ e * (π ^ j * f) = π ^ (j + e) * f := by ring
      _ = _ := by rw [heq]; ring
  have sz_and_ratio_bounds := rational_in_comap_subring ι
  obtain ⟨h_pi, h_val_lt_one_8, hylt, y_eq_xi_a⟩ := valuation_membership_and_bound_valuation_subring_integral_closure_2 hP hm hB pi_ne_zero_2
  have hB' := hB.2.2 (valuation_subring_comap_laurent ι) sz_and_ratio_bounds h_val_lt_one_8 hylt
  refine ⟨?_, fun O hO => ?_⟩
  · have hmem : π ^ j * f ∈ valuation_subring_comap_laurent ι := by
      rw [e1]
      exact add_mem (mul_mem (pow_mem (aeval_t_in_adjoin_t sz_and_ratio_bounds y_eq_xi_a _) _) (aeval_t_in_adjoin_t sz_and_ratio_bounds h_pi _))
        (mul_mem (pow_mem h_pi _) (hr _ sz_and_ratio_bounds h_pi))
    have h0 := (hB' _).1 hmem
    rw [map_mul, map_pow, hB.1, HahnSeries.single_pow, one_pow] at h0
    by_cases rational_in_zmultiples_implies_zero : ι f = 0
    · rw [rational_in_zmultiples_implies_zero, HahnSeries.order_zero]
      omega
    · rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) rational_in_zmultiples_implies_zero,
        HahnSeries.order_single one_ne_zero] at h0
      simp only [nsmul_eq_mul, mul_one] at h0
      omega
  · by_cases hinv : π⁻¹ ∈ O
    · exact Or.inl ((hf O hO).1 hinv)
    have pi_in_ring : π ∈ O := by simpa using (O.mem_or_inv_mem π⁻¹).resolve_left hinv
    have h_key_input : y ∈ O := integral_element_in_valuation_ring_order_ge_submodule hO pi_in_ring (integral_shifted_element x₀ hP hm)
    by_cases hy : O.valuation (y - algebraMap ℚ K y₀) < 1
    · exact Or.inr (hB.2.2 O hO (valuation_lt_one_for_maximal_ideal_element hinv) hy)
    left
    have hy1 : O.valuation (y - algebraMap ℚ K y₀) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (sub_mem h_key_input (hO y₀))) (not_lt.1 hy)
    have hy0 : y - algebraMap ℚ K y₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hy1
      exact zero_ne_one hy1
    have h_inv_in_o : (y - algebraMap ℚ K y₀)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hy1, inv_one])
    obtain ⟨S, hS⟩ := existence_of_witness_polynomial_valuation_subring_integral_closure_2 (x₀ := x₀) (y₀ := y₀) hm bounded_integral_power_and_root
    have h_x_ne_zero : x ∈ O := by simpa [π] using O.add_mem _ _ pi_in_ring (hO x₀)
    have h_w_bound_2 := O.mul_mem _ _ (eval₂_mem hO h_x_ne_zero h_key_input S) h_inv_in_o
    have sl2_lower_nonzero : h = π * (S.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y * (y - algebraMap ℚ K y₀)⁻¹) := by
      rw [← mul_assoc, ← hS, mul_comm (y - algebraMap ℚ K y₀) h, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
    have e2 : f = π ^ e * (S.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y * (y - algebraMap ℚ K y₀)⁻¹) ^ (j + e) *
        aeval π p + r := by
      apply mul_left_cancel₀ (pow_ne_zero j pi_ne_zero_2)
      rw [e1, sl2_lower_nonzero]
      ring_nf
    rw [e2]
    exact add_mem (mul_mem (mul_mem (pow_mem pi_in_ring _) (pow_mem h_w_bound_2 _)) (aeval_t_in_adjoin_t hO pi_in_ring _)) (hr O hO pi_in_ring)

end valuation_submodule_existence

open Polynomial IntermediateField Module valuation_height_bounds_4.heights_valuations_kahler valuation_submodule_existence in
theorem main_result_assembly_diophantine_counting_height_bounds (reduced : valuation_height_bounds_4.heights_valuations_kahler.integral_basis_existence_heights_valuations_kahler_3) (degree_plus_one_le_val_plus_bound : valuation_height_bounds_4.heights_valuations_kahler.valuation_submodule_rank_formula_heights_valuations_kahler) :
    valuation_submodule_existence := by
  intro K _ _ P x y x₀ y₀ ι hP hm bounded_integral_power_and_root homogeneous_poly_deriv_at_zero hK hB j
  set π := x - algebraMap ℚ K x₀ with pi_def_eq
  have pi_t_ne_zero : Transcendental ℚ π := fun h => hm.transcendental (by
    have e : x = π + algebraMap ℚ K x₀ := by simp [π]
    rw [e]
    exact h.add (isAlgebraic_algebraMap x₀))
  have pi_ne_zero_2 : π ≠ 0 := pi_t_ne_zero.ne_zero
  have hπi : Transcendental ℚ π⁻¹ := fun h => pi_t_ne_zero (IsAlgebraic.inv_iff.1 h)
  obtain ⟨n₀, hn₀⟩ := degree_plus_one_le_val_plus_bound ℚ K hK π⁻¹ hπi
  obtain ⟨𝓑, h_basis, h_reduced, -⟩ := reduced ℚ K hK π pi_t_ne_zero
  set n := j + n₀ with hn
  have h_intro_var_15 := hn₀ n (by omega) (integral_pair_set π n) (filtered_submodule_membership_iff π n)
  have hadj : ℚ⟮π⁻¹⟯ = ℚ⟮π⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self ℚ π)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self ℚ π⁻¹)))
  have hd : finrank ℚ⟮π⟯ K = 𝓑.m + 1 := by
    rw [← h_basis, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  rw [hadj, hd] at h_intro_var_15
  have sz_and_ratio_bounds := rational_in_comap_subring ι
  obtain ⟨h_pi, h_val_lt_one_8, hylt, y_eq_xi_a⟩ := valuation_membership_and_bound_valuation_subring_integral_closure_2 hP hm hB pi_ne_zero_2
  set A := (integral_closure_submodule_valuation_subring_integral_closure_2 π).map (LinearMap.mulLeft ℚ (π ^ n))
  set h := aeval y (p_plus_inverse_val P x₀ y₀)
  let β : degreeLT ℚ j →ₗ[ℚ] K :=
    LinearMap.mulLeft ℚ (h ^ n * π ^ n₀) ∘ₗ (aeval π).toLinearMap ∘ₗ (degreeLT ℚ j).subtype
  let φ : integral_pair_set π n →ₗ[ℚ] K ⧸ A := A.mkQ ∘ₗ LinearMap.mulLeft ℚ (π ^ n) ∘ₗ (integral_pair_set π n).subtype
  set index_type_sum_product := (trunc_lt π 𝓑 n).map A.mkQ
  set derivation_height_bounds_2 := LinearMap.range (A.mkQ ∘ₗ β)
  have h_frobenius_defect_eq := integral_closure_covered_by_span 𝓑 h_basis h_reduced n
  have h_mkq_in_class : ∀ u ∈ integral_closure_submodule_valuation_subring_integral_closure_2 π, A.mkQ u ∈ index_type_sum_product := by
    intro u hu
    obtain ⟨s, hs, a, ha, rfl⟩ := Submodule.mem_sup.1 (h_frobenius_defect_eq hu)
    rw [map_add, Submodule.mkQ_apply A a, (Submodule.Quotient.mk_eq_zero A).2 ha, add_zero]
    exact Submodule.mem_map_of_mem hs
  have hβ : ∀ p, β p ∈ integral_closure_submodule_valuation_subring_integral_closure_2 π := by
    intro p O hO pi_in_ring
    have h_key_input := integral_element_in_valuation_ring_order_ge_submodule hO pi_in_ring (integral_shifted_element x₀ hP hm)
    exact O.mul_mem _ _ (O.mul_mem _ _ (O.pow_mem (aeval_t_in_adjoin_t hO h_key_input _) _) (O.pow_mem pi_in_ring _)) (aeval_t_in_adjoin_t hO pi_in_ring _)
  have h_diff_implies_strict : derivation_height_bounds_2 ≤ index_type_sum_product := by
    rintro _ ⟨p, rfl⟩
    exact h_mkq_in_class _ (hβ p)
  have quasiconvex_descendant : ∀ v, φ v ∈ index_type_sum_product := fun v => h_mkq_in_class _ (scaled_element_in_integral_closure_valuation_subring_integral_closure_2 v.2)
  have h_log_height_eq_2 : (valuation_subring_comap_laurent ι).valuation h = 1 :=
    valuation_one_of_coprime sz_and_ratio_bounds y_eq_xi_a hylt (quotient_nonzero_when_nonsingular bounded_integral_power_and_root homogeneous_poly_deriv_at_zero)
  have hinj : Function.Injective (A.mkQ ∘ₗ β) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
    obtain ⟨r, hr, hr'⟩ := hp
    exact Subtype.ext (polynomial_vanishing_from_valuation sz_and_ratio_bounds h_pi h_val_lt_one_8 pi_ne_zero_2 h_log_height_eq_2 (hr _ sz_and_ratio_bounds h_pi) (e := n₀) p.2 hr')
  have h_second_component_9 : finrank ℚ derivation_height_bounds_2 = j := by
    rw [LinearMap.finrank_range_of_inj hinj, (degreeLTEquiv ℚ j).finrank_eq, Module.finrank_fin_fun]
  have : FiniteDimensional ℚ (trunc_lt π 𝓑 n) := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have h_exists_bound : finrank ℚ index_type_sum_product ≤ n * (𝓑.m + 1) := (Submodule.finrank_map_le _ _).trans (finite_rank_bound_valuation_subring_integral_closure_2 π 𝓑 n)
  refine ⟨(LinearMap.ker (derivation_height_bounds_2.mkQ ∘ₗ φ)).map (integral_pair_set π n).subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    by_cases hfin : FiniteDimensional ℚ (integral_pair_set π n)
    · have hc := rank_inequality_ker_quotient index_type_sum_product derivation_height_bounds_2 h_diff_implies_strict φ quasiconvex_descendant
      rw [h_second_component_9] at hc
      omega
    · rw [Module.finrank_of_not_finite hfin] at h_intro_var_15
      have : j ≤ n * (𝓑.m + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right n (Nat.succ_pos _))
      omega
  · rintro _ ⟨v, boolean_component_weight, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at boolean_component_weight
    obtain ⟨p, hp⟩ := boolean_component_weight
    have hp' := (Submodule.Quotient.eq A).1 hp
    obtain ⟨r, hr, hr'⟩ := hp'
    refine coefficient_integrality_condition (p := (p : ℚ[X])) hP hm bounded_integral_power_and_root hB pi_ne_zero_2 v.2 (neg_mem hr) ?_
    have e : π ^ n * r = h ^ n * π ^ n₀ * aeval π (p : ℚ[X]) - π ^ n * v := hr'
    show π ^ n * (v : K) = h ^ n * π ^ n₀ * aeval π (p : ℚ[X]) + π ^ n * -r
    rw [mul_neg, e]
    ring
end valuation_height_bounds_4.diophantine_counting_height_bounds
