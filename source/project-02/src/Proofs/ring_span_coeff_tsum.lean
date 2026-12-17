import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

theorem hahn_series_neg_coeff_finite_support (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic ((-y.order).toNat)).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem scaled_coeff_support_finite (y : R⸨X⸩) (f : ℕ → R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • f l).Finite :=
  (hahn_series_neg_coeff_finite_support y).subset fun l hl h => hl (by simp [h])

theorem tsum_in_span (a : ℕ → R) (f : ℕ → R⸨X⸩) :
    ∑ᶠ l, a l • f l ∈ Submodule.span R (Set.range f) := by
  by_cases h : (Function.support fun l => a l • f l).Finite
  · rw [finsum_eq_sum _ h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [finsum_of_infinite_support h]
    exact Submodule.zero_mem _

theorem weierstrass_mul {a b : ℕ} {x y : R⸨X⸩} (hx : leading_term_at_k a x) (hy : leading_term_at_k b y) : leading_term_at_k (a + b) (x * y) := by
  have log_height_bound : ∀ i k : ℤ, i + k ≤ -((a + b : ℕ) : ℤ) → (i, k) ≠ (-(a : ℤ), -(b : ℤ)) → x.coeff i * y.coeff k = 0 := by
    intro i k hik kernel_nonzero
    by_cases hi : i < -(a : ℤ)
    · rw [hx.2 i hi, zero_mul]
    by_cases hk : k < -(b : ℤ)
    · rw [hy.2 k hk, mul_zero]
    exact absurd (Prod.ext (by push_cast at hik; omega) (by push_cast at hik; omega)) kernel_nonzero
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_mul, Finset.sum_eq_single (-(a : ℤ), -(b : ℤ))]
    · rw [hx.1, hy.1, one_mul]
    · rintro ⟨i, k⟩ hik kernel_nonzero
      rw [Finset.mem_antidiagonal] at hik
      exact log_height_bound i k hik.2.2.le kernel_nonzero
    · intro hnot
      by_cases eval_sum_result_2 : (1 : R) = 0
      · rw [hx.1, hy.1, eval_sum_result_2, mul_zero]
      · refine absurd ?_ hnot
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, ?_, by push_cast; ring⟩
        · rw [HahnSeries.mem_support, hx.1]; exact eval_sum_result_2
        · rw [HahnSeries.mem_support, hy.1]; exact eval_sum_result_2
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    exact log_height_bound p.1 p.2 (hp.2.2 ▸ hn.le) fun h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := hp.2.2
      push_cast at this hn
      omega

variable (C : step_function_structure_matrix_step_filtration_foundations R g)

theorem ring_eq_span_range_f (hC : C.good_hypotheses) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (Set.range C.f) := by
  have hmul : ∀ x z, x ∈ Submodule.span R (Set.range C.f) → z ∈ Submodule.span R (Set.range C.f) →
      x * z ∈ Submodule.span R (Set.range C.f) := by
    intro x z hx hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact hC.mul i j
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add u v _ _ hu frame_derivative_formula => rw [mul_add]; exact Submodule.add_mem _ hu frame_derivative_formula
      | smul r u _ hu =>
        rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul]
        exact Submodule.smul_mem _ r hu
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add u v _ _ hu frame_derivative_formula => rw [add_mul]; exact Submodule.add_mem _ hu frame_derivative_formula
    | smul r u _ hu =>
      rw [smul_eq_algebraMap_mul, mul_assoc, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ r hu
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R R⸨X⸩ r), ← smul_eq_algebraMap_mul, ← hC.one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
    | add u v _ _ hu frame_derivative_formula => exact Submodule.add_mem _ hu frame_derivative_formula
    | mul u v _ _ hu frame_derivative_formula => exact hmul u v hu frame_derivative_formula
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add u v _ _ hu frame_derivative_formula => exact C.ring.add_mem hu frame_derivative_formula
    | smul r u _ hu => exact subalgebra_closed_under_smul_from_base _ r hu

theorem expand_as_finite_sum (hC : C.good_hypotheses) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have hcoeff : ∀ l ∉ C.cardinality_delta_norm_bounds, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.valuation_subring_span_decomposition l hl l hl]; simp
    · intro i _ zero_set_degree_bound_degree_bounds_and_linear_dependence
      by_cases hi : i ∈ C.cardinality_delta_norm_bounds
      · rw [hC.zero i hi, HahnSeries.coeff_zero, mul_zero]
      · rw [hC.valuation_subring_span_decomposition i hi l hl]; simp [Ne.symm zero_set_degree_bound_degree_bounds_and_linear_dependence]
    · intro hl'
      rw [Finsupp.notMem_support_iff.1 hl', zero_mul]
  have log_height_bound : ∀ l : ℕ, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.cardinality_delta_norm_bounds
    · rw [hC.zero l hl, smul_zero, smul_zero]
    · rw [hcoeff l hl]
  simp_rw [log_height_bound]
  rw [finsum_eq_sum_of_support_subset _ (s := c.support)]
  · rfl
  · intro l hl
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hl (by simp [h])

theorem ring_iff_finite_sum_expansion (hC : C.good_hypotheses) (y : R⸨X⸩) : y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  rw [ring_eq_span_range_f C hC]
  refine ⟨expand_as_finite_sum C hC, fun h => ?_⟩
  rw [h]
  exact tsum_in_span _ _

theorem f_k_weierstrass (hC : C.good_hypotheses) {j : ℕ} (hj : 2 * g ≤ j) : leading_term_at_k j (C.f j) := by
  have hj' : j ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range j h).2; omega
  refine ⟨by rw [hC.valuation_subring_span_decomposition j hj' j hj']; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range i h).2; omega
  rw [hC.valuation_subring_span_decomposition j hj' i hi]; simp only [show i ≠ j by omega, ↓reduceIte]

theorem canonical_structure_unique (hC : C.good_hypotheses) {C' : step_function_structure_matrix_step_filtration_foundations R g} (hC' : C'.good_hypotheses) (hg : C'.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds)
    (hr : C'.ring = C.ring) : C' = C := by
  have hf : ∀ l, C'.f l = C.f l := by
    intro l
    by_cases hl : l ∈ C.cardinality_delta_norm_bounds
    · rw [hC.zero l hl, hC'.zero l (by rw [hg]; exact hl)]
    · have hl' : l ∉ C'.cardinality_delta_norm_bounds := by rw [hg]; exact hl
      have hm : C'.f l ∈ C.ring := by  rw [← hr]; exact Algebra.subset_adjoin ⟨l, rfl⟩
      rw [(ring_iff_finite_sum_expansion C hC _).1 hm,       finsum_eq_single _ l]
      · rw [hC'.valuation_subring_span_decomposition l hl' l hl'];  simp
      · intro m hm'
        by_cases filter_eval_clear_denominator : m ∈ C.cardinality_delta_norm_bounds
        · rw [hC.zero m filter_eval_clear_denominator, smul_zero]
        · rw [hC'.valuation_subring_span_decomposition l hl' m (by  rw [hg]; exact filter_eval_clear_denominator)]; simp [hm']
  cases C
  cases C'
  simp only [step_function_structure_matrix_step_filtration_foundations.mk.injEq] at hg hf ⊢
  exact ⟨hg, funext hf⟩

theorem ring_is_adjoin_finite_set (hC : C.good_hypotheses) : C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.image_subset_range _ _))
  rintro _ ⟨j, rfl⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact Algebra.subset_adjoin ⟨j, hj, rfl⟩
  rw [not_le] at hj
  set p := C.f (2 * g + 1) * C.f (j - (2 * g + 1)) with hp
  have h_nat_degree_bound_3 : leading_term_at_k j p := by
    have := weierstrass_mul (f_k_weierstrass C hC (le_of_lt (Nat.lt_succ_self (2 * g))))
      (f_k_weierstrass C hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at this
  have h_44 : p ∈ Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) :=
    Subalgebra.mul_mem _ (ih _ (by omega)) (ih _ (by omega))
  have h_mul_mem : p ∈ C.ring := Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have exp_nilpotent_intertiner := (ring_iff_finite_sum_expansion C hC p).1 h_mul_mem
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)), Finset.sum_range_succ, h_nat_degree_bound_3.1, one_smul]
    at exp_nilpotent_intertiner
  · have : C.f j = p - ∑ l ∈ Finset.range j, p.coeff (-(l : ℤ)) • C.f l := by
      nth_rw 1 [exp_nilpotent_intertiner]; ring
    rw [this]
    refine Subalgebra.sub_mem _ h_44 (Subalgebra.sum_mem _ fun l hl => subalgebra_closed_under_smul_from_base _ _ (ih l ?_))
    exact Finset.mem_range.1 hl
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hl (by dsimp only; rw [h_nat_degree_bound_3.2 _ (by omega), zero_smul])

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization
