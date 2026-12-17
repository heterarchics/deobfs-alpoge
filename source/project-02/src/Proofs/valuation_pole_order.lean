import Proofs.jacobian_chart_compatibility
import Proofs.hahn_series_order_set

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.order_valuation.pole_order_valuation_properties
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.order_valuation.subalgebra_order_set_structure

variable {K : Type} [Field K]

theorem order_k_properties {k : ℕ} {x : K⸨X⸩} (hx : leading_term_at_k k x) :
    x ≠ 0 ∧ x.order = -(k : ℤ) ∧ x.leadingCoeff = 1 := by
  have h1 : x.coeff (-(k : ℤ)) ≠ 0 := by rw [hx.1]; exact one_ne_zero
  have kernel_nonzero : x ≠ 0 := by rintro rfl; simp at h1
  have ho := hahn_series_order_eq_eventual_arithmetic_properties hx.2 h1
  exact ⟨kernel_nonzero, ho, by rw [HahnSeries.leadingCoeff_eq, ho, hx.1]⟩

theorem pole_order_converse {k : ℕ} {x : K⸨X⸩} (ho : x.order = -(k : ℤ))
    (hl : x.leadingCoeff = 1) : leading_term_at_k k x :=
  ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl],
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩

theorem weierstrass_mul {p q : ℕ} {x z : K⸨X⸩} (hx : leading_term_at_k p x) (hz : leading_term_at_k q z) :
    leading_term_at_k (p + q) (x * z) := by
  obtain ⟨hx0, hxo, hxl⟩ := order_k_properties hx
  obtain ⟨norm_nonneg_z, h_cross_block, h_eval_vanishes⟩ := order_k_properties hz
  apply pole_order_converse
  · rw [HahnSeries.order_mul hx0 norm_nonneg_z, hxo, h_cross_block]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, h_eval_vanishes, one_mul]

theorem power_preserves_order_bound {a : ℕ} {y : K⸨X⸩} (hy : leading_term_at_k a y) (i : ℕ) :
    leading_term_at_k (a * i) (y ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, mul_zero]
    apply pole_order_converse
    · simp
    · simp
  | succ i ih =>
    rw [pow_succ, mul_add, mul_one]
    exact weierstrass_mul ih hy

theorem aeval_mv_coeff_expand {a : ℕ} (ha : 0 < a) {y : K⸨X⸩} (hy : leading_term_at_k a y) (P : K[X]) :
    (∀ n < -((a * P.natDegree : ℕ) : ℤ), (aeval y P).coeff n = 0) ∧
      (aeval y P).coeff (-((a * P.natDegree : ℕ) : ℤ)) = P.leadingCoeff := by
  rw [Polynomial.aeval_eq_sum_range]
  simp only [HahnSeries.coeff_sum, Algebra.smul_def, hahn_algebra_map_single_zero,
    HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul]
  constructor
  · intro n hn
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : a * i ≤ a * P.natDegree :=
      Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hle' : ((a * i : ℕ) : ℤ) ≤ ((a * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hle
    rw [(power_preserves_order_bound hy i).2 n (by linarith), mul_zero]
  · rw [Finset.sum_eq_single P.natDegree]
    · rw [(power_preserves_order_bound hy _).1, mul_one]; rfl
    · intro i hi kernel_nonzero
      have hlt : a * i < a * P.natDegree := Nat.mul_lt_mul_of_pos_left
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) kernel_nonzero) ha
      have hlt' : ((a * i : ℕ) : ℤ) < ((a * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hlt
      rw [(power_preserves_order_bound hy i).2 _ (by linarith), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem distinct_order_sum_zero_implies_all_zero {ι : Type} (s : Finset ι)
    (z : ι → K⸨X⸩)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, z i ≠ 0 → z j ≠ 0 → (z i).order = (z j).order → i = j)
    (hsum : ∑ i ∈ s, z i = 0) : ∀ i ∈ s, z i = 0 := by
  by_contra hcon
  push Not at hcon
  have ht : (s.filter (fun i => z i ≠ 0)).Nonempty := by
    obtain ⟨i, hi, hz⟩ := hcon
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hz⟩⟩
  obtain ⟨i₀, hi₀, exists_orthogonal_nilpotent_element⟩ := (s.filter (fun i => z i ≠ 0)).exists_min_image (fun i => (z i).order) ht
  rw [Finset.mem_filter] at hi₀
  have hc := congrArg (fun x : K⸨X⸩ => x.coeff (z i₀).order) hsum
  simp only [HahnSeries.coeff_sum] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · exact (mt HahnSeries.coeff_order_eq_zero.mp hi₀.2) (by simpa using hc)
  · intro j hj hji
    by_cases h_val_cj_eq_cprime : z j = 0
    · simp [h_val_cj_eq_cprime]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      refine lt_of_le_of_ne (exists_orthogonal_nilpotent_element j (Finset.mem_filter.2 ⟨hj, h_val_cj_eq_cprime⟩)) ?_
      intro heq
      exact hji (hinj j hj i₀ hi₀.1 h_val_cj_eq_cprime hi₀.2 heq.symm)
  · intro h
    exact absurd hi₀.1 h

theorem adjoin_finite_rank_equals_valuation {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {M : ℕ} (h_det_norm_lower_bound : ∀ k, k ∉ subalgebra_order_set A → k ≤ M) {a : ℕ} (y : A) (hy : leading_term_at_k a y.1)
    (ha : 0 < a) : Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a := by
  choose! E hE using order_set_has_basis_element A
  have hex : ∀ r : Fin a, ∃ k, k ∈ subalgebra_order_set A ∧ k % a = r := by
    intro r
    refine ⟨r + a * (M + 1), ?_, ?_⟩
    · by_contra hk
      have h1 := h_det_norm_lower_bound _ hk
      have h2 : M + 1 ≤ a * (M + 1) := Nat.le_mul_of_pos_left _ ha
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
  let h : Fin a → ℕ := fun r => Nat.find (hex r)
  have hmem : ∀ r, h r ∈ subalgebra_order_set A := fun r => (Nat.find_spec (hex r)).1
  have infimum_related_value : ∀ r, h r % a = r := fun r => (Nat.find_spec (hex r)).2
  have hle : ∀ (r : Fin a) k, k ∈ subalgebra_order_set A → k % a = r → h r ≤ k :=
    fun r k hk h_ker_finrank_eq => Nat.find_min' (hex r) ⟨hk, h_ker_finrank_eq⟩
  have h_nat_degree_bound_3 : ∀ r, leading_term_at_k (h r) (E (h r)) := fun r => ⟨(hE _ (hmem r)).2.2.1, (hE _ (hmem r)).2.1⟩
  let b : Fin a → A := fun r => ⟨E (h r), (hE _ (hmem r)).1⟩
  set R : Subalgebra K A := Algebra.adjoin K {y} with hR
  have coefficients_realizable_as_mvpolynomials : ∀ p : R, ∃ Q : K[X], ((p : A) : K⸨X⸩) = aeval y.1 Q := by
    intro p
    have hp : (p : A) ∈ (aeval (R := K) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact p.2
    obtain ⟨Q, hQ⟩ := hp
    refine ⟨Q, ?_⟩
    rw [← hQ]
    exact (Polynomial.aeval_algHom_apply A.val y Q).symm
  have hli : LinearIndependent R b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : ∑ r, ((c r : A) : K⸨X⸩) * E (h r) = 0 := by
      have := congrArg (fun v : A => (v : K⸨X⸩)) hc
      simpa [Subalgebra.smul_def] using this
    have horder : ∀ r, ((c r : A) : K⸨X⸩) * E (h r) ≠ 0 →
        ∃ d : ℕ, (((c r : A) : K⸨X⸩) * E (h r)).order = -((a * d + h r : ℕ) : ℤ) := by
      intro r hr
      obtain ⟨Q, hQ⟩ := coefficients_realizable_as_mvpolynomials (c r)
      have hc0 : ((c r : A) : K⸨X⸩) ≠ 0 := left_ne_zero_of_mul hr
      have h_log_height_nonneg_2 : Q ≠ 0 := by rintro rfl; simp [hQ] at hc0
      obtain ⟨ideal_restriction_norm_bound, hlead⟩ := aeval_mv_coeff_expand ha hy Q
      have co_intertwining : ((c r : A) : K⸨X⸩).order = -((a * Q.natDegree : ℕ) : ℤ) := by
        rw [hQ]
        refine hahn_series_order_eq_eventual_arithmetic_properties ideal_restriction_norm_bound ?_
        rw [hlead]; exact Polynomial.leadingCoeff_ne_zero.mpr h_log_height_nonneg_2
      obtain ⟨h_e_eq_zero, order_k_property, -⟩ := order_k_properties (h_nat_degree_bound_3 r)
      refine ⟨Q.natDegree, ?_⟩
      rw [HahnSeries.order_mul hc0 h_e_eq_zero, co_intertwining, order_k_property]
      push_cast; ring
    have house_zero_eq_zero_house_function_and_theta_polynomials := distinct_order_sum_zero_implies_all_zero Finset.univ
      (fun r => ((c r : A) : K⸨X⸩) * E (h r)) (by
        intro r _ r' _ hr hr' heq
        obtain ⟨d, hd⟩ := horder r hr
        obtain ⟨d', hd'⟩ := horder r' hr'
        rw [hd, hd'] at heq
        have heq' : h r + a * d = h r' + a * d' := by
          have : ((a * d + h r : ℕ) : ℤ) = ((a * d' + h r' : ℕ) : ℤ) := by linarith
          have := Int.ofNat.inj this
          omega
        have := congrArg (· % a) heq'
        simp only [Nat.add_mul_mod_self_left, infimum_related_value] at this
        exact Fin.ext this) hc' i (Finset.mem_univ _)
    obtain ⟨h_e_eq_zero, -, -⟩ := order_k_properties (h_nat_degree_bound_3 i)
    have h0 : ((c i : A) : K⸨X⸩) = 0 := (mul_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials).resolve_right h_e_eq_zero
    exact Subtype.ext (Subtype.ext h0)
  have yR : y ∈ R := Algebra.self_mem_adjoin_singleton K y
  have hlead : ∀ N ∈ subalgebra_order_set A, ∃ u ∈ Submodule.span R (Set.range b), leading_term_at_k N (u : K⸨X⸩) := by
    intro N hN
    set r : Fin a := ⟨N % a, Nat.mod_lt _ ha⟩
    have hrN : h r ≤ N := hle r N hN rfl
    have hdvd : a ∣ N - h r := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [infimum_related_value]))
    set m := (N - h r) / a
    have hm : a * m = N - h r := Nat.mul_div_cancel' hdvd
    refine ⟨(⟨y, yR⟩ : R) ^ m • b r, Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩), ?_⟩
    have hmul := weierstrass_mul (power_preserves_order_bound hy m) (h_nat_degree_bound_3 r)
    rw [hm, Nat.sub_add_cancel hrN] at hmul
    simpa [Subalgebra.smul_def] using hmul
  have reduce_polynomial_identity_to_S : ∀ N : ℕ, ∀ v : A, (∀ n : ℤ, n < 1 - (N : ℤ) → (v : K⸨X⸩).coeff n = 0) →
      v ∈ Submodule.span R (Set.range b) := by
    intro N
    induction N with
    | zero =>
      intro v frame_derivative_formula
      have : (v : K⸨X⸩) = 0 := order_set_coeff_vanishing_implies_zero hA v.2 0
        (fun n hn => frame_derivative_formula n (by omega)) (fun i hi _ => frame_derivative_formula _ (by omega))
      rw [show v = 0 from Subtype.ext this]
      exact Submodule.zero_mem _
    | succ N ih =>
      intro v frame_derivative_formula
      by_cases hN : N ∈ subalgebra_order_set A
      · obtain ⟨u, hu, hum⟩ := hlead N hN
        set c := (v : K⸨X⸩).coeff (-(N : ℤ))
        have hw : v - c • u ∈ Submodule.span R (Set.range b) := by
          apply ih
          intro n hn
          have hcoe : ((v - c • u : A) : K⸨X⸩).coeff n =
              (v : K⸨X⸩).coeff n - c * (u : K⸨X⸩).coeff n := by
            simp [Algebra.smul_def, hahn_algebra_map_single_zero, HahnSeries.single_zero_mul_eq_smul]
          rw [hcoe]
          rcases lt_or_eq_of_le (show n ≤ -(N : ℤ) by omega) with hlt | heq
          · rw [frame_derivative_formula n (by push_cast; omega), hum.2 n hlt, mul_zero, sub_zero]
          · rw [heq, hum.1, mul_one, sub_self]
        have := Submodule.add_mem _ hw (Submodule.smul_of_tower_mem _ c hu)
        simpa using this
      · apply ih
        intro n hn
        rcases lt_or_eq_of_le (show n ≤ -(N : ℤ) by omega) with hlt | heq
        · exact frame_derivative_formula n (by push_cast; omega)
        · subst heq
          by_contra kernel_nonzero
          exact hN ⟨v, v.2, hahn_series_order_eq_eventual_arithmetic_properties (fun n hn => frame_derivative_formula n (by push_cast; omega)) kernel_nonzero⟩
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span R (Set.range b) := by
    intro v _
    obtain ⟨N, hN⟩ := order_set_coeff_finite_support hA v.2
    exact reduce_polynomial_identity_to_S (N + 1) v (fun n hn => hN n (by push_cast at hn; omega))
  let basis := Module.Basis.mk hli homogeneous_submodule_as_span
  exact ⟨Module.Finite.of_basis basis, by rw [Module.finrank_eq_card_basis basis, Fintype.card_fin]⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.order_valuation.pole_order_valuation_properties
