import Proofs.valuation_wronskian_implications
import Proofs.derivation_transcendence_extension
import Proofs.valuation_subring_bound
import Proofs.wronskian_determinant_expansion
import Proofs.transcendence_basis_preservation

namespace bounded_height_framework.schneider_transcendence_height.derivation_transcendence_basis_extension

variable {K : Type} [Field K]

theorem product_le_each_factor_in_ordered_group {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ} (g : Fin n → Γ)
    (hg : ∀ j, g j ≤ 1) (j : Fin n) : ∏ j', g j' ≤ g j := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun j' _ => hg j')

theorem inverse_bounded (O : ValuationSubring K) {ι₁ : Type} [Fintype ι₁] {n m : ℕ} {t : ι₁ → ℕ} {level : ℕ}
    (h_snd_eq_zero : 0 < level) (c : ∀ i, Fin (t i) → K) (z : ∀ i, Fin (t i) → Fin m → Fin n → K)
    (wt : ∀ i, Fin (t i) → Fin m → Fin n → ℕ) (q : ∀ i, Fin (t i) → Fin m → K)
    (hc : ∀ i a, O.valuation (c i a) ^ level ≤ ∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j)
    (good_function_structure_probabilistic_independence_bounds : K → Prop) (x₀ : K) (hx₀ : x₀ ≠ 0) (h_independence_bounds_2 : good_function_structure_probabilistic_independence_bounds x₀)
    (height_bound_bilinear : ∀ i a e, ∃ y, good_function_structure_probabilistic_independence_bounds y ∧
      (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤ O.valuation y) :
    ∃ y, good_function_structure_probabilistic_independence_bounds y ∧ y ≠ 0 ∧ ∀ i, (∑ a, c i a * ∏ e, q i a e) ^ level / y ^ m ∈ O := by
  classical
  choose y hy h_place_attained using height_bound_bilinear
  let g : Option (Σ i, Fin (t i) × Fin m) → K := fun r => match r with
    | none => x₀
    | some ⟨i, a, e⟩ => if y i a e = 0 then x₀ else y i a e
  have hg0 : ∀ r, g r ≠ 0 := by
    rintro (_ | ⟨i, a, e⟩)
    · exact hx₀
    · simp only [g]
      split_ifs with h
      exacts [hx₀, h]
  have h_g_dominates : ∀ r, good_function_structure_probabilistic_independence_bounds (g r) := by
    rintro (_ | ⟨i, a, e⟩)
    · exact h_independence_bounds_2
    · simp only [g]
      split_ifs
      exacts [h_independence_bounds_2, hy i a e]
  have h_valuation_bound : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤
      O.valuation (g (some ⟨i, a, e⟩)) := by
    intro i a e
    simp only [g]
    split_ifs with h
    · have := h_place_attained i a e
      rw [h, map_zero] at this
      exact this.trans zero_le
    · exact h_place_attained i a e
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => O.valuation (g r)
  refine ⟨g r, h_g_dominates r, hg0 r, fun i => ?_⟩
  have log_height_bound : ∀ a, O.valuation (c i a * ∏ e, q i a e) ^ level ≤ O.valuation (g r) ^ m := by
    intro a
    calc O.valuation (c i a * ∏ e, q i a e) ^ level
        = O.valuation (c i a) ^ level * ∏ e, O.valuation (q i a e) ^ level := by
          rw [map_mul, map_prod, mul_pow, Finset.prod_pow]
      _ ≤ (∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j) * ∏ e, O.valuation (q i a e) ^ level :=
          mul_le_mul_left (hc i a) _
      _ = ∏ e, ((∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ _e : Fin m, O.valuation (g r) :=
          Finset.prod_le_prod fun e _ => (h_valuation_bound i a e).trans (hr (some ⟨i, a, e⟩))
      _ = O.valuation (g r) ^ m := by simp
  have hpos : 0 < O.valuation (g r) ^ m := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (hg0 r))) m
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_pow, div_le_one₀ hpos]
  rcases isEmpty_or_nonempty (Fin (t i)) with h | h
  · simp [Finset.univ_eq_empty, zero_pow h_snd_eq_zero.ne']
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => O.valuation (c i a * ∏ e, q i a e)
    exact (pow_le_pow_left' (Valuation.map_sum_le _ fun a _ => ha₀ a) level).trans (log_height_bound a₀)

end bounded_height_framework.schneider_transcendence_height.derivation_transcendence_basis_extension

namespace bounded_height_framework.schneider_transcendence_height

open bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties derivation_transcendence_basis_extension

theorem wronskian_bound_implies_valuation_divisibility : frame_evaluation_implication := by
  intro h_val_bound_23 h_eval_eq_15 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ last_component_3 hbase O h_valuation_le_one
  classical
  subst h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, hτ, -, h_tau0_nonneg, homogeneous_poly_deriv_at_zero⟩ := hbase
  have hτ' : ∀ i, ι (τ₀ i) = τ i := fun i => by simpa using hτ i
  choose t c z approximation_step_frobenius_approximation_convergence almost_every hc heq using fun i => last_component_3.2.2 i O h_valuation_le_one
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin P.n => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  have h_int_approx_bound : ∀ a : ℚ, algebraMap ℚ K a ∈ O := fun a => by simpa using h_valuation_le_one (a : k)
  obtain ⟨u', D, h_u_prime_mem, h_dual_deriv_2, j_squared_eq_neg_one, left_kernel_of_one_minus_eps⟩ := h_val_bound_23 ℚ K O ι.toRatAlgHom.fieldRange P.n
    (fun i => ⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩) T h_int_approx_bound (transcendence_basis_preserved_under_ring_hom ι τ₀ h_tau0_nonneg)
  choose u hu using fun i => AlgHom.mem_fieldRange.1 (h_u_prime_mem i)
  have hu' : ∀ i, ι (u i) = u' i := hu
  have hcomp : ∀ a y, D a (ι y) = ι (P.shift_deriv a y) := fun a =>
    derivation_commutes_with_field_hom_on_transcendence_basis ι (D a) (P.shift_deriv a) τ₀ h_tau0_nonneg fun i => by
      rw [show ι (τ₀ i) = ((⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩ : ι.toRatAlgHom.fieldRange) : K) from rfl, h_dual_deriv_2 a i, homogeneous_poly_deriv_at_zero a i]
      split_ifs <;> simp
  set J := wit_jacobian_determinant D u' with def_j_eq
  have h_det_ratio_eq_j : ι (P.determinant_ratio u) = J := by
    rw [def_j_eq, wit_jacobian_determinant, ← Matrix.det_transpose, diophantine_approximation_height_bounds.Pair.determinant_ratio, RingHom.map_det]
    congr 1
    ext i a
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀,
      ← hu', hcomp]
  let D' : Fin P.n → Derivation k K K := fun a => extend_derivation_to_k_derivation (D a)
  obtain ⟨-, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_eval_eq_15 k K P.n
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := homogeneous_form_eval_diophantine_approximation_main_2 m D'
  have delta_identity : ∀ a i, D' a (τ i) = if a = i then 1 else 0 := fun a i => by
    rw [derivation_rational_eq_self, ← hτ' i]
    exact h_dual_deriv_2 a i
  have det_ratio_eq : ∀ w : Fin P.n → K, wit_jacobian_determinant D' w = wit_jacobian_determinant D w := fun w => by
    simp [wit_jacobian_determinant, D', derivation_rational_eq_self]
  have hf : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (wit_jacobian_determinant D (z i a e) / J) := fun i => by
    rw [wronskian_expansion_coefficient D' ev homogeneous_form_eval_diophantine_approximation_main_2 τ delta_identity (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
    simp [det_ratio_eq]
  have h_index_set_def : O.valuation J ≠ 0 := (map_ne_zero _).2 j_squared_eq_neg_one
  have coordinate_satisfies_H : ∀ i a e j, O.valuation (z i a e j) ^ (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := almost_every i a e j
    cases hl : approximation_step_frobenius_approximation_convergence i a e j with
    | none => simp
    | some pair_element =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (valuation_subring_bound_derivation_transcendence_basis_extension Δ O h_valuation_le_one h) _
      · simp [hw]
  have integral_valued_implies_bounded_denominator : ∀ i a e, O.valuation (wit_jacobian_determinant D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_index_set_def)]
    exact (left_kernel_of_one_minus_eps _ fun j => hT i a e j).1
  have h_prod_bound_2 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight) *
      O.valuation (wit_jacobian_determinant D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => coordinate_satisfies_H i a e j) (pow_le_one' (integral_valued_implies_bounded_denominator i a e) _)
  refine ⟨u, ?_⟩
  have l_pos : P.determinant_ratio u ≠ 0 := fun h0 => j_squared_eq_neg_one (by rw [← h_det_ratio_eq_j, h0, map_zero])
  by_cases hunit : ∀ i, O.valuation (u' i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := inverse_bounded O Δ.system_positive_at_index c z (fun i a e j => (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight)
      (fun i a e => wit_jacobian_determinant D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using h_prod_bound_2 i a e⟩
    refine ⟨1, l_pos, one_ne_zero, fun i => ?_, Or.inl ⟨fun i => by rw [hu']; exact hunit i, rfl⟩⟩
    rw [h_det_ratio_eq_j, hf]
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u' i₀ ≠ 0 := fun h0 => j_squared_eq_neg_one (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, h_x0_ne_zero, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u' i₀, hu0, hlt⟩
      · refine ⟨(u' i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let good_function_structure_probabilistic_independence_bounds : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.dominates_at_j O j x ∧ y = x ^ Δ.weight j)
    have height_bound_bilinear : ∀ i a e, ∃ y, good_function_structure_probabilistic_independence_bounds y ∧ (∏ j, O.valuation (z i a e j) ^ (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight) *
        O.valuation (wit_jacobian_determinant D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := almost_every i a e j
        cases hl : approximation_step_frobenius_approximation_convergence i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some pair_element =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight pair_element, ⟨x, hx1, Or.inr ⟨pair_element, hx, rfl⟩⟩, by simpa [hw] using h_prod_bound_2 i a e⟩
          replace hj := lt_of_le_of_ne (valuation_subring_bound_derivation_transcendence_basis_extension Δ O h_valuation_le_one hlj) hj
          refine ⟨z i a e j ^ Δ.weight pair_element, ⟨z i a e j, hj, Or.inr ⟨pair_element, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (approximation_step_frobenius_approximation_convergence i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (integral_valued_implies_bounded_denominator i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact product_le_each_factor_in_ordered_group _ (fun j' => coordinate_satisfies_H i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight pair_element) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (wit_jacobian_determinant D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_index_set_def)]
          exact (left_kernel_of_one_minus_eps _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(wit_jacobian_determinant D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, h_y_property_3, hy0, hy⟩ := inverse_bounded O Δ.system_positive_at_index c z (fun i a e j => (approximation_step_frobenius_approximation_convergence i a e j).elim 0 Δ.weight)
      (fun i a e => wit_jacobian_determinant D (z i a e) / J) hc good_function_structure_probabilistic_independence_bounds (x₀ ^ Δ.level) (pow_ne_zero _ h_x0_ne_zero)
      ⟨x₀, hx₀, Or.inl rfl⟩ height_bound_bilinear
    refine ⟨y, l_pos, hy0, fun i => ?_, Or.inr h_y_property_3⟩
    rw [h_det_ratio_eq_j, hf]
    exact hy i

end bounded_height_framework.schneider_transcendence_height
