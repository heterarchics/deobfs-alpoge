import Proofs.nullstellensatz_alg_closure
import Proofs.homogeneous_nullstellensatz
import Proofs.polynomial_ideal_dimension

namespace abelian_variety_computability

namespace valuations_heights

open MvPolynomial valuation_height_bounds_4.derivation_height_main finite_place_norm_bounds_2

section filtration_data_structure_submodule_filtration_floor_decomposition

variable {k : Type} [Field k] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k} {E : Type} [Field E]
  [Algebra k E]

private theorem satisfies_closed_under_scaling (hρ : aeval_scaling_coefficients ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {y : Fin (r + 1) → E} (hy : nonzero_common_zero_with_extra ρ S y) {u : E} (hu : u ≠ 0) :
    nonzero_common_zero_with_extra ρ S (u • y) := by
  refine ⟨hy.1.smul hρ hu, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := hS p hp
  rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hm, hy.2 p hp, mul_zero]

private def open_set_ideal (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k))
    (E : Type) [Field E] [Algebra k E] (b : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y → y b = 1 → aeval y a = 0}
  add_mem' {a c} ha hc y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha hc
    rw [map_add, ha y hy hyb, hc y hy hyb, add_zero]
  zero_mem' y _ _ := map_zero _
  smul_mem' c a ha y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha
    rw [smul_eq_mul, map_mul, ha y hy hyb, mul_zero]

private theorem vanishing_ideal_mem_iff_vanishing_ideal_transcendence {S : Set (MvPolynomial (Fin (r + 1)) k)} {b : Fin (r + 1)}
    {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ open_set_ideal ρ S E b ↔ ∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y → y b = 1 → aeval y a = 0 :=
  Iff.rfl

private theorem vanishing_ideal_mul_var (hρ : aeval_scaling_coefficients ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {b : Fin (r + 1)} {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (q_in_set : q ∈ open_set_ideal ρ S E b) {y : Fin (r + 1) → E} (hy : nonzero_common_zero_with_extra ρ S y) :
    aeval y (X b * q) = 0 := by
  rw [map_mul, aeval_X]
  by_cases hyb : y b = 0
  · rw [hyb, zero_mul]
  · have h := vanishing_ideal_mem_iff_vanishing_ideal_transcendence.1 q_in_set _ (satisfies_closed_under_scaling hρ hS hy (inv_ne_zero hyb)) (by simp [hyb])
    rw [aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq] at h
    rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero hyb)), mul_zero]

private theorem vanishing_ideal_is_prime_vanishing_ideal_transcendence (hρ : aeval_scaling_coefficients ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : irreducible_factor_property ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y ∧ y b = 1) : (open_set_ideal ρ S E b).IsPrime := by
  have h_witness_65 : ¬ ∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y → aeval y (X b : MvPolynomial (Fin (r + 1)) k) = 0 := by
    obtain ⟨y, hy, hyb⟩ := hb
    exact fun h => by simpa [hyb] using h y hy
  refine ⟨fun h => ?_, fun {a c} hac => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hb
    have := vanishing_ideal_mem_iff_vanishing_ideal_transcendence.1 ((Ideal.eq_top_iff_one _).1 h) y hy hyb
    simp at this
  · obtain ⟨A, hA, hAa⟩ := exists_homogeneous_component_matching_at_coordinate a b a.totalDegree le_rfl
    obtain ⟨C, hC, h_divisibility⟩ := exists_homogeneous_component_matching_at_coordinate c b c.totalDegree le_rfl
    have hAC : A * C ∈ open_set_ideal ρ S E b := vanishing_ideal_mem_iff_vanishing_ideal_transcendence.2 fun y hy hyb => by
      rw [map_mul, hAa E y hyb, h_divisibility E y hyb, ← map_mul]
      exact vanishing_ideal_mem_iff_vanishing_ideal_transcendence.1 hac y hy hyb
    have h1 := hirr.2 (X b) (A * C) 1 _ (isHomogeneous_X k b) (hA.mul hC)
      fun y hy => vanishing_ideal_mul_var hρ hS (hA.mul hC) hAC hy
    refine (hirr.2 A C _ _ hA hC (h1.resolve_left h_witness_65)).imp (fun h => ?_) (fun h => ?_)
    · exact vanishing_ideal_mem_iff_vanishing_ideal_transcendence.2 fun y hy hyb => by rw [← hAa E y hyb]; exact h y hy
    · exact vanishing_ideal_mem_iff_vanishing_ideal_transcendence.2 fun y hy hyb => by rw [← h_divisibility E y hyb]; exact h y hy

private theorem homogeneous_poly_not_in_vanishing_ideal (hρ : aeval_scaling_coefficients ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : irreducible_factor_property ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y ∧ y b = 1) {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (q_in_set : ¬ ∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y → aeval y q = 0) :
    q ∉ open_set_ideal ρ S E b := fun h => by
  rcases hirr.2 (X b) q 1 m (isHomogeneous_X k b) hq fun y hy => vanishing_ideal_mul_var hρ hS hq h hy with h' | h'
  · obtain ⟨y, hy, hyb⟩ := hb
    simpa [hyb] using h' y hy
  · exact q_in_set h'

private theorem aeval_vanishing_ideal_alg_closed [IsAlgClosed E] {S : Set (MvPolynomial (Fin (r + 1)) k)}
    {L : Type} [Field L] [Algebra k L] {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hxb : x b = 1)
    (h_fun_eq : ∀ i, aeval x (ρ i) = 0) (hxS : ∀ p ∈ S, aeval x p = 0) {a : MvPolynomial (Fin (r + 1)) k}
    (ha : a ∈ open_set_ideal ρ S E b) : aeval x a = 0 := by
  refine nullstellensatz_over_alg_closure (E := E) (S ∪ Set.range ρ ∪ {X b - 1}) x ?_ a fun y hy => ?_
  · rintro s ((hs | ⟨i, rfl⟩) | hs)
    · exact hxS s hs
    · exact h_fun_eq i
    · rw [Set.mem_singleton_iff.1 hs]
      simp [hxb]
  · have hyb : y b = 1 := by
      have h := hy (X b - 1) (by simp)
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    refine vanishing_ideal_mem_iff_vanishing_ideal_transcendence.1 ha y ⟨⟨fun h => ?_, fun i => hy _ (by simp)⟩, fun p hp => hy p (by simp [hp])⟩ hyb
    have := congrFun h b
    simp [hyb] at this

private theorem prime_ideal_chain_trdeg_strictly_decreases {N : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) k)} [P₀.IsPrime] [P.IsPrime]
    (h : P₀ < P) :
    Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P) < Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P₀) := by
  by_contra hle
  push_neg at hle
  haveI : Algebra.FiniteType k (MvPolynomial (Fin N) k ⧸ P₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P₀) (Ideal.Quotient.mkₐ_surjective k P₀)
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := k) (S := MvPolynomial (Fin N) k ⧸ P₀))
  exact h.ne (bounded_polynomial_transfer.quotient_trdeg_lemmas.prime_ideal_eq_by_trdeg_squeeze h.le (by rw [← hd]; exact hle) hd.le)

open IntermediateField.algebraAdjoinAdjoin in
private theorem trdeg_adjoin_eq_intermediate_field_adjoin_vanishing_ideal_transcendence {L : Type} [Field L] [Algebra k L] (s : Set L) :
    Algebra.trdeg k (IntermediateField.adjoin k s) = Algebra.trdeg k (Algebra.adjoin k s) := by
  haveI : FaithfulSMul k (Algebra.adjoin k s) :=
    (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k _).injective
  rw [← trdeg_add_eq k (Algebra.adjoin k s) (A := IntermediateField.adjoin k s),
    trdeg_eq_zero (R := Algebra.adjoin k s) (A := IntermediateField.adjoin k s), add_zero]

private theorem cardinal_lt_succ_le {a b : Cardinal} (h : a < b) : a + 1 ≤ b :=
  (Cardinal.add_one_le_succ a).trans (Order.succ_le_of_lt h)

end filtration_data_structure_submodule_filtration_floor_decomposition

variable {k E : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] {r n n' : ℕ}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

theorem trdeg_lower_bound_with_specialization (hρ : aeval_scaling_coefficients ρ) (hirr : irreducible_factor_property ρ ∅ E) {K : Type} [Field K] [Algebra k K]
    {ξ : Fin (r + 1) → K}
    (gauge_condition : ∀ i, aeval ξ (ρ i) = 0)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, nonzero_common_zero ρ y → y b = 1 → aeval y a = 0))
    (xi_in_variety : ∀ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, nonzero_common_zero ρ y → aeval y q = 0))
    (σ : Fin n' → MvPolynomial (Fin (r + 1)) k) (hσ : aeval_scaling_coefficients σ)
    (hW : ∀ S : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S, ∃ m, p.IsHomogeneous m) → irreducible_factor_property ρ S E →
      (∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y → ∀ i, aeval y (σ i) = 0) →
      ∃ S' : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ irreducible_factor_property ρ S' E ∧
        (∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y → nonzero_common_zero_with_extra ρ S' y) ∧
        (∃ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S' y ∧ ¬ nonzero_common_zero_with_extra ρ S y) ∧
        ∃ y : Fin (r + 1) → E, nonzero_common_zero ρ y ∧ ¬ nonzero_common_zero_with_extra ρ S' y)
    (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L) (hxb : x b = 1)
    (h_fun_eq : ∀ i, aeval x (ρ i) = 0) (h_x_decomposition : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K := by
  classical
  set number_field_bounds_and_valuation_estimates : Set (MvPolynomial (Fin (r + 1)) k) := {p | (∃ m, p.IsHomogeneous m) ∧ aeval x p = 0}
  have homogeneous_degree_3 : ∀ p ∈ number_field_bounds_and_valuation_estimates, ∃ m, p.IsHomogeneous m := fun p hp => hp.1
  have h_aeval : ∀ p ∈ number_field_bounds_and_valuation_estimates, aeval x p = 0 := fun p hp => hp.2
  have h_homogeneous_in_set : ∀ q : MvPolynomial (Fin (r + 1)) k, (∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ number_field_bounds_and_valuation_estimates y → aeval y q = 0) →
      aeval x q = 0 := fun q hq =>
    aeval_vanishing_ideal_alg_closed (E := E) (b := b) hxb h_fun_eq h_aeval (vanishing_ideal_mem_iff_vanishing_ideal_transcendence.2 fun y hy _ => hq y hy)
  have hy0 : ∃ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ number_field_bounds_and_valuation_estimates y ∧ y b = 1 := by
    by_contra h
    push_neg at h
    have := aeval_vanishing_ideal_alg_closed (E := E) (ρ := ρ) (S := number_field_bounds_and_valuation_estimates) (a := 1) hxb h_fun_eq h_aeval
      (vanishing_ideal_mem_iff_vanishing_ideal_transcendence.2 fun y hy hyb => absurd hyb (h y hy))
    simp at this
  have h_irreducible_factor_2 : irreducible_factor_property ρ number_field_bounds_and_valuation_estimates E := by
    obtain ⟨y, hy, -⟩ := hy0
    refine ⟨⟨y, hy⟩, fun p q a c hp hq hpq => ?_⟩
    have hx := h_homogeneous_in_set _ hpq
    rw [map_mul] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact Or.inl fun y hy => hy.2 p ⟨⟨a, hp⟩, h⟩
    · exact Or.inr fun y hy => hy.2 q ⟨⟨c, hq⟩, h⟩
  obtain ⟨S', hs_exists, h_s_prop_2, hsub, ⟨parameter_y_at_least_one, hy1, h_y_bound_4⟩, ⟨y2, hy2, h_sq_eq_product⟩⟩ :=
    hW number_field_bounds_and_valuation_estimates homogeneous_degree_3 h_irreducible_factor_2 fun y hy i => hy.2 _ ⟨hσ i, h_x_decomposition i⟩
  obtain ⟨residual_vector, residual_vector_prop, h_residual⟩ := hy0
  have hb' : ∃ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S' y ∧ y b = 1 := ⟨residual_vector, hsub residual_vector residual_vector_prop, h_residual⟩
  have corollary_Q : ∃ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ ∅ y ∧ y b = 1 := ⟨residual_vector, ⟨residual_vector_prop.1, by simp⟩, h_residual⟩
  have analytic_linear_factor_bound : ∀ p ∈ S', aeval x p = 0 := fun p hp => h_homogeneous_in_set p fun y hy => (hsub y hy).2 p hp
  haveI := vanishing_ideal_is_prime_vanishing_ideal_transcendence hρ (S := ∅) (by simp) hirr corollary_Q
  haveI := vanishing_ideal_is_prime_vanishing_ideal_transcendence hρ hs_exists h_s_prop_2 hb'
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] Algebra.adjoin k (Set.range x) :=
    (aeval x).codRestrict _ fun p => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, rfl⟩
  have h_mem_list : ∀ a, a ∈ RingHom.ker f ↔ aeval x a = 0 := fun a => by
    rw [RingHom.mem_ker, ← Subalgebra.coe_eq_zero]
    rfl
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have h0 : open_set_ideal ρ ∅ E b < open_set_ideal ρ S' E b := by
    refine lt_of_le_of_ne (fun a ha => vanishing_ideal_mem_iff_vanishing_ideal_transcendence.2 fun y hy hyb => vanishing_ideal_mem_iff_vanishing_ideal_transcendence.1 ha y ⟨hy.1, by simp⟩ hyb)
      fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ S', aeval y2 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_sq_eq_product ⟨hy2, hc⟩
    obtain ⟨m, hm⟩ := hs_exists p hp
    refine homogeneous_poly_not_in_vanishing_ideal hρ (S := ∅) (by simp) hirr corollary_Q hm (fun boolean_component_weight => hpy (boolean_component_weight y2 ⟨hy2, by simp⟩)) ?_
    rw [h]
    exact vanishing_ideal_mem_iff_vanishing_ideal_transcendence.2 fun y hy _ => hy.2 p hp
  have h1 : open_set_ideal ρ S' E b < RingHom.ker f := by
    refine lt_of_le_of_ne (fun a ha => (h_mem_list a).2 (aeval_vanishing_ideal_alg_closed hxb h_fun_eq analytic_linear_factor_bound ha)) fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ number_field_bounds_and_valuation_estimates, aeval parameter_y_at_least_one p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_y_bound_4 ⟨hy1.1, hc⟩
    obtain ⟨m, hm⟩ := hp.1
    refine homogeneous_poly_not_in_vanishing_ideal hρ hs_exists h_s_prop_2 hb' hm (fun boolean_component_weight => hpy (boolean_component_weight parameter_y_at_least_one hy1)) ?_
    rw [h, h_mem_list]
    exact hp.2
  have tail_in_ball : ξ b ≠ 0 := by
    intro h
    have := (xi_in_variety (X b) 1 (isHomogeneous_X k b)).1 (by simp [h]) residual_vector residual_vector_prop.1
    simp [h_residual] at this
  have existence_of_differentiable_determinant_function : ∀ a, a ∈ open_set_ideal ρ ∅ E b ↔ aeval (fun l => ξ l / ξ b) a = 0 := fun a => by
    rw [vanishing_ideal_mem_iff_vanishing_ideal_transcendence, hξ b tail_in_ball]
    exact ⟨fun h y hy hyb => h y ⟨hy, by simp⟩ hyb, fun h y hy hyb => h y hy.1 hyb⟩
  have hK : Algebra.trdeg k (MvPolynomial (Fin (r + 1)) k ⧸ open_set_ideal ρ ∅ E b) ≤ Algebra.trdeg k K := by
    refine trdeg_le_of_injective (Ideal.Quotient.liftₐ _ (aeval fun l => ξ l / ξ b)
      fun a ha => (existence_of_differentiable_determinant_function a).1 ha) ?_
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, existence_of_differentiable_determinant_function]
    exact hq
  rw [trdeg_adjoin_eq_intermediate_field_adjoin_vanishing_ideal_transcendence, ← (Ideal.quotientKerAlgEquivOfSurjective hf).trdeg_eq, ← one_add_one_eq_two, ← add_assoc]
  exact (add_le_add (cardinal_lt_succ_le (prime_ideal_chain_trdeg_strictly_decreases h1)) le_rfl).trans
    ((cardinal_lt_succ_le (prime_ideal_chain_trdeg_strictly_decreases h0)).trans hK)

end valuations_heights

end abelian_variety_computability
