module
public import Proofs.wronskian_biweight
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bigraded_wronskian_height
open MvPolynomial

section section_main_3
variable {k : Type} [Field k] {r : ℕ}

private theorem bidegree_weight_decomposition (α : Fin (r + 1) ⊕ Fin (r + 1) →₀ ℕ) :
    Finsupp.weight left_weight_one α + Finsupp.weight right_weight_one α = α.degree := by
  simp only [Finsupp.weight_apply, Finsupp.degree, ← Finsupp.sum_add]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i <;> simp [left_weight_one, right_weight_one]

theorem bigraded_component_property (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    bi_weighted_homogeneous (bi_weighted_component d e p) d e := by
  refine ⟨?_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  intro α hα
  rw [bi_weighted_component, coeff_weightedHomogeneousComponent] at hα
  split_ifs at hα with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hα
  · exact absurd rfl hα

private theorem bigraded_component_coefficient_formula (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (α) :
    (bi_weighted_component d e p).coeff α =
      if Finsupp.weight right_weight_one α = e then (if Finsupp.weight left_weight_one α = d then p.coeff α else 0)
      else 0 := by
  rw [bi_weighted_component, coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]

theorem support_subset_of_bidegree_component (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (bi_weighted_component d e p).support ⊆ p.support := by
  intro α hα
  rw [mem_support_iff, bigraded_component_coefficient_formula] at hα
  rw [mem_support_iff]
  split_ifs at hα <;> simp_all

theorem coeff_eq_on_component_support {d e : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {α}
    (hα : α ∈ (bi_weighted_component d e p).support) : (bi_weighted_component d e p).coeff α = p.coeff α := by
  rw [mem_support_iff, bigraded_component_coefficient_formula] at hα
  rw [bigraded_component_coefficient_formula]
  split_ifs at hα ⊢ <;> simp_all

private theorem sum_bidegree_components_eq_self {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {g : ℕ} (hp : p.totalDegree ≤ g) :
    ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), bi_weighted_component d e p = p := by
  ext α
  simp only [coeff_sum, bigraded_component_coefficient_formula]
  by_cases h : p.coeff α = 0
  · simp [h]
  · have total_coeff_degree : α.degree ≤ g := (le_totalDegree (mem_support_iff.mpr h)).trans hp
    have hw := bidegree_weight_decomposition α
    have h1 : Finsupp.weight left_weight_one α < g + 1 := by omega
    have h2 : Finsupp.weight right_weight_one α < g + 1 := by omega
    simp only [Finset.sum_ite_eq, Finset.mem_range, h1, h2, if_true]

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem aeval_scaled_bidegree_component {q : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hq : bi_weighted_homogeneous q d e) {L : Type} [CommRing L] [Algebra k L] (t s : L) (x y : Fin (r + 1) → L) :
    aeval (Sum.elim (t • x) (s • y)) q = t ^ d * s ^ e * aeval (Sum.elim x y) q := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have h1 : ∑ m, α (Sum.inl m) = d := by
    have := hq.1 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, left_weight_one] using this
  have h2 : ∑ m, α (Sum.inr m) = e := by
    have := hq.2 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, right_weight_one] using this
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, h2]
  ring

theorem aeval_scaled_diagonal_bidegree {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : bi_weighted_homogeneous p d e)
    {L : Type} [Field L] [Algebra k L] (t : L) (x : Fin (r + 1) → L) :
    aeval (t • x) (const_map_witt_vector_valuation_filtration_2 p) = t ^ (d + e) * aeval x (const_map_witt_vector_valuation_filtration_2 p) := by
  rw [diagonal_substitution_aeval_compat, diagonal_substitution_aeval_compat, aeval_scaled_bidegree_component hp, pow_add]

private theorem pderiv_zero_weighted_homogeneous {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (hp : p.IsWeightedHomogeneous left_weight_one 0) (m : Fin (r + 1)) : pderiv (Sum.inl m) p = 0 := by
  ext α
  rw [coeff_pderiv]
  by_cases h : p.coeff (α + Finsupp.single (Sum.inl m) 1) = 0
  · simp [h]
  · exfalso
    have := hp h
    have key : Finsupp.weight left_weight_one (Finsupp.single (Sum.inl m : Fin (r + 1) ⊕ Fin (r + 1)) 1) = 1 := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index, left_weight_one]
    rw [map_add, key] at this
    omega

private theorem euler_relation_bidegree_component {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hp : bi_weighted_homogeneous p d e) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) :
    ∑ m, x m * aeval x (const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) p)) = d * aeval x (const_map_witt_vector_valuation_filtration_2 p) := by
  have h := congrArg (aeval (Sum.elim x x)) hp.1.sum_weight_X_mul_pderiv
  simp only [Fintype.sum_sum_type, left_weight_one, Sum.elim_inl, Sum.elim_inr, one_smul, zero_smul,
    Finset.sum_const_zero, add_zero, map_sum, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] at h
  simpa [diagonal_substitution_aeval_compat] using h

theorem scaling_bigraded_wronskian_height {lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (is_homogeneous_2 : ∀ i, bi_weighted_homogeneous (lam i) d e) {R L : Type} [CommRing R] [Field L] [Algebra k L] [Algebra R L]
    (D : Derivation R L L) (o i : Fin (r + 1)) (t : L) (x : Fin (r + 1) → L) :
    wronskian_evaluation lam o i (t • x) D = t ^ (2 * (d + e)) * wronskian_evaluation lam o i x D := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ j m, pderiv (Sum.inl m) (lam j) = 0 := fun j m => pderiv_zero_weighted_homogeneous (is_homogeneous_2 j).1 m
    simp [wronskian_evaluation, wronskian_pair_term, h0, const_map_witt_vector_valuation_filtration_2]
  · have hP : ∀ j m, aeval (t • x) (const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) (lam j))) =
        t ^ (d - 1 + e) * aeval x (const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) (lam j))) := fun j m =>
      aeval_scaled_diagonal_bidegree ⟨(is_homogeneous_2 j).1.pderiv (by simp [left_weight_one]; omega), (is_homogeneous_2 j).2.pderiv (by simp [right_weight_one])⟩ t x
    have hQ : ∀ j, aeval (t • x) (const_map_witt_vector_valuation_filtration_2 (lam j)) = t ^ (d + e) * aeval x (const_map_witt_vector_valuation_filtration_2 (lam j)) := fun j =>
      aeval_scaled_diagonal_bidegree (is_homogeneous_2 j) t x
    have hD : ∀ m, D ((t • x) m) = t * D (x m) + x m * D t := fun m => by
      rw [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      try ring
    have hsum : ∑ m, aeval x (wronskian_pair_term lam o i m) * x m = 0 := by
      simp only [wronskian_pair_term, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
      have e1 : ∑ m, aeval x (const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) (lam i))) * aeval x (const_map_witt_vector_valuation_filtration_2 (lam o)) * x m =
          (∑ m, x m * aeval x (const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) (lam i)))) * aeval x (const_map_witt_vector_valuation_filtration_2 (lam o)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
      have e2 : ∑ m, aeval x (const_map_witt_vector_valuation_filtration_2 (lam i)) * aeval x (const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) (lam o))) * x m =
          aeval x (const_map_witt_vector_valuation_filtration_2 (lam i)) * ∑ m, x m * aeval x (const_map_witt_vector_valuation_filtration_2 (pderiv (Sum.inl m) (lam o))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [e1, e2, euler_relation_bidegree_component (is_homogeneous_2 i), euler_relation_bidegree_component (is_homogeneous_2 o)]
      ring
    set u := t ^ (d - 1 + e)
    have ht : t ^ (2 * (d + e)) = u * t ^ (d + e) * t := by
      rw [show 2 * (d + e) = (d - 1 + e) + (d + e) + 1 by omega, pow_add, pow_add, pow_one]
    have log_height_bound : ∀ m, aeval (t • x) (wronskian_pair_term lam o i m) * D ((t • x) m) =
        t ^ (2 * (d + e)) * (aeval x (wronskian_pair_term lam o i m) * D (x m)) +
          u * t ^ (d + e) * D t * (aeval x (wronskian_pair_term lam o i m) * x m) := fun m => by
      simp only [wronskian_pair_term, map_sub, map_mul, hP, hQ, hD]
      rw [ht]
      ring
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ m, u * t ^ (d + e) * D t * (aeval x (wronskian_pair_term lam o i m) * x m) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    unfold wronskian_evaluation
    rw [Finset.sum_congr rfl fun m _ => log_height_bound m, Finset.sum_add_distrib, house_zero_eq_zero_house_function_and_theta_polynomials, add_zero, Finset.mul_sum]

end section_main_3

private theorem polynomial_vanishing_on_infinite_field {E : Type} [Field E] [Infinite E] {g : ℕ} (a : ℕ → E)
    (h : ∀ t : E, t ≠ 0 → ∑ d ∈ Finset.range (g + 1), t ^ d * a d = 0) : ∀ d ≤ g, a d = 0 := by
  classical
  intro d hd
  let p : Polynomial E := ∑ d ∈ Finset.range (g + 1), Polynomial.C (a d) * Polynomial.X ^ d
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_univ.diff (Set.finite_singleton (0 : E)))
    intro t ht
    have height_of_finite_family_nonneg : t ≠ 0 := fun h0 => ht.2 h0
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, p, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h t height_of_finite_family_nonneg]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hc := congrArg (fun q : Polynomial E => q.coeff d) hp
  simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simpa [Finset.mem_range, Nat.lt_succ_of_le hd] using hc

theorem bidegree_decomposition_preserves_law (S : number_field_setup) {m n g : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : aeval_scaling_coefficients σ) {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hL : separation_condition_bigraded_wronskian_height S σ law) (total_coeff_degree : ∀ j l, (law j l).totalDegree ≤ g) :
    separation_condition_bigraded_wronskian_height S σ fun (J : Fin n × Fin (g + 1) × Fin (g + 1)) l => bi_weighted_component J.2.1 J.2.2 (law J.1 l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Infinite S.E := Infinite.of_injective (Nat.cast : ℕ → S.E) Nat.cast_injective
  intro P Q x y hP hQ hx hy
  obtain ⟨⟨ring_int_embedding, relative_measure_of_cell_submodule, h0⟩, hs⟩ := hL P Q x y hP hQ hx hy
  have h_frobenius_defect_eq : ∀ j l, ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), bi_weighted_component d e (law j l) = law j l :=
    fun j l => sum_bidegree_components_eq_self (total_coeff_degree j l)
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply h0
    rw [← h_frobenius_defect_eq ring_int_embedding relative_measure_of_cell_submodule, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    simpa using hc (ring_int_embedding, ⟨d, Finset.mem_range.mp hd⟩, ⟨e, Finset.mem_range.mp he⟩) relative_measure_of_cell_submodule
  · rintro ⟨j, d, e⟩ l left_kernel_of_one_minus_eps
    simp only at left_kernel_of_one_minus_eps ⊢
    have hw : (P - Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (law ring_int_embedding l) := hs ring_int_embedding relative_measure_of_cell_submodule h0
    set w : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (law ring_int_embedding l) with h_w_def
    set c : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (bi_weighted_component d e (law j l)) with h_c_def
    have exists_orthogonal_nilpotent_element : ∀ t s : S.E, t ≠ 0 → s ≠ 0 → ∀ a b, w a * aeval (Sum.elim (t • x) (s • y)) (law j b) =
        w b * aeval (Sum.elim (t • x) (s • y)) (law j a) := by
      intro t s ht hs0 a b
      obtain ⟨-, hs'⟩ := hL P Q (t • x) (s • y) hP hQ (hx.smul ht) (hy.smul hs0)
      by_cases hz : ∀ l, aeval (Sum.elim (t • x) (s • y)) (law j l) = 0
      · rw [hz a, hz b, mul_zero, mul_zero]
      · push Not at hz
        obtain ⟨l1, l_ne_one⟩ := hz
        obtain ⟨u, -, hu⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul hw (hs' j l1 l_ne_one)
        have ha := congrFun hu a
        have hb := congrFun hu b
        simp only [Pi.smul_apply, smul_eq_mul] at ha hb
        rw [ha, hb]
        ring
    have exp_nilpotent_intertiner : ∀ t s : S.E, ∀ b, aeval (Sum.elim (t • x) (s • y)) (law j b) =
        ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1),
          s ^ e' * aeval (Sum.elim x y) (bi_weighted_component d' e' (law j b)) := by
      intro t s b
      conv_lhs => rw [← h_frobenius_defect_eq j b]
      simp only [map_sum, aeval_scaled_bidegree_component (bigraded_component_property _ _ _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => by ring
    have h_deg : ∀ a b, w a * c b = w b * c a := by
      intro a b
      let F : ℕ → ℕ → S.E := fun d' e' => w a * aeval (Sum.elim x y) (bi_weighted_component d' e' (law j b)) -
        w b * aeval (Sum.elim x y) (bi_weighted_component d' e' (law j a))
      have hF : ∀ t s : S.E, t ≠ 0 → s ≠ 0 →
          ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 := by
        intro t s ht hs0
        have := exists_orthogonal_nilpotent_element t s ht hs0 a b
        rw [exp_nilpotent_intertiner, exp_nilpotent_intertiner, ← sub_eq_zero] at this
        rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e' _ => by ring
      have hd : ∀ s : S.E, s ≠ 0 → ∀ d' ≤ g, ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 :=
        fun s hs0 => polynomial_vanishing_on_infinite_field _ fun t ht => hF t s ht hs0
      have := polynomial_vanishing_on_infinite_field (fun e' => F d e') (fun s hs0 => hd s hs0 d (by omega)) e (by omega)
      simp only [F, sub_eq_zero] at this
      exact this
    obtain ⟨a0, ha0⟩ : ∃ a0, w a0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw.ne_zero_of_equiv (funext h)
    have hc0 : c a0 ≠ 0 := by
      intro h
      apply left_kernel_of_one_minus_eps
      have := h_deg a0 l
      rw [h, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left ha0
    have h_aeval_eq_submodule : c = (c a0 / w a0) • w := funext fun b => by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := h_deg a0 b
      field_simp
      linear_combination this
    change (P - Q).compatibility_condition_extension_data_boundedness c
    rw [h_aeval_eq_submodule]
    exact hw.smul (div_ne_zero hc0 ha0)

end valuation_height_bounds_4.derivation_height_main.bigraded_wronskian_height
