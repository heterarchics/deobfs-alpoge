module
public import Proofs.integral_point_height_bounds
import Proofs.coprime_pair_cardinality
import Proofs.padic_frobenius_twist

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

private lemma roots_bound_degree {S : Set ℚ} {p : ℚ[X]} (hp : p ≠ 0)
    (h : ∀ x ∈ S, p.eval x = 0) : S.encard ≤ p.natDegree := by
  have hsub : S ⊆ (p.roots.toFinset : Set ℚ) := fun x hx => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
    exact h x hx
  calc S.encard ≤ (p.roots.toFinset : Set ℚ).encard := Set.encard_le_encard hsub
    _ = p.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ p.natDegree := by exact_mod_cast (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem nonzero_eval_exists {S : Set ℚ} {N : ℕ} (hS : (N : ℕ∞) < S.encard)
    {P : MvPolynomial Unit ℚ} (hP : P ≠ 0) (total_coeff_degree : P.totalDegree ≤ N) :
    ∃ x ∈ S, MvPolynomial.eval (fun _ => x) P ≠ 0 := by
  by_contra! h
  set p : ℚ[X] := MvPolynomial.uniqueAlgEquiv ℚ Unit P with hp
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, map_eq_zero_iff _ (MvPolynomial.uniqueAlgEquiv ℚ Unit).injective]
    exact hP
  have h_deriv_degree_le : p.natDegree ≤ N := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hp, MvPolynomial.coeff_uniqueAlgEquiv]
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    simp [Finsupp.support_single _ (show k ≠ 0 by omega)]
    omega
  have hle := roots_bound_degree hp0 fun x hx => by
    rw [hp, Polynomial.eval, MvPolynomial.eval₂_const_uniqueAlgEquiv]
    exact h x hx
  exact absurd (hS.trans_le (hle.trans (by exact_mod_cast h_deriv_degree_le))) (lt_irrefl _)

private lemma coeff_nsmul_sub_X_derivative {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (i : ℕ) :
    (n • φ - X * derivative φ).coeff i = ((n : R) - i) * φ.coeff i := by
  rcases i with _ | i
  · rw [coeff_sub, coeff_smul, coeff_X_mul_zero, nsmul_eq_mul]
    simp
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring

private lemma p_adic_frobenius_twist_reflect_symmetry {R : Type} [CommRing R] (n : ℕ) (φ : R[X]) (x y : R) :
    homogeneous_form_eval_integral_point_heights n (reflect n φ) x y = homogeneous_form_eval_integral_point_heights n φ y x := by
  unfold homogeneous_form_eval_integral_point_heights
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_reflect, revAt_le (by omega : n + 1 - 1 - i ≤ n), show n - (n + 1 - 1 - i) = i by omega,
    show n + 1 - 1 - i = n - i by omega]
  ring

private lemma low_degree_nonzero_coefficient {n : ℕ} (hn : 2 ≤ n) {φ : ℚ[X]}
    (hφ : squarefree_degree_n_or_n_minus_one n φ) : ∃ j < n, φ.coeff j ≠ 0 := by
  by_contra! h
  have he : φ = C (φ.coeff n) * X ^ n := by
    ext j
    rw [coeff_C_mul_X_pow]
    split_ifs with hj
    · rw [hj]
    · rcases lt_or_gt_of_ne hj with hj | hj
      · exact h j hj
      · exact coeff_eq_zero_of_natDegree_lt (by rcases hφ.2 with h2 | h2 <;> omega)
  have hdvd : X * X ∣ φ := by
    rw [he]
    exact Dvd.dvd.mul_left (by rw [← sq]; exact pow_dvd_pow X hn) _
  exact not_isUnit_X (hφ.1 X hdvd)

private lemma fiber_cardinality_bound_integral_point_heights {n : ℕ} (hn : 2 ≤ n) {φ : ℤ[X]} (hφ : squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ)))
    {m a : ℤ} (ha : a ≠ 0) {U : Set (ℤ × ℤ)} (hU : ∀ p ∈ U, homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ p.1 = a) :
    U.encard ≤ n := by
  set alg_hom_map := φ.map (Int.castRingHom ℚ) with h_valuation_ctrl
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have total_coeff_degree : alg_hom_map.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have h_r_bound : (reflect n alg_hom_map).natDegree ≤ n := natDegree_reflect_le.trans (max_le le_rfl total_coeff_degree)
  set R := reflect n alg_hom_map - C ((m : ℚ) / (a : ℚ) ^ n) with hR
  have h_sign_order_bounds : R.natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le h_r_bound (by simp))
  have r_nonneg : R ≠ 0 := by
    intro h0
    obtain ⟨j, hj, hc⟩ := low_degree_nonzero_coefficient hn hφ
    have h1 : (reflect n alg_hom_map).coeff (n - j) = alg_hom_map.coeff j := by
      rw [coeff_reflect, revAt_le (by omega), show n - (n - j) = j by omega]
    have h2 : R.coeff (n - j) = (reflect n alg_hom_map).coeff (n - j) := by
      rw [hR, coeff_sub, coeff_C_of_ne_zero (by omega), sub_zero]
    exact hc (by rw [← h1, ← h2, h0, coeff_zero])
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.2 : ℚ) / a) U := by
    intro p hp q hq hpq
    have h2 : (p.2 : ℚ) = q.2 := by simpa [div_left_inj' haq] using hpq
    exact Prod.ext ((hU p hp).2.trans (hU q hq).2.symm) (by exact_mod_cast h2)
  have bounded_integral_power_and_root : ∀ x ∈ (fun p : ℤ × ℤ => (p.2 : ℚ) / a) '' U, R.eval x = 0 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨boolean_component_weight, hpa⟩ := hU p hp
    have h1 : homogeneous_form_eval_integral_point_heights n alg_hom_map (p.1 : ℚ) (p.2 : ℚ) = m := by
      simpa [boolean_component_weight] using div_cast_to_rat (Int.castRingHom ℚ) n φ p.1 p.2
    have h2 : (a : ℚ) ^ n * (reflect n alg_hom_map).eval ((p.2 : ℚ) / a) = m := by
      rw [← homogeneous_eval_formula h_r_bound _ haq, p_adic_frobenius_twist_reflect_symmetry, ← hpa]
      exact h1
    rw [hR, eval_sub, eval_C, sub_eq_zero, eq_div_iff (pow_ne_zero _ haq)]
    linear_combination h2
  calc U.encard = ((fun p : ℤ × ℤ => (p.2 : ℚ) / a) '' U).encard := hinj.encard_image.symm
    _ ≤ R.natDegree := roots_bound_degree r_nonneg bounded_integral_power_and_root
    _ ≤ n := by exact_mod_cast h_sign_order_bounds

theorem many_coprime_points_imply_nonvanishing {n : ℕ} (hn : 3 ≤ n) {φ : ℤ[X]}
    (hφ : squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ))) {m : ℤ} {T : Set (ℤ × ℤ)}
    (hT : ∀ p ∈ T, homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2) {N : ℕ}
    (hN : ((n * N + 2 * n + 4 : ℕ) : ℕ∞) < T.encard) :
    (N : ℕ∞) < (Prod.fst '' {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
      homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) p.1 p.2 ≠ 0}).encard := by
  set h_extra_48 : ℤ[X] := n • φ - X * derivative φ with h_sum_eq_zero
  set G := {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ homogeneous_form_eval_integral_point_heights (n - 1) h_extra_48 p.1 p.2 ≠ 0} with hG
  by_contra hlt
  rw [not_lt] at hlt
  set alg_hom_map := φ.map (Int.castRingHom ℚ) with h_valuation_ctrl
  have h_q_in_omega_set : alg_hom_map.natDegree ≤ n := by rcases hφ.2 with h | h <;> omega
  have hd : φ.natDegree ≤ n := by
    rwa [h_valuation_ctrl, natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int] at h_q_in_omega_set
  have jac_det_field : {p ∈ T | p.1 = 0}.encard ≤ 2 := by
    calc _ ≤ ({((0 : ℤ), (1 : ℤ)), (0, -1)} : Set (ℤ × ℤ)).encard := by
          apply Set.encard_le_encard
          rintro p ⟨hp, h0⟩
          have hc := (hT p hp).2
          rw [h0, isCoprime_zero_left, Int.isUnit_iff] at hc
          rcases hc with h | h
          · exact Or.inl (Prod.ext h0 h)
          · exact Or.inr (Prod.ext h0 h)
      _ = 2 := Set.encard_pair (by decide)
  have hZ2 : {p ∈ T | p.2 = 0}.encard ≤ 2 := by
    calc _ ≤ ({((1 : ℤ), (0 : ℤ)), (-1, 0)} : Set (ℤ × ℤ)).encard := by
          apply Set.encard_le_encard
          rintro p ⟨hp, h0⟩
          have hc := (hT p hp).2
          rw [h0, isCoprime_zero_right, Int.isUnit_iff] at hc
          rcases hc with h | h
          · exact Or.inl (Prod.ext h h0)
          · exact Or.inr (Prod.ext h h0)
      _ = 2 := Set.encard_pair (by decide)
  set submodule_bound_def := {p ∈ T | p.2 ≠ 0 ∧ homogeneous_form_eval_integral_point_heights (n - 1) h_extra_48 p.1 p.2 = 0} with volume_zero
  have encard_leq_bound : submodule_bound_def.encard ≤ ((2 * n : ℕ) : ℕ∞) := by
    set psi_cast_compat := h_extra_48.map (Int.castRingHom ℚ) with h_ideal_2
    have h_diff_on_ball : psi_cast_compat.natDegree ≤ n - 1 :=
      natDegree_map_le.trans (degree_bound_n_phi_minus_X_derivative hd)
    have psi_zero_eq : psi_cast_compat ≠ 0 := by
      intro h0
      obtain ⟨j, hj, hc⟩ := low_degree_nonzero_coefficient (by omega) hφ
      have h1 := congrArg (fun q => q.coeff j) h0
      simp only [h_ideal_2, h_sum_eq_zero, coeff_map, coeff_nsmul_sub_X_derivative, coeff_zero] at h1
      apply hc
      rw [h_valuation_ctrl, coeff_map]
      simp at h1
      rcases h1 with h | h
      · rw [sub_eq_zero] at h
        exact absurd (by exact_mod_cast h : n = j) (by omega)
      · simp [h]
    by_contra hB
    rw [not_le] at hB
    have hB' : ((2 * (n - 1) + 2 : ℕ) : ℕ∞) < submodule_bound_def.encard := by
      rwa [show 2 * (n - 1) + 2 = 2 * n by omega]
    have key := coprime_pairs_cardinality_bound (fun p hp => (hT p hp.1).2) hB'
    refine absurd (key.trans_le ((roots_bound_degree psi_zero_eq ?_).trans
      (by exact_mod_cast h_diff_on_ball))) (lt_irrefl _)
    rintro _ ⟨_, ⟨p, ⟨⟨-, hp2, h_selector_def⟩, -⟩, rfl⟩, rfl⟩
    have hy : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hp2
    have h1 : homogeneous_form_eval_integral_point_heights (n - 1) psi_cast_compat (p.1 : ℚ) (p.2 : ℚ) = 0 := by
      simpa [h_selector_def] using div_cast_to_rat (Int.castRingHom ℚ) (n - 1) h_extra_48 p.1 p.2
    rw [homogeneous_eval_formula h_diff_on_ball _ hy] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hy)
  have h_dim_bound_4 : G.encard ≤ ((n * N : ℕ) : ℕ∞) := by
    have support_finite : (Prod.fst '' G).Finite := Set.finite_of_encard_le_coe hlt
    set t := support_finite.toFinset with ht
    have htc : t.card ≤ N := by
      rw [support_finite.encard_eq_coe_toFinset_card] at hlt
      exact_mod_cast hlt
    have hsub : G ⊆ ⋃ a ∈ t, {p ∈ G | p.1 = a} := by
      intro p hp
      simp only [Set.mem_iUnion]
      exact ⟨p.1, by rw [ht, Set.Finite.mem_toFinset]; exact ⟨p, hp, rfl⟩, hp, rfl⟩
    calc G.encard ≤ ∑ a ∈ t, {p ∈ G | p.1 = a}.encard :=
          (Set.encard_le_encard hsub).trans (t.set_encard_biUnion_le _)
      _ ≤ ∑ _a ∈ t, (n : ℕ∞) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [ht, Set.Finite.mem_toFinset] at ha
          obtain ⟨q, hq, rfl⟩ := ha
          exact fiber_cardinality_bound_integral_point_heights (by omega) hφ hq.2.1 fun p hp => ⟨(hT p hp.1.1).1, hp.2⟩
      _ = ((t.card * n : ℕ) : ℕ∞) := by simp
      _ ≤ ((n * N : ℕ) : ℕ∞) := by
          rw [mul_comm]
          exact_mod_cast Nat.mul_le_mul_left n htc
  have hcover : T ⊆ {p ∈ T | p.1 = 0} ∪ {p ∈ T | p.2 = 0} ∪ submodule_bound_def ∪ G := by
    intro p hp
    by_cases h2 : p.2 = 0
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h2⟩))
    by_cases h1 : p.1 = 0
    · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
    by_cases boolean_component_weight : homogeneous_form_eval_integral_point_heights (n - 1) h_extra_48 p.1 p.2 = 0
    · exact Or.inl (Or.inr ⟨hp, h2, boolean_component_weight⟩)
    · exact Or.inr ⟨hp, h1, h2, boolean_component_weight⟩
  have h_t_upper_bound : T.encard ≤ ((n * N + 2 * n + 4 : ℕ) : ℕ∞) := by
    calc T.encard ≤ ({p ∈ T | p.1 = 0} ∪ {p ∈ T | p.2 = 0} ∪ submodule_bound_def ∪ G).encard := Set.encard_le_encard hcover
      _ ≤ ({p ∈ T | p.1 = 0} ∪ {p ∈ T | p.2 = 0} ∪ submodule_bound_def).encard + G.encard := Set.encard_union_le _ _
      _ ≤ (({p ∈ T | p.1 = 0} ∪ {p ∈ T | p.2 = 0}).encard + submodule_bound_def.encard) + G.encard := by
          gcongr
          exact Set.encard_union_le _ _
      _ ≤ (({p ∈ T | p.1 = 0}.encard + {p ∈ T | p.2 = 0}.encard) + submodule_bound_def.encard) + G.encard := by
          gcongr
          exact Set.encard_union_le _ _
      _ ≤ ((2 + 2) + ((2 * n : ℕ) : ℕ∞)) + ((n * N : ℕ) : ℕ∞) := by gcongr
      _ = ((n * N + 2 * n + 4 : ℕ) : ℕ∞) := by
          push_cast
          ring
  exact absurd (hN.trans_le h_t_upper_bound) (lt_irrefl _)

end valuation_height_bounds_4.Integral
