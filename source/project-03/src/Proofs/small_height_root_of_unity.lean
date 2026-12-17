module
public import Proofs.root_of_unity_height_approx
import Proofs.height_normalization

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Polynomial Height

private lemma mul_height_lt_two_implies_integral {K : Type} [Field K] [NumberField K] {y : K}
    (hy : mulHeight₁ y < 2) : IsIntegral ℤ y := by
  obtain ⟨n, hn, hle, hint⟩ := exists_nat_le_mulHeight₁ y
  have h2 : (n : ℝ) < 2 := hle.trans_lt hy
  have h1 : n = 1 := by
    have : n < 2 := by exact_mod_cast h2
    omega
  simpa [h1] using hint

private lemma product_embeddings_le_mul_height {K : Type} [Field K] [NumberField K] (y : K) :
    ∏ φ : K →+* ℂ, max 1 ‖φ y‖ ≤ mulHeight₁ y := by
  classical
  have heq : ∏ φ : K →+* ℂ, max 1 ‖φ y‖ = ∏ w : InfinitePlace K, max (w y) 1 ^ w.mult := by
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => max 1 ‖φ y‖)]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hw (φ : K →+* ℂ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
        max 1 ‖φ y‖ = max (w y) 1 := by
      rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply, max_comm]
    rw [Finset.prod_congr rfl hw, Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  rw [heq, NumberField.mulHeight₁_eq]
  refine le_mul_of_one_le_right
    (Finset.prod_nonneg fun w _ => pow_nonneg (le_max_of_le_right zero_le_one) _) ?_
  exact one_le_finprod fun v => le_max_right _ _

private lemma minpoly_coeff_bound_height_and_lattice_definitions {K : Type} [Field K] [NumberField K] {y : K}
    (hy : mulHeight₁ y < 2) (hi : IsIntegral ℤ y) (n : ℕ) :
    |(minpoly ℤ y).coeff n| ≤ 2 ^ (Module.finrank ℚ K + 1) := by
  classical
  set q := minpoly ℤ y
  set p : ℂ[X] := q.map (algebraMap ℤ ℂ) with hp
  have h_mem_2 : minpoly ℚ y = q.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  have hpQ : p = (minpoly ℚ y).map (algebraMap ℚ ℂ) := by
    rw [h_mem_2, Polynomial.map_map]
    congr 1
  have h_nat_degree_bound_3 : p.Monic := (minpoly.monic hi).map _
  have total_coeff_degree : p.natDegree ≤ Module.finrank ℚ K := by
    rw [hpQ, natDegree_map]
    exact minpoly.natDegree_le y
  have hnd : p.roots.Nodup := by
    refine nodup_roots ?_
    rw [hpQ]
    exact Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ y)
  have hsub : p.roots.toFinset ⊆ Finset.univ.image fun φ : K →+* ℂ => φ y := by
    intro a ha
    rw [Multiset.mem_toFinset, mem_roots h_nat_degree_bound_3.ne_zero, IsRoot.def, hpQ,
      eval_map_algebraMap] at ha
    have hmem : a ∈ (minpoly ℚ y).rootSet ℂ :=
      mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsSeparable.isIntegral ℚ y), ha⟩
    obtain ⟨φ, rfl⟩ := (Embeddings.range_eval_eq_rootSet_minpoly K ℂ y).symm.subset hmem
    exact Finset.mem_image_of_mem _ (Finset.mem_univ φ)
  have hM : p.mahlerMeasure ≤ mulHeight₁ y := by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, h_nat_degree_bound_3.leadingCoeff, norm_one, one_mul]
    have h_set_eq_singleton : (p.roots.map fun a => max 1 ‖a‖).prod = ∏ a ∈ p.roots.toFinset, max 1 ‖a‖ := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    rw [h_set_eq_singleton]
    refine le_trans ?_ (product_embeddings_le_mul_height y)
    refine le_trans (Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _)) ?_
    rw [Finset.prod_comp (fun a : ℂ => max 1 ‖a‖) (fun φ : K →+* ℂ => φ y)]
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans (le_max_left _ _)) fun b hb => ?_
    refine le_self_pow₀ (le_max_left _ _) ?_
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.card_ne_zero.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hc : ‖p.coeff n‖ ≤ 2 ^ Module.finrank ℚ K * 2 := by
    refine (norm_coeff_le_choose_mul_mahlerMeasure n p).trans ?_
    have hch : ((p.natDegree.choose n : ℕ) : ℝ) ≤ 2 ^ Module.finrank ℚ K := by
      have : p.natDegree.choose n ≤ 2 ^ Module.finrank ℚ K :=
        (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos total_coeff_degree)
      exact_mod_cast this
    exact mul_le_mul hch (hM.trans hy.le) (mahlerMeasure_nonneg p) (by positivity)
  rw [hp, coeff_map, eq_intCast, Complex.norm_intCast] at hc
  have : |((q.coeff n : ℤ) : ℝ)| ≤ ((2 ^ (Module.finrank ℚ K + 1) : ℤ) : ℝ) := by
    push_cast
    rw [pow_succ]
    exact hc
  exact_mod_cast this

private lemma finite_set_bounded_height_elements_height_and_lattice_definitions (K : Type) [Field K] [NumberField K] :
    ∃ T : Finset K,
      T.card ≤ Module.finrank ℚ K *
        (2 ^ (Module.finrank ℚ K + 2) + 1) ^ (Module.finrank ℚ K + 1) ∧
      ∀ y : K, mulHeight₁ y < 2 → y ∈ T := by
  classical
  set d := Module.finrank ℚ K
  set B : ℤ := 2 ^ (d + 1) with hB
  let poly : (Fin (d + 1) → ℤ) → ℤ[X] := fun c => ∑ i, C (c i) * X ^ (i : ℕ)
  let S := Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-B) B
  have coefficients_realizable_as_mvpolynomials (c : Fin (d + 1) → ℤ) : (poly c).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
  refine ⟨S.biUnion fun c => ((poly c).aroots K).toFinset, ?_, ?_⟩
  · have hS : S.card = (2 ^ (d + 2) + 1) ^ (d + 1) := by
      have hI : (Finset.Icc (-B) B).card = 2 ^ (d + 2) + 1 := by
        rw [Int.card_Icc]
        have : B + 1 - -B = ((2 ^ (d + 2) + 1 : ℕ) : ℤ) := by
          rw [hB]
          push_cast
          ring
        rw [this, Int.toNat_natCast]
      simp only [S, Fintype.card_piFinset, hI, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    calc (S.biUnion fun c => ((poly c).aroots K).toFinset).card
        ≤ ∑ c ∈ S, ((poly c).aroots K).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S, d := Finset.sum_le_sum fun c _ =>
          (Multiset.toFinset_card_le _).trans
            ((card_roots' _).trans ((natDegree_map_le).trans (coefficients_realizable_as_mvpolynomials c)))
      _ = d * (2 ^ (d + 2) + 1) ^ (d + 1) := by
          rw [Finset.sum_const, smul_eq_mul, hS, mul_comm]
  · intro y hy
    have hi := mul_height_lt_two_implies_integral hy
    set q := minpoly ℤ y
    have h_mem_2 : minpoly ℚ y = q.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
    have hlt : q.natDegree < d + 1 := by
      rw [Nat.lt_succ_iff, ← (minpoly.monic hi).natDegree_map (algebraMap ℤ ℚ), ← h_mem_2]
      exact minpoly.natDegree_le y
    let c : Fin (d + 1) → ℤ := fun i => q.coeff i
    have imag_lower_bound : c ∈ S := by
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      exact abs_le.mp (minpoly_coeff_bound_height_and_lattice_definitions hy hi i)
    have cq_ne_zero : poly c = q := by
      simp only [poly, c]
      rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i) (d + 1)]
      conv_rhs => rw [as_sum_range' q (d + 1) hlt]
      simp only [C_mul_X_pow_eq_monomial]
    refine Finset.mem_biUnion.mpr ⟨c, imag_lower_bound, ?_⟩
    rw [Multiset.mem_toFinset, cq_ne_zero, mem_aroots]
    exact ⟨minpoly.ne_zero hi, minpoly.aeval ℤ y⟩

private lemma power_equality_implies_root_of_unity {K : Type} [Field K] {x : K} (hx : x ≠ 0) {a b : ℕ}
    (hab : a < b) (h : x ^ a = x ^ b) : ∃ m : ℕ, 0 < m ∧ x ^ m = 1 := by
  refine ⟨b - a, by omega, ?_⟩
  have h2 : x ^ a * x ^ (b - a) = x ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
  exact mul_left_cancel₀ (pow_ne_zero _ hx) h2

theorem small_height_implies_root_of_unity_main : small_height_implies_root_of_unity := by
  intro K _ _ x hx0 hh
  classical
  obtain ⟨T, hTcard, hT⟩ := finite_set_bounded_height_elements_height_and_lattice_definitions K
  set d := Module.finrank ℚ K
  set N : ℕ := (2 ^ (d + 2) + 1) ^ (d + 1) with hN
  have finrank_pos_6 : 0 < d := Module.finrank_pos
  have h_pos_n : 0 < N := by positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast finrank_pos_6
  set L := logHeight₁ x
  have l_pos : 0 ≤ L := zero_le_logHeight₁ x
  have h_j_bound_2 : L * (4 * d * N) < 1 := by
    rw [height_normalization_conjecture_theorem.1 K x, poly_bound_d] at hh
    rw [div_lt_div_iff₀ hdR (by positivity)] at hh
    have hh' : L * (4 * (d : ℝ) ^ 2 * N) < d := by
      simpa [hN] using hh
    refine lt_of_mul_lt_mul_right (?_ : L * (4 * d * N) * d < 1 * d) hdR.le
    calc L * (4 * d * N) * d = L * (4 * (d : ℝ) ^ 2 * N) := by ring
      _ < d := hh'
      _ = 1 * d := by ring
  set J := d * N + 1
  have hmaps : Set.MapsTo (fun j : ℕ => x ^ j) (Finset.Icc 1 J : Set ℕ) (T : Set K) := by
    intro j hj
    have witness_exists : j ≤ d * N + 1 := (Finset.mem_Icc.mp hj).2
    refine hT _ ?_
    have h_j_lt_bound : (j : ℝ) ≤ 2 * d * N := by
      have : j ≤ 2 * d * N := by
        have : 1 ≤ d * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero finrank_pos_6.ne' h_pos_n.ne')
        nlinarith
      exact_mod_cast this
    have nonvanishing_log_representation : logHeight₁ (x ^ j) < Real.log 2 := by
      rw [logHeight₁_pow]
      have h1 : (j : ℝ) * L ≤ 2 * d * N * L := mul_le_mul_of_nonneg_right h_j_lt_bound l_pos
      have h2 : 2 * d * N * L < 1 / 2 := by nlinarith
      have h3 : (1 / 2 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      linarith
    rw [logHeight₁_eq_log_mulHeight₁] at nonvanishing_log_representation
    exact (Real.log_lt_log_iff (mulHeight₁_pos _) two_pos).mp nonvanishing_log_representation
  have hcard : T.card < (Finset.Icc 1 J).card := by
    rw [Nat.card_Icc]
    omega
  obtain ⟨a, -, b, -, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact power_equality_implies_root_of_unity hx0 h heq
  · exact power_equality_implies_root_of_unity hx0 h heq.symm

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
