module
public import Proofs.effective_nullstellensatz_14
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MonomialOrder

variable {σ : Type*}

private def degree_bounded_by_gaussian_theta_transformations {R J : Type*} [CommSemiring R] (d : J → σ →₀ ℕ)
    (r : MvPolynomial σ R) : Prop :=
  ∀ c j, d j ≤ c → r.coeff c = 0

private lemma degree_bounded_by_gaussian_theta_transformations.sub_2 {R J : Type*} [CommRing R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : degree_bounded_by_gaussian_theta_transformations d a) (hb : degree_bounded_by_gaussian_theta_transformations d b) :
    degree_bounded_by_gaussian_theta_transformations d (a - b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma degree_bounded_by_gaussian_theta_transformations.add {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : degree_bounded_by_gaussian_theta_transformations d a) (hb : degree_bounded_by_gaussian_theta_transformations d b) :
    degree_bounded_by_gaussian_theta_transformations d (a + b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma degree_bounded_by_gaussian_theta_transformations.smul {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : degree_bounded_by_gaussian_theta_transformations d a) (c : R) :
    degree_bounded_by_gaussian_theta_transformations d (c • a) := fun e j h => by simp [ha e j h]

private lemma degree_bounded_by_gaussian_theta_transformations.map {R S J : Type*} [CommSemiring R] [CommSemiring S]
    {d : J → σ →₀ ℕ} {a : MvPolynomial σ R} (ha : degree_bounded_by_gaussian_theta_transformations d a) (φ : R →+* S) :
    degree_bounded_by_gaussian_theta_transformations d (MvPolynomial.map φ a) := fun e j h => by simp [coeff_map, ha e j h]

private lemma monomial_degree_bounded_by {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {n : σ →₀ ℕ} (hn : ∀ j, ¬ d j ≤ n) (c : R) : degree_bounded_by_gaussian_theta_transformations d (monomial n c) := by
  classical
  intro e j h
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd h (hn j)

private lemma degree_bounded_by_gaussian_theta_transformations.degree_bounded_by_support_contradiction {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : degree_bounded_by_gaussian_theta_transformations d a) {c : σ →₀ ℕ} (hc : c ∈ a.support) (j : J) :
    ¬ d j ≤ c := fun h => (mem_support_iff.1 hc) (ha c j h)

private lemma monomial_order_division_with_remainder {R J : Type*} [CommRing R] [Fintype J]
    (m : MonomialOrder σ) {g : J → MvPolynomial σ R} (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (f : MvPolynomial σ R) :
    ∃ q : J → MvPolynomial σ R, ∃ r, f = ∑ j, q j * g j + r ∧
      (∀ j, m.degree (g j * q j) ≼[m] m.degree f) ∧
        degree_bounded_by_gaussian_theta_transformations (fun j => m.degree (g j)) r := by
  classical
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hg f
  refine ⟨fun j => q j, r, ?_, hq, fun c j h => ?_⟩
  · rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [smul_eq_mul]
  · by_contra hc
    exact hr c (mem_support_iff.2 hc) j h

private lemma ideal_membership_zero_via_degree_bound {R K J κ : Type*} [CommRing R] [Field K] [Finite J]
    (φ : R →+* K) (m : MonomialOrder σ) (G : κ → MvPolynomial σ R)
    (g : J → MvPolynomial σ R) (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (h_sum_bound_10 : ∀ j, g j ∈ Ideal.span (Set.range G))
    (hR : ∀ v ∈ Ideal.span (Set.range G), degree_bounded_by_gaussian_theta_transformations (fun j => m.degree (g j)) v → v = 0)
    {r : MvPolynomial σ K} (hr : r ∈ Ideal.span (Set.range fun k => map φ (G k)))
    (h_main_bound_3 : degree_bounded_by_gaussian_theta_transformations (fun j => m.degree (g j)) r) : r = 0 := by
  classical
  have := Fintype.ofFinite J
  set d : J → σ →₀ ℕ := fun j => m.degree (g j) with hd
  have log_height_division_bound : ∀ n : σ →₀ ℕ, ∃ s : MvPolynomial σ R,
      monomial n 1 - s ∈ Ideal.span (Set.range G) ∧ degree_bounded_by_gaussian_theta_transformations d s := by
    intro n
    obtain ⟨q, s, hf, -, hs⟩ := monomial_order_division_with_remainder m hg (monomial n (1 : R))
    refine ⟨s, ?_, hs⟩
    rw [hf, add_sub_cancel_right]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_sum_bound_10 j)
  choose s h_sym_in_implies h_rs_bound using log_height_division_bound
  have monomial_for_large_n : ∀ n, (∀ j, ¬ d j ≤ n) → s n = monomial n 1 := by
    intro n hn
    have h0 := hR _ (h_sym_in_implies n) ((monomial_degree_bounded_by hn 1).sub_2 (h_rs_bound n))
    exact (sub_eq_zero.1 h0).symm
  let T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R := (basisMonomials σ R).constr R s
  let π : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
    (basisMonomials σ K).constr K fun n => map φ (s n)
  have hT : ∀ n c, T (monomial n c) = c • s n := by
    intro n c
    have : monomial n c = c • (basisMonomials σ R n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have hπ : ∀ n c, π (monomial n c) = c • map φ (s n) := by
    intro n c
    have : monomial n c = c • (basisMonomials σ K n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have h_finset_property : ∀ v, π (map φ v) = map φ (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [map_monomial, hπ, hT, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have degree_bounded : ∀ v, degree_bounded_by_gaussian_theta_transformations d (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [hT]; exact (h_rs_bound n).smul c
    | add a b ha hb => rw [map_add]; exact ha.add hb
  have sub_mem_span : ∀ v, v - T v ∈ Ideal.span (Set.range G) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c - T (monomial n c) = C c * (monomial n 1 - s n) := by
        rw [hT, mul_sub, C_mul_monomial, mul_one, smul_eq_C_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (h_sym_in_implies n)
    | add a b ha hb =>
      have : a + b - T (a + b) = (a - T a) + (b - T b) := by rw [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ ha hb
  have valuation_subring_integral : ∀ v ∈ Ideal.span (Set.range G), T v = 0 := by
    intro v ratio_le_sum_cross
    refine hR _ ?_ (degree_bounded v)
    have := Ideal.sub_mem _ ratio_le_sum_cross (sub_mem_span v)
    rwa [sub_sub_cancel] at this
  have pi_map_gk_zero : ∀ k a, π (a * map φ (G k)) = 0 := by
    intro k a
    induction a using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c * map φ (G k) = c • map φ (monomial n 1 * G k) := by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      rw [this, map_smul, h_finset_property,
        valuation_subring_integral _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)), map_zero, smul_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  have h_span_annihilated : ∀ x ∈ Ideal.span (Set.range fun k => map φ (G k)), ∀ a, π (a * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact pi_map_gk_zero k
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have h_graded_reduction_3 : π r = r := by
    conv_rhs => rw [r.as_sum]
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hπ, monomial_for_large_n n (h_main_bound_3.degree_bounded_by_support_contradiction hn), map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
  rw [← h_graded_reduction_3, ← one_mul r, h_span_annihilated r hr]

private lemma degree_preserved_under_map_gaussian_theta_transformations {R S : Type*} [CommSemiring R] [CommSemiring S] (m : MonomialOrder σ)
    (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.degree (map φ f) = m.degree f := by
  apply m.toSyn.injective
  apply le_antisymm
  · exact m.degree_le_iff.2 fun c hc => m.le_degree (support_map_subset _ _ hc)
  · exact m.le_degree (by rwa [mem_support_iff, coeff_map])

private lemma leading_coeff_preserved_under_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (m : MonomialOrder σ) (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
  rw [MonomialOrder.leadingCoeff, degree_preserved_under_map_gaussian_theta_transformations m φ hf, coeff_map, MonomialOrder.leadingCoeff]

private lemma gr_bner_basis_existence {F : Type*} [Field F] [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) :
    ∃ (s : Finset (σ →₀ ℕ)) (g : s → MvPolynomial σ F), (∀ j, g j ∈ I) ∧
      (∀ j, m.leadingCoeff (g j) = 1) ∧
      ∀ v ∈ I, v ≠ 0 → ∃ j, m.degree (g j) ≤ m.degree v := by
  classical
  set S : Set (σ →₀ ℕ) := {d | ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d} with hS
  set M : Set (σ →₀ ℕ) := {d | d ∈ S ∧ ∀ e ∈ S, e ≤ d → e = d} with hM
  have hanti : IsAntichain (· ≤ ·) M := fun a ha b hb hab hle => hab (hb.2 a ha.1 hle)
  have hfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  have exists_orthogonal_nilpotent_element : ∀ d ∈ S, ∃ e ∈ M, e ≤ d := by
    intro d hd
    obtain ⟨e, ⟨bilinear_form_action_on_e_j, hed⟩, exists_orthogonal_nilpotent_element⟩ :=
      wellFounded_lt.has_min {e | e ∈ S ∧ e ≤ d} ⟨d, hd, le_rfl⟩
    refine ⟨e, ⟨bilinear_form_action_on_e_j, fun x hx hxe => ?_⟩, hed⟩
    by_contra kernel_nonzero
    exact exists_orthogonal_nilpotent_element x ⟨hx, hxe.trans hed⟩ (lt_of_le_of_ne hxe kernel_nonzero)
  have ratio_le_sum_cross : ∀ d : hfin.toFinset, ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d := fun d =>
    ((hfin.mem_toFinset.1 d.2).1)
  choose v h_v_exists_4 cons_le_sum_pairs h_val_lt_one_9 using ratio_le_sum_cross
  have hlc : ∀ d, m.leadingCoeff (v d) ≠ 0 := fun d => m.leadingCoeff_ne_zero_iff.2 (cons_le_sum_pairs d)
  have total_coeff_degree : ∀ d, m.degree (C (m.leadingCoeff (v d))⁻¹ * v d) = m.degree (v d) := by
    intro d
    rw [m.degree_mul (by simpa using hlc d) (cons_le_sum_pairs d), m.degree_C, zero_add]
  refine ⟨hfin.toFinset, fun d => C (m.leadingCoeff (v d))⁻¹ * v d,
    fun d => I.mul_mem_left _ (h_v_exists_4 d), fun d => ?_, fun w hw hw0 => ?_⟩
  · rw [m.leadingCoeff_mul, MonomialOrder.leadingCoeff, m.degree_C, coeff_zero_C,
      inv_mul_cancel₀ (hlc d)]
  · obtain ⟨e, h_orth_nilp, e_x_times_x_minus_one⟩ := exists_orthogonal_nilpotent_element _ ⟨w, hw, hw0, rfl⟩
    refine ⟨⟨e, hfin.mem_toFinset.2 h_orth_nilp⟩, ?_⟩
    rw [total_coeff_degree, h_val_lt_one_9]
    exact e_x_times_x_minus_one

private lemma rational_denominator_scaling {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (((D / q.den : ℕ) : ℤ) : ℚ) * q.num = D * q := by
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Int.cast_natCast, Nat.cast_div h hq]
  nth_rewrite 3 [← Rat.num_div_den q]
  field_simp

private lemma clear_rational_denominators {J κ : Type*} [Finite J] [Finite κ]
    (b : J → κ → MvPolynomial σ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : J → κ → MvPolynomial σ ℤ,
      ∀ j k, map (Int.castRingHom ℚ) (B j k) = C (D : ℚ) * b j k := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite κ
  set s : Finset ℚ := Finset.univ.biUnion fun j => Finset.univ.biUnion fun k =>
    (b j k).support.image (b j k).coeff with hs
  refine ⟨∏ q ∈ s, q.den, Finset.prod_pos fun q _ => q.den_pos, fun j k =>
    ∑ n ∈ (b j k).support, monomial n
      ((((∏ q ∈ s, q.den) / ((b j k).coeff n).den : ℕ) : ℤ) * ((b j k).coeff n).num),
    fun j k => ?_⟩
  conv_rhs => rw [(b j k).as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, Int.cast_mul]
  congr 1
  apply rational_denominator_scaling
  apply Finset.dvd_prod_of_mem
  simp only [hs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨j, k, n, hn, rfl⟩

private lemma map_totalDegree_le_number_field_main_result {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial σ R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private lemma bounded_degree_bezout_over_int [LinearOrder σ] [WellFoundedGT σ] [Finite σ] {κ : Type*}
    [Fintype κ] (G : κ → MvPolynomial σ ℤ) : ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial σ K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial σ K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i) := by
  classical
  set m : MonomialOrder σ := MonomialOrder.degLex
  set degree_bound_transfer : κ → MvPolynomial σ ℚ := fun k => map (Int.castRingHom ℚ) (G k) with canonical_in_open
  obtain ⟨s, g, h_sum_bound_10, hg1, h_g_dominates⟩ := gr_bner_basis_existence m (Ideal.span (Set.range degree_bound_transfer))
  have hb : ∀ j, ∃ b : κ → MvPolynomial σ ℚ, ∑ k, b k * degree_bound_transfer k = g j := fun j =>
    Ideal.mem_span_range_iff_exists_fun.1 (h_sum_bound_10 j)
  choose b hb using hb
  obtain ⟨D, hD, B, hB⟩ := clear_rational_denominators b
  set R := Localization.Away (D : ℤ)
  have h_diff_on_aeval : IsUnit ((Int.castRingHom ℚ) (D : ℤ)) := by
    simpa using (Nat.cast_ne_zero.2 hD.ne' : (D : ℚ) ≠ 0)
  set ψ : R →+* ℚ := IsLocalization.Away.lift (D : ℤ) h_diff_on_aeval with hψ
  have h_compact_support_2 : ψ.comp (algebraMap ℤ R) = Int.castRingHom ℚ := RingHom.ext_int _ _
  have h_injective_21 : Function.Injective ψ := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (D : ℤ))]
    intro x y
    have hinj : Function.Injective (algebraMap ℤ R) :=
      IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors
        (show (D : ℤ) ≠ 0 by exact_mod_cast hD.ne'))
    rw [hinj.eq_iff, hψ, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    simp
  set u : R := IsLocalization.Away.invSelf (D : ℤ)
  have h_period_pair_eq_2 : ψ u * D = 1 := by
    have := congrArg ψ (IsLocalization.Away.mul_invSelf (S := R) (D : ℤ))
    rw [map_mul, map_one, hψ, IsLocalization.Away.lift_eq] at this
    simpa [mul_comm] using this
  set h_block_diag_support : s → κ → MvPolynomial σ R := fun j k => C u * map (algebraMap ℤ R) (B j k) with h_ceil_bound_3
  set algebraic_group_decomposition : κ → MvPolynomial σ R := fun k => map (algebraMap ℤ R) (G k) with all_evals_vanish_4
  set seq_E6_toM : s → MvPolynomial σ R := fun j => ∑ k, h_block_diag_support j k * algebraic_group_decomposition k with h_g_le_n_2
  have h_sum_bound_3 : ∀ j k, map ψ (h_block_diag_support j k) = b j k := by
    intro j k
    rw [h_ceil_bound_3, map_mul, map_C, map_map, h_compact_support_2, hB, ← mul_assoc, ← C_mul, h_period_pair_eq_2, C_1, one_mul]
  have map_degree : ∀ k, map ψ (algebraic_group_decomposition k) = degree_bound_transfer k := fun k => by rw [all_evals_vanish_4, canonical_in_open, map_map, h_compact_support_2]
  have map_seq_eq_g : ∀ j, map ψ (seq_E6_toM j) = g j := by
    intro j
    rw [h_g_le_n_2, ← hb j, map_sum]
    simp only [map_mul, h_sum_bound_3, map_degree]
  have h_log_le : ∀ j, ψ (m.leadingCoeff (seq_E6_toM j)) = 1 := by
    intro j
    have kernel_nonzero : seq_E6_toM j ≠ 0 := by
      intro hz
      have := hg1 j
      rw [← map_seq_eq_g j, hz, map_zero, m.leadingCoeff_zero] at this
      exact zero_ne_one this
    have h0 : ψ (m.leadingCoeff (seq_E6_toM j)) ≠ 0 := by
      rw [← map_zero ψ]
      exact fun h => (m.leadingCoeff_ne_zero_iff.2 kernel_nonzero) (h_injective_21 h)
    have h := hg1 j
    rw [← map_seq_eq_g j, leading_coeff_preserved_under_map m ψ h0] at h
    exact h
  have degree_bound_5 : ∀ j, m.degree (g j) = m.degree (seq_E6_toM j) := fun j => by
    rw [← map_seq_eq_g j, degree_preserved_under_map_gaussian_theta_transformations m ψ (by rw [h_log_le j]; exact one_ne_zero)]
  have leading_coeff : ∀ j, m.leadingCoeff (seq_E6_toM j) = 1 := fun j => h_injective_21 (by rw [h_log_le j, map_one])
  have hR : ∀ v ∈ Ideal.span (Set.range algebraic_group_decomposition), degree_bounded_by_gaussian_theta_transformations (fun j => m.degree (seq_E6_toM j)) v → v = 0 := by
    intro v ratio_le_sum_cross h_main_bound_3
    have h_zmod2 : map ψ v ∈ Ideal.span (Set.range degree_bound_transfer) := by
      have hle : Ideal.span (Set.range algebraic_group_decomposition) ≤
          (Ideal.span (Set.range degree_bound_transfer)).comap (MvPolynomial.map ψ) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_comap]
        rw [map_degree]
        exact Ideal.subset_span ⟨k, rfl⟩
      exact hle ratio_le_sum_cross
    by_contra cons_le_sum_pairs
    have h_map_ne_zero_8 : map ψ v ≠ 0 := fun h => cons_le_sum_pairs (map_injective ψ h_injective_21 (by rw [h, map_zero]))
    obtain ⟨j, hj⟩ := h_g_dominates _ h_zmod2 h_map_ne_zero_8
    have h_map_degree := h_main_bound_3.map ψ (m.degree (map ψ v)) j
      (show m.degree (seq_E6_toM j) ≤ _ by rw [← degree_bound_5]; exact hj)
    exact (m.degree_mem_support_iff _).2 h_map_ne_zero_8 |> mem_support_iff.1 <| h_map_degree
  refine ⟨Finset.univ.sup fun transition_jacobian_identity : s × κ => (h_block_diag_support transition_jacobian_identity.1 transition_jacobian_identity.2).totalDegree, D,
    fun p _ hp K _ _ f hf => ?_⟩
  have prod_ne_zero_3 : IsUnit ((Int.castRingHom K) (D : ℤ)) := by
    rw [eq_intCast, Int.cast_natCast, isUnit_iff_ne_zero]
    intro h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd hD h0) (not_le.2 hp)
  set φ : R →+* K := IsLocalization.Away.lift (D : ℤ) prod_ne_zero_3 with hφ
  have hφc : φ.comp (algebraMap ℤ R) = Int.castRingHom K := RingHom.ext_int _ _
  have h_map_decomposition_2 : ∀ k, map φ (algebraic_group_decomposition k) = map (Int.castRingHom K) (G k) := fun k => by
    rw [all_evals_vanish_4, map_map, hφc]
  have h_leading_coeff_one : ∀ j, φ (m.leadingCoeff (seq_E6_toM j)) = 1 := fun j => by rw [leading_coeff, map_one]
  have degree_map_preserved : ∀ j, m.degree (map φ (seq_E6_toM j)) = m.degree (seq_E6_toM j) := fun j =>
    degree_preserved_under_map_gaussian_theta_transformations m φ (by rw [h_leading_coeff_one]; exact one_ne_zero)
  have leading_coeff_one : ∀ j, m.leadingCoeff (map φ (seq_E6_toM j)) = 1 := fun j => by
    rw [leading_coeff_preserved_under_map m φ (by rw [h_leading_coeff_one]; exact one_ne_zero), h_leading_coeff_one]
  obtain ⟨q, r, q_r_existence, hq_bound, h_qr_exists⟩ :=
    monomial_order_division_with_remainder m (g := fun j => map φ (seq_E6_toM j))
      (fun j => by rw [leading_coeff_one]; exact isUnit_one) f
  have hIK : Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) =
      Ideal.span (Set.range fun k => map φ (algebraic_group_decomposition k)) := by
    simp only [h_map_decomposition_2]
  have h_le_add : ∀ j, map φ (seq_E6_toM j) = ∑ k, map φ (h_block_diag_support j k) * map (Int.castRingHom K) (G k) := by
    intro j
    rw [h_g_le_n_2, map_sum]
    simp only [map_mul, h_map_decomposition_2]
  have h_forall_j_3 : ∀ j,
      map φ (seq_E6_toM j) ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) := by
    intro j
    rw [h_le_add]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hr0 : r = 0 := by
    apply ideal_membership_zero_via_degree_bound φ m algebraic_group_decomposition seq_E6_toM (fun j => by rw [leading_coeff]; exact isUnit_one)
      (fun j => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
      hR
    · rw [← hIK]
      have hr : r = f - ∑ j, q j * map φ (seq_E6_toM j) := by rw [q_r_existence]; ring
      rw [hr]
      exact Ideal.sub_mem _ hf (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_forall_j_3 j))
    · intro c j h
      exact h_qr_exists c j (show m.degree (map φ (seq_E6_toM j)) ≤ c by rw [degree_map_preserved]; exact h)
  refine ⟨fun k => ∑ j, q j * map φ (h_block_diag_support j k), fun k => ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · by_cases zero_character_bounded_denominator : q j = 0
      · simp [zero_character_bounded_denominator]
      have hg0 : map φ (seq_E6_toM j) ≠ 0 := by
        intro h0
        have := leading_coeff_one j
        rw [h0, m.leadingCoeff_zero] at this
        exact zero_ne_one this
      have h1 := degLex_totalDegree_monotone (hq_bound j)
      rw [totalDegree_mul_of_isDomain hg0 zero_character_bounded_denominator] at h1
      omega
    · exact (map_totalDegree_le_number_field_main_result φ _).trans
        (Finset.le_sup (f := fun transition_jacobian_identity : s × κ => (h_block_diag_support transition_jacobian_identity.1 transition_jacobian_identity.2).totalDegree) (Finset.mem_univ (j, k)))
  · rw [q_r_existence, hr0, add_zero]
    simp only [Finset.sum_mul, h_le_add, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

public theorem effective_bounded_degree_nullstellensatz_gaussian_theta_transformations_2 : effective_bounded_degree_nullstellensatz_gaussian_theta_transformations_3 := by
  intro ι κ _ _ G
  obtain ⟨_, _⟩ := exists_wellFoundedGT ι
  exact bounded_degree_bezout_over_int G

end bounded_height_framework_2.gaussian_theta_transformations
