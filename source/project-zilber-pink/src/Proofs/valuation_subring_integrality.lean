import Proofs.valuation_subring_finiteness
import Proofs.unit_coeff_valuation_poly
import Proofs.integral_closure_valuation_descent

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.cell_lifting_data.T
open MvPolynomial

theorem rational_matrix_integer_scaling_2 {F L : Type*} [Field F] [Field L] [Algebra F L] (R' : Subring F) {P : Polynomial F} (hP : P.Monic) {b : L}
    (h0 : Polynomial.aeval b P = 0) (c : F) (h : ∀ i < P.natDegree, P.coeff i * c ^ (P.natDegree - i) ∈ R') :
    IsIntegral R' (c • b) := by
  obtain ⟨Q, e, -, hQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap R' F) (p := P.scaleRoots c)
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun i => by
      rw [Polynomial.coeff_scaleRoots]
      rcases lt_trichotomy i P.natDegree with l | rfl | l
      · exact ⟨⟨_, h i l⟩, rfl⟩
      · exact ⟨1, by simp [hP.coeff_natDegree]⟩
      · exact ⟨0, by simp [Polynomial.coeff_eq_zero_of_natDegree_lt l]⟩) ((Polynomial.monic_scaleRoots_iff c).mpr hP)
  refine ⟨Q, hQ, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, e, Algebra.smul_def]
  exact Polynomial.scaleRoots_aeval_eq_zero h0

theorem power_scaling_preserves_integrality {F L : Type*} [Field F] [Field L] [Algebra F L] {R R' : Subring F} {s : F} (hs : s ∈ R')
    (h : ∀ a ∈ R, ∃ j : ℕ, s ^ j * a ∈ R') {b : L} (hb : IsIntegral R b) : ∃ j : ℕ, IsIntegral R' (s ^ j • b) := by
  obtain ⟨P, hP, h0⟩ := hb
  choose j hj using fun i => h _ (P.coeff i).2
  refine ⟨∑ i ∈ Finset.range P.natDegree, j i, rational_matrix_integer_scaling_2 R' (hP.map (algebraMap R F))
    ((Polynomial.aeval_map_algebraMap F b P).trans h0) _ fun i hi => ?_⟩
  rw [hP.natDegree_map] at hi ⊢
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' ((Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)).trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hi)))
  rw [← pow_mul, hd, pow_add, Polynomial.coeff_map, mul_comm, mul_assoc]
  exact mul_mem (pow_mem hs d) (hj i)

variable {k σ : Type*} [Field k] (V : ValuationSubring k) (F : Type*) [Field F] [Algebra (MvPolynomial σ k) F]
  [IsFractionRing (MvPolynomial σ k) F] [Algebra k F] [IsScalarTower k (MvPolynomial σ k) F]
local notation "ι" => algebraMap (MvPolynomial σ k) F
noncomputable def chart_data_nonempty (i : σ) : Subring F := (exists_valuation σ V F).toSubring ⊓
  ((total_degree_valuation k σ).extendToLocalization (nonzero_divisors_in_support_complement_of_valuation k σ) F).valuationSubring.toSubring ⊓
    Subring.closure (insert (ι (X i))⁻¹ (Set.range ι))
variable {V F}

theorem membership_in_valuation_subring {i : σ} {f : F} : f ∈ chart_data_nonempty V F i ↔ ∃ (N : ℕ) (q : MvPolynomial σ k), coeffs_in_valuation_ring V q ∧ q.totalDegree ≤ N ∧
    f = ι q / ι (X i ^ N) := by
  have x0 : ∀ N : ℕ, ι (X i ^ N) ≠ 0 := fun N => by simp
  have pr : ∀ N : ℕ, unit_coefficient_in_valuation_ring V (X i ^ N : MvPolynomial σ k) := fun N => X_pow_eq_monomial (R := k) ▸ monomial_is_integral_valuation_galois_descent _
  have dg : ∀ (N : ℕ) q, (total_degree_valuation k σ).extendToLocalization (nonzero_divisors_in_support_complement_of_valuation k σ) F (ι q / ι (X i ^ N)) ≤ 1 ↔ q.totalDegree ≤ N := fun N q => by
    by_cases h : q = 0
    · simp [h]
    rw [map_div₀, Valuation.extendToLocalization_apply_map_apply, Valuation.extendToLocalization_apply_map_apply, total_degree_valuation_nonzero h,
      total_degree_valuation_nonzero (pr N).spectrum_ncard, totalDegree_X_pow, div_le_one (by positivity), pow_le_pow_iff_right₀ one_lt_two]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨N, q, e⟩ : ∃ (N : ℕ) (q : MvPolynomial σ k), f * ι (X i ^ N) = ι q := by
      clear h1 h2
      induction h3 using Subring.closure_induction with
      | mem x hx =>
        obtain rfl | ⟨q, rfl⟩ := hx
        exacts [⟨1, 1, by simp⟩, ⟨0, q, by simp⟩]
      | zero => exact ⟨0, 0, by simp⟩
      | one => exact ⟨0, 1, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨N, q, e⟩ := hx
        obtain ⟨N', q', e'⟩ := hy
        exact ⟨N + N', q * X i ^ N' + q' * X i ^ N, by rw [map_add, map_mul, map_mul, ← e, ← e', pow_add, map_mul]; ring⟩
      | neg x _ hx => exact hx.imp fun N ⟨q, e⟩ => ⟨-q, by rw [map_neg, ← e, neg_mul]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨N, q, e⟩ := hx
        obtain ⟨N', q', e'⟩ := hy
        exact ⟨N + N', q * q', by rw [map_mul, ← e, ← e', pow_add, map_mul]; ring⟩
    have e' := eq_div_of_mul_eq (x0 N) e
    exact ⟨N, q, mem_integral_closure_iff_integral.mp (e ▸ mul_mem h1 (mem_integral_closure_iff_integral.mpr (pr N).1)), (dg N q).mp (e' ▸ h2), e'⟩
  · rintro ⟨N, q, h1, h2, rfl⟩
    refine ⟨⟨quotient_of_integral_over_integral h1 (pr N), (dg N q).mpr h2⟩, ?_⟩
    rw [div_eq_mul_inv, map_pow, ← inv_pow]
    exact mul_mem (Subring.subset_closure (.inr ⟨q, rfl⟩)) (pow_mem (Subring.subset_closure (.inl rfl)) N)

theorem integral_closure_in_ring_V (i : σ) : IsIntegrallyClosedIn (chart_data_nonempty V F i) F := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun f hf => ⟨⟨integral_element_in_valuation_subring_valuation_galois_descent hf _ fun a => a.2.1.1, integral_element_in_valuation_subring_valuation_galois_descent hf _ fun a => a.2.1.2⟩, ?_⟩
  obtain ⟨j, P, hP, h0⟩ := power_scaling_preserves_integrality (R' := (ι).range) (s := ι (X i)) ⟨_, rfl⟩ (fun a ha => by
    obtain ⟨N, q, -, -, rfl⟩ := membership_in_valuation_subring.mp ha
    exact ⟨N, q, by rw [map_pow, mul_div_cancel₀ _ (by simp)]⟩) hf
  obtain ⟨Q, rfl, -, hQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective _ (ι).rangeRestrict_surjective P) hP
  obtain ⟨q, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := MvPolynomial σ k) (K := F)
    ⟨Q, hQ, by rwa [Polynomial.eval₂_map] at h0⟩
  rw [← inv_smul_smul₀ (pow_ne_zero j (by simp : ι (X i) ≠ 0)) f, ← e, ← inv_pow]
  exact mul_mem (pow_mem (Subring.subset_closure (.inl rfl)) j) (Subring.subset_closure (.inr ⟨q, rfl⟩))

theorem fraction_ring_of_V (i : σ) : IsFractionRing (chart_data_nonempty V F i) F := by
  refine .of_field _ _ fun f => ?_
  obtain ⟨c, c0, a, b, ha, hb, e⟩ := exists_smul_mem_integral_closure (σ := σ) (V := V) f
  obtain ⟨d, formal_derivative_lift, d0, hd⟩ := exists_poly_val_eq_rank_and_deriv_condition V V.toSubring (fun _ h => h) (fun _ : Unit => c) fun _ => ⟨c⁻¹, inv_ne_zero c0, by simp [c0]⟩
  refine ⟨⟨_, membership_in_valuation_subring.mpr ⟨a.totalDegree + b.totalDegree, d • a, ha.smul formal_derivative_lift, (totalDegree_smul_le ..).trans le_self_add, rfl⟩⟩,
    ⟨_, membership_in_valuation_subring.mpr ⟨a.totalDegree + b.totalDegree, (d * c) • b, hb.1.smul (hd ()), (totalDegree_smul_le ..).trans le_add_self, rfl⟩⟩, ?_⟩
  show f = _ / _ / (_ / _)
  rw [div_div_div_cancel_right₀ (by simp), algebra_map_smul, algebra_map_smul, ← e, eq_div_iff (smul_ne_zero (mul_ne_zero d0 c0) (by simpa using hb.spectrum_ncard)),
    mul_smul_comm, smul_mul_assoc, mul_smul]

theorem cross_index_approximation_bound [Finite σ] {i i' : σ} (ne : i ≠ i') (j : ℕ) : ∃ W : Submodule k F, W.FG ∧ ∀ η ∈ V, ∀ a ∈ chart_data_nonempty V F i, ∀ a' ∈ chart_data_nonempty V F i',
    ∀ o ∈ (exists_valuation σ V F).toSubring, (ι (X i) / ι (X i')) ^ j * a - a' = η • o →
      ∃ w ∈ W, ∃ o' ∈ (exists_valuation σ V F).toSubring, a - w = η • o' := by
  classical
  refine ⟨(restrictTotalDegree σ k j).map ((LinearMap.mulRight k (ι (X i ^ j))⁻¹).comp (IsScalarTower.toAlgHom k _ F).toLinearMap),
    (Module.Finite.iff_fg.mp inferInstance).map _, fun η _ a ha a' ha' o ho e => ?_⟩
  obtain ⟨N, q, h1, h2, rfl⟩ := membership_in_valuation_subring.mp ha
  obtain ⟨N', q', h_coeff_eq_15, -, rfl⟩ := membership_in_valuation_subring.mp ha'
  have pr : ∀ (l : σ) (N : ℕ), unit_coefficient_in_valuation_ring V (X l ^ N : MvPolynomial σ k) := fun l N => X_pow_eq_monomial (R := k) ▸ monomial_is_integral_valuation_galois_descent _
  have x0 : ∀ l, ι (X l) ≠ 0 := fun l => by simp
  set r := X i' ^ N' * (X i ^ j * q) - X i ^ N * (X i' ^ j * q') with scaled_lambda
  have e2 : ι r = η • (o * ι (X i ^ N * X i' ^ (j + N'))) := by
    rw [← smul_mul_assoc, ← e, scaled_lambda]
    simp only [map_sub, map_mul, map_pow]
    have := x0 i
    have := x0 i'
    rw [div_pow, pow_add]
    field_simp
  obtain ⟨r', hr', g_inverse_lipschitz⟩ : ∃ r', coeffs_in_valuation_ring V r' ∧ r = η • r' := by
    by_cases eta_pos : η = 0
    · exact ⟨0, fun _ => zero_mem _, IsFractionRing.injective _ F (by simp [e2, eta_pos])⟩
    · refine ⟨η⁻¹ • r, mem_integral_closure_iff_integral (F := F).mp ?_, (smul_inv_smul₀ eta_pos r).symm⟩
      rw [algebra_map_smul, e2, inv_smul_smul₀ eta_pos]
      exact mul_mem ho (mem_integral_closure_iff_integral.mpr ((pr i N).mul (pr i' _)).1)
  set u := X i ^ j * q with exists_derivative_operator
  have good_dim := u.divMonomial_add_modMonomial (Finsupp.single i N)
  have product_height : u.modMonomial (Finsupp.single i N) = η • (r'.divMonomial (Finsupp.single i' N')).modMonomial (Finsupp.single i N) := by
    ext d
    by_cases h : Finsupp.single i N ≤ d
    · simp [coeff_modMonomial_of_le _ h]
    rw [coeff_smul, coeff_modMonomial_of_not_le _ h, coeff_modMonomial_of_not_le _ h, coeff_divMonomial, ← coeff_smul, ← g_inverse_lipschitz, scaled_lambda,
      coeff_sub, X_pow_eq_monomial, coeff_monomial_mul, one_mul, X_pow_eq_monomial (n := i), coeff_monomial_mul', if_neg, sub_zero]
    simpa [Finsupp.single_le_iff, ne] using h
  refine ⟨_, ⟨u.divMonomial (Finsupp.single i N), (mem_restrictTotalDegree ..).mpr (Finset.sup_le fun d hd => ?_), rfl⟩, _,
    quotient_of_integral_over_integral (a := (r'.divMonomial (Finsupp.single i' N')).modMonomial (Finsupp.single i N)) (fun d => ?_) (pr i (N + j)), ?_⟩
  · have := (le_totalDegree (p := u) (s := Finsupp.single i N + d) (mem_support_iff.mpr (by
      rw [← coeff_divMonomial]; exact mem_support_iff.mp hd))).trans
      (totalDegree_mul _ _)
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, totalDegree_X_pow] at this
    omega
  · by_cases h : Finsupp.single i N ≤ d
    · simp [coeff_modMonomial_of_le _ h]
    · rw [coeff_modMonomial_of_not_le _ h, coeff_divMonomial]; exact hr' _
  · rw [← smul_div_assoc, ← algebra_map_smul, ← product_height, eq_sub_of_add_eq' good_dim, ← X_pow_eq_monomial]
    show _ - ι _ * _ = _
    generalize u.divMonomial _ = y
    simp only [exists_derivative_operator, map_sub, map_mul, map_pow]
    field_simp [x0 i]
    ring

theorem derivation_image [Finite σ] [IsAlgClosed k] {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra k L] [IsScalarTower k F L] {i i' : σ} (ne : i ≠ i') {π : k} (pi_ne_zero_3 : π ≠ 0) (h_pi_in_v : π ∈ V)
    (arch : ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (π ^ m) < V.valuation ε) {e e' : L} (he : IsIntegral (chart_data_nonempty V F i) e)
    (coroot_commutes_with_other_e : IsIntegral (chart_data_nonempty V F i') e') (h : IsIntegral (exists_valuation σ V F).toSubring (π⁻¹ • (e ^ 2 - e)))
    (h' : IsIntegral (exists_valuation σ V F).toSubring (π⁻¹ • (e - e'))) :
    IsIntegral (exists_valuation σ V F).toSubring (π⁻¹ • e) ∨ IsIntegral (exists_valuation σ V F).toSubring (π⁻¹ • (e - 1)) := by
  have := integral_closure_in_ring_V (V := V) (F := F) (σ := σ)
  have := fraction_ring_of_V (V := V) (F := F) i
  have : IsIntegrallyClosedIn (exists_valuation σ V F).toSubring F :=
    Subring.isIntegrallyClosedIn_iff.mpr fun f hf => integral_element_in_valuation_subring_valuation_galois_descent hf _ fun a => a.2
  refine integral_closure_dichotomy V _ (chart_data_nonempty V F i) (chart_data_nonempty V F i') (fun _ h => h.1.1) (fun _ h => h.1.1) (fun c hc => ?_) exists_smul_mem_integral_closure valuation_bound_on_finitely_generated_submodule (fun b hb => ?_) pi_ne_zero_3 h_pi_in_v arch he coroot_commutes_with_other_e h h'
  · rw [Algebra.algebraMap_eq_smul_one, ← map_one ι, ← algebra_map_smul]; exact mem_integral_closure_iff_integral.mpr ((monomial_is_integral_valuation_galois_descent 0).1.smul hc)
  obtain ⟨j, hj⟩ := power_scaling_preserves_integrality (R' := chart_data_nonempty V F i') (s := ι (X i) / ι (X i'))
    (membership_in_valuation_subring.mpr ⟨1, X i, (monomial_is_integral_valuation_galois_descent _).1, (totalDegree_X i).le, by rw [pow_one]⟩) (fun a ha => by
      obtain ⟨N, q, h1, h2, rfl⟩ := membership_in_valuation_subring.mp ha
      exact ⟨N, membership_in_valuation_subring.mpr ⟨N, q, h1, h2, by
        rw [div_pow, map_pow, map_pow, div_mul_div_comm, mul_comm (ι (X i') ^ N), mul_div_mul_left _ _ (by simp)]⟩⟩) hb
  exact ⟨_, hj, cross_index_approximation_bound ne j⟩

end almost_complex_lattice_automorphic.cell_lifting_data.T
