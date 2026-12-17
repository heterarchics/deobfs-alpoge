import Proofs.parametrization_bound_framework
set_option autoImplicit false

namespace parametrization_bound_main_framework.rational_height_bounds
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds Height
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem algebra_map_commutes_coe (K : IntermediateField ℚ dual_algebraic_closure_Q) (a : ℚ) : ((algebraMap ℚ K a : K) : dual_algebraic_closure_Q) = (a : dual_algebraic_closure_Q) :=
  (IsScalarTower.algebraMap_apply ℚ K dual_algebraic_closure_Q a).symm.trans (eq_ratCast _ a)

theorem weighted_sum_of_rat_coeq_log_height {ι : Type} [Fintype ι] (q : ι → ℚ) : weighted_sum_sieve_parameters_and_approximation (fun i => (q i : dual_algebraic_closure_Q)) = logHeight q := by
  let K := number_field_data.gen (fun i => (q i : dual_algebraic_closure_Q))
  have h1 := norm_compatible_with_embedding K (fun i => algebraMap ℚ K.F (q i))
  have h2 := log_height_extension_reduction_valuation_roth (K := ℚ) (L := K.F) q
  have e : (fun i => ((algebraMap ℚ K.F (q i) : K.F) : dual_algebraic_closure_Q)) = fun i => (q i : dual_algebraic_closure_Q) :=
    funext fun i => algebra_map_commutes_coe K.F (q i)
  rw [e] at h1
  rw [h1, h2]
  have hd : (Module.finrank ℚ K.F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp

def bounded_rationals_finite_set (u : ℕ) : Finset ℚ :=
  (Finset.Icc (1 : ℕ) (3 ^ u) ×ˢ Finset.Icc (-((3 ^ u : ℕ) : ℤ)) ((3 ^ u : ℕ) : ℤ)).image fun p => (p.2 : ℚ) / p.1

theorem mem_bounded_rationals_of_logHeight (u : ℕ) (r : ℚ) (h : logHeight₁ r ≤ u) : r ∈ bounded_rationals_finite_set u := by
  have hH : mulHeight₁ r ≤ (3 : ℝ) ^ u := by
    have e : mulHeight₁ r = Real.exp (logHeight₁ r) := by
      rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos r)]
    rw [e]
    calc Real.exp (logHeight₁ r) ≤ Real.exp u := Real.exp_le_exp.mpr h
      _ = Real.exp 1 ^ u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ u := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) u
  rw [Rat.mulHeight₁_eq_max] at hH
  have h1 : (r.num.natAbs : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_left r.num.natAbs r.den) hH
  have h2 : (r.den : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_right r.num.natAbs r.den) hH
  have h_coeff_eq_13 : r.num.natAbs ≤ 3 ^ u := by exact_mod_cast h1
  have h2' : r.den ≤ 3 ^ u := by exact_mod_cast h2
  have h3 : |r.num| ≤ ((3 ^ u : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h_coeff_eq_13
  exact Finset.mem_image.mpr ⟨(r.den, r.num), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt r.pos, h2'⟩,
    Finset.mem_Icc.mpr ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩⟩, Rat.num_div_den r⟩

theorem card_bounded_rationals_bound (u : ℕ) : (bounded_rationals_finite_set u).card ≤ 4 ^ (2 * u + 1) := by
  unfold bounded_rationals_finite_set
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
  have h3 : 3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by norm_num) u
  have h1 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ u = B at h3 h1 ⊢
  have e : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [e, Nat.add_sub_cancel]
  calc B * (2 * B + 1) ≤ 4 ^ u * (4 * 4 ^ u) := Nat.mul_le_mul h3 (by linarith)
    _ = 4 ^ (2 * u + 1) := by ring

theorem exists_homogeneous_vanishing_linear_form {M κ δ : ℕ} (D : diagonal_structure M κ δ) (s : affine_space_over_algebraic_closure_polynomial_degree_height_tower M) :
    ∃ l : tangent_space_structure M dual_algebraic_closure_Q, l.IsHomogeneous 1 ∧ l ∉ D.I ∧ ∀ c : dual_algebraic_closure_Q, eval (c • s) l = 0 := by
  by_contra hno
  have key : ∀ l : tangent_space_structure M dual_algebraic_closure_Q, l.IsHomogeneous 1 → (∀ c : dual_algebraic_closure_Q, eval (c • s) l = 0) → l ∈ D.I :=
    fun l hl ratio_le_sum_cross => by_contra fun hn => hno ⟨l, hl, hn, ratio_le_sum_cross⟩
  obtain ⟨i0, a, ha⟩ : ∃ (i0 : Fin (M + 1)) (a : Fin (M + 1) → dual_algebraic_closure_Q), ∀ j (c : dual_algebraic_closure_Q),
      eval (c • s) (X j - MvPolynomial.C (a j) * X i0 : tangent_space_structure M dual_algebraic_closure_Q) = 0 := by
    by_cases hs : s = 0
    · exact ⟨0, 0, fun j c => by simp [hs]⟩
    · obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Function.ne_iff.mp hs
      have h_not_in_ideal : s i0 ≠ 0 := kernel_preservation_bounded_height_polynomials_and_eigenform_exi
      refine ⟨i0, fun j => s j / s i0, fun j c => ?_⟩
      have e : s j / s i0 * (c * s i0) = c * s j := by
        rw [mul_comm c (s i0), ← mul_assoc, div_mul_cancel₀ _ h_not_in_ideal, mul_comm]
      simp only [map_sub, map_mul, eval_X, eval_C, Pi.smul_apply, smul_eq_mul]
      rw [e, sub_self]
  have hh : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : tangent_space_structure M dual_algebraic_closure_Q).IsHomogeneous 1 := fun j => by
    rw [← mem_homogeneousSubmodule, C_mul']
    exact Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := dual_algebraic_closure_Q) (i := j)))
      (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := dual_algebraic_closure_Q) (i := i0))))
  have hI : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : tangent_space_structure M dual_algebraic_closure_Q) ∈ D.I := fun j => key _ (hh j) (ha j)
  let mk := Ideal.Quotient.mkₐ dual_algebraic_closure_Q D.I
  have hx : ∀ j, mk (X j) = a j • mk (X i0) := fun j => by
    have h0 : mk (X j - MvPolynomial.C (a j) * X i0) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI j)
    have hc : mk (MvPolynomial.C (a j)) = algebraMap dual_algebraic_closure_Q _ (a j) := mk.commutes (a j)
    rw [map_sub, map_mul, hc, ← Algebra.smul_def, sub_eq_zero] at h0
    exact h0
  let φ : Polynomial dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] (tangent_space_structure M dual_algebraic_closure_Q ⧸ D.I) := Polynomial.aeval (mk (X i0))
  let ψ : tangent_space_structure M dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] Polynomial dual_algebraic_closure_Q := aeval fun j => Polynomial.C (a j) * Polynomial.X
  have hc : φ.comp ψ = mk := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, ψ, φ, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hx j, Algebra.smul_def]
  have hs : Function.Surjective φ := fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective dual_algebraic_closure_Q D.I z
    exact ⟨ψ P, by rw [← AlgHom.comp_apply, hc]⟩
  have h1 := trdeg_le_of_surjective φ hs
  rw [Polynomial.trdeg_of_isDomain, D.dim] at h1
  have h2 : κ + 1 ≤ 1 := by exact_mod_cast h1
  have := D.pos
  omega

theorem no_valid_configuration_with_height_bound {M κ δ : ℕ} (D : diagonal_structure M κ δ) (k G : ℕ) (ok : D.density_condition_good_points_density k G) (u : ℕ) (hu : hilbert_function_degree_bounds.T 6 (k + u) ≤ G)
    (hl : D.main_arithmetic_geometry_results 1 u) : False := by
  classical
  let S : Finset (affine_space_over_algebraic_closure_polynomial_degree_height_tower M) := (Fintype.piFinset fun _ : Fin (M + 1) => bounded_rationals_finite_set u).image fun r j => (r j : dual_algebraic_closure_Q)
  choose l l_ne_one path_extension_with_constraints h_witness_61 using exists_homogeneous_vanishing_linear_form D
  have hH : (∏ s ∈ S, l s).IsHomogeneous S.card := by
    rw [Finset.card_eq_sum_ones]; exact IsHomogeneous.prod S l _ fun s _ => l_ne_one s
  have h_prod_not_in_d : (∏ s ∈ S, l s) ∉ D.I := fun h => by
    obtain ⟨s, _, hs⟩ := (Ideal.IsPrime.prod_mem_iff (hp := D.prime)).mp h
    exact path_extension_with_constraints s hs
  have hk : M + 1 ≤ k := by have := ok.le; have := D.two; omega
  have hR : k + u ≤ hilbert_function_degree_bounds.T 0 (k + u) := hilbert_function_degree_bounds.shifted_iterate_le_self 0 (k + u)
  have hT : 4 ^ ((2 * u + 1) * (M + 1)) ≤ hilbert_function_degree_bounds.T 6 (k + u) := by
    refine hilbert_function_degree_bounds.T_inequality_via_sum_indices 4 0 ?_
    refine hilbert_function_degree_bounds.Le.pow hilbert_function_degree_bounds.Le.le_of_le_default ?_
    refine hilbert_function_degree_bounds.Le.Le_antitone (b := (4 * hilbert_function_degree_bounds.T 0 (k + u)) * hilbert_function_degree_bounds.T 0 (k + u)) ?_
      ((hilbert_function_degree_bounds.Le.mul hilbert_function_degree_bounds.Le.le_of_le_default (hilbert_function_degree_bounds.Le.le_of_le_R le_rfl)).mul (hilbert_function_degree_bounds.Le.mono (k := 1) (hilbert_function_degree_bounds.Le.le_of_le_R (j := 0) le_rfl) (by norm_num)))
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcard : S.card ≤ G := by
    calc S.card ≤ (bounded_rationals_finite_set u).card ^ (M + 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 ^ (2 * u + 1)) ^ (M + 1) := Nat.pow_le_pow_left (card_bounded_rationals_bound u) _
      _ = 4 ^ ((2 * u + 1) * (M + 1)) := (pow_mul _ _ _).symm
      _ ≤ hilbert_function_degree_bounds.T 6 (k + u) := hT
      _ ≤ G := hu
  obtain ⟨x, hxP, hx⟩ := ok.dense _ ⟨h_prod_not_in_d, S.card, hcard, hH⟩
  apply hx
  choose q hq using hxP.2.2.1
  have hxq : x = fun j => (q j : dual_algebraic_closure_Q) := funext hq
  have zero_character_bounded_denominator : q ≠ 0 := fun h => hxP.1 (by rw [hxq, h]; funext j; simp)
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Function.ne_iff.mp zero_character_bounded_denominator
  have h_not_in_ideal : q i0 ≠ 0 := kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  set r : Fin (M + 1) → ℚ := (q i0)⁻¹ • q with h_def_4
  have hr0 : r i0 = 1 := by simp [h_def_4, h_not_in_ideal]
  have hgr : logHeight r ≤ u := by
    rw [h_def_4, logHeight_smul_eq_logHeight q (inv_ne_zero h_not_in_ideal), ← weighted_sum_of_rat_coeq_log_height, ← hxq]
    simpa [Matrix.one_mulVec] using hl x (D.P_monotone_decreasing (le_trans (le_trans (by norm_num) (hilbert_function_degree_bounds.shifted_iterate_satisfies_predicate _ _)) hu) hxP)
  have hrR : ∀ j, r j ∈ bounded_rationals_finite_set u := fun j => mem_bounded_rationals_of_logHeight u (r j) (by
    rw [logHeight₁_eq_logHeight]
    have e : ![r j, 1] = r ∘ ![j, i0] := by funext i; fin_cases i <;> simp [hr0]
    rw [e]; exact (logHeight_comp_le _ _).trans hgr)
  have hsS : (fun j => (r j : dual_algebraic_closure_Q)) ∈ S := Finset.mem_image.mpr ⟨r, Fintype.mem_piFinset.mpr hrR, rfl⟩
  have hc : (q i0 : dual_algebraic_closure_Q) ≠ 0 := by exact_mod_cast h_not_in_ideal
  have hxs : x = (q i0 : dual_algebraic_closure_Q) • fun j => (r j : dual_algebraic_closure_Q) := by
    rw [hxq]; funext j; simp [h_def_4, hc]
  rw [map_prod]
  exact Finset.prod_eq_zero hsS (by rw [hxs]; exact h_witness_61 _ _)

theorem coeff_in_intermediate_field_implies_lift {σ : Type} (K : IntermediateField ℚ dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) (h : ∀ d, P.coeff d ∈ K) :
    ∃ P' : MvPolynomial σ K, map (algebraMap K dual_algebraic_closure_Q) P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, monomial d ⟨P.coeff d, h d⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [map_monomial]; rfl

theorem homogeneous_after_map_implies_homogeneous {σ : Type} (K : IntermediateField ℚ dual_algebraic_closure_Q) {P : MvPolynomial σ K} {n : ℕ}
    (h : (map (algebraMap K dual_algebraic_closure_Q) P).IsHomogeneous n) : P.IsHomogeneous n := fun d hd =>
  h (by rwa [coeff_map, map_ne_zero_iff _ (algebraMap K dual_algebraic_closure_Q).injective])

theorem aeval_map_eq_eval_coe {σ : Type} (K : IntermediateField ℚ dual_algebraic_closure_Q) (P : MvPolynomial σ K) (y : σ → K) :
    aeval (fun i => (y i : dual_algebraic_closure_Q)) (map (algebraMap K dual_algebraic_closure_Q) P) = ((eval y P : K) : dual_algebraic_closure_Q) := by
  apply MvPolynomial.induction_on P
  · intro a; rw [map_C, aeval_C, eval_C]; rfl
  · intro p q hp hq; simp only [map_add, hp, hq] <;> rfl
  · intro p i hp; simp only [map_mul, map_X, aeval_X, eval_X, hp] <;> rfl

theorem ideal_le_of_vanishing_preserved {M κ δ : ℕ} (D : diagonal_structure M κ δ) {z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M} (h : D.I ≤ witt_ideal dual_algebraic_closure_Q z) : D.I ≤ witt_ideal dual_algebraic_closure_Q (primrec_fst_of_tuple D.F z) :=
  fun P hP => by
    have := h (D.maps P hP)
    rw [witt_ideal, RingHom.mem_ker] at this ⊢
    rw [aeval_bind₁] at this; exact this

theorem exists_valid_height_parameter (integral_dependence_property_proof : integral_dependence_property_height_bound_dynamical_systems) {M κ δ : ℕ} (D : diagonal_structure M κ δ) (k G : ℕ) (ok : D.density_condition_good_points_density k G) : ∃ U : ℝ, D.main_arithmetic_geometry_results 1 U := by
  classical
  obtain ⟨t, -, type_g, hG⟩ := integral_dependence_property_proof M κ δ D k G ok
  let poly : Fin (M + 1) ⊕ (Fin (M + 1) × Fin (M + 1)) → tangent_space_structure M dual_algebraic_closure_Q := Sum.elim D.F fun p => type_g p.1 p.2
  let c : (Σ o, (poly o).support) → dual_algebraic_closure_Q := fun z => (poly z.1).coeff z.2.1
  have hcf : ∀ o d, (poly o).coeff d ∈ (number_field_data.gen c).F := fun o d => by
    by_cases h : d ∈ (poly o).support
    · exact number_field_data.mem_3 c ⟨o, d, h⟩
    · have : (poly o).coeff d = 0 := by by_contra h'; exact h (mem_support_iff.mpr h')
      rw [this]; exact zero_mem _
  set K := number_field_data.gen c with h_k_def_2
  choose F' hF' using fun j => coeff_in_intermediate_field_implies_lift K.F (D.F j) (hcf (Sum.inl j))
  choose G' hG' using fun i j => coeff_in_intermediate_field_implies_lift K.F (type_g i j) (hcf (Sum.inr (i, j)))
  have h_extra_prop_2 : ∀ i j, (G' i j).IsHomogeneous t := fun i j => homogeneous_after_map_implies_homogeneous K.F (by rw [hG' i j]; exact (hG i).2 j)
  have aeval_homogeneous_scaling_independence_valuation : ∀ (P : tangent_space_structure M K.F) (y : Fin (M + 1) → K.F),
      aeval (fun i => (y i : dual_algebraic_closure_Q)) (map (algebraMap K.F dual_algebraic_closure_Q) P) = ((eval y P : K.F) : dual_algebraic_closure_Q) :=
    fun P y => aeval_map_eq_eval_coe K.F P y
  have happ : ∀ y : Fin (M + 1) → K.F, primrec_fst_of_tuple D.F (fun i => (y i : dual_algebraic_closure_Q)) = fun j => ((eval y (F' j) : K.F) : dual_algebraic_closure_Q) :=
    fun y => by funext j; simp only [primrec_fst_of_tuple]; rw [← hF' j, aeval_homogeneous_scaling_independence_valuation]
  have fiber_product_construction : ∀ y : Fin (M + 1) → K.F, D.I ≤ witt_ideal dual_algebraic_closure_Q (fun i => (y i : dual_algebraic_closure_Q)) →
      ∀ i, ∑ j, eval y (G' i j) * eval y (F' j) = y i ^ (t + δ) := fun y hy i => by
    have hm := hy (hG i).1
    rw [witt_ideal, RingHom.mem_ker, map_sub, map_pow, aeval_X, map_sum] at hm
    simp only [map_mul, ← hG', ← hF', aeval_homogeneous_scaling_independence_valuation] at hm
    rw [sub_eq_zero] at hm
    apply Subtype.ext
    push_cast
    exact hm.symm
  obtain ⟨C0, valuation_compat_3⟩ := logHeight_eval_ge' (K := K.F) (ι := Fin (M + 1)) (ι' := Fin (M + 1)) (M := t) (N := δ)
    (q := fun p => G' p.1 p.2) fun p => h_extra_prop_2 p.1 p.2
  have hd : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨C1, spectrum_map_comp_4⟩ : ∃ C1 : ℝ, ∀ y : Fin (M + 1) → K.F, D.I ≤ witt_ideal dual_algebraic_closure_Q (fun i => (y i : dual_algebraic_closure_Q)) →
      C1 + δ * weighted_sum_sieve_parameters_and_approximation (fun i => (y i : dual_algebraic_closure_Q)) ≤ weighted_sum_sieve_parameters_and_approximation (primrec_fst_of_tuple D.F fun i => (y i : dual_algebraic_closure_Q)) := by
    refine ⟨C0 / Module.finrank ℚ K.F, fun y hy => ?_⟩
    have h1 := valuation_compat_3 F' (x := y) (fiber_product_construction y hy)
    rw [happ y, norm_compatible_with_embedding K, norm_compatible_with_embedding K]
    calc _ = (C0 + δ * logHeight y) / (Module.finrank ℚ K.F : ℝ) := by ring
      _ ≤ _ := by gcongr
  refine ⟨2 + |C1|, fun x hxP => ?_⟩
  rw [Matrix.one_mulVec]
  choose q hq using hxP.2.2.1
  have hx0 : x = fun i => ((algebraMap ℚ K.F (q i) : K.F) : dual_algebraic_closure_Q) := funext fun i => by rw [hq i, algebra_map_commutes_coe]
  have h_stability : ∀ n, ∃ y : Fin (M + 1) → K.F, (primrec_fst_of_tuple D.F)^[n] x = (fun i => (y i : dual_algebraic_closure_Q)) ∧
      D.I ≤ witt_ideal dual_algebraic_closure_Q (fun i => (y i : dual_algebraic_closure_Q)) ∧ (fun i => (y i : dual_algebraic_closure_Q)) ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨_, hx0, by rw [← hx0]; exact hxP.2.1, by rw [← hx0]; exact hxP.1⟩
    | succ n ih =>
      obtain ⟨y, hy, hyI, hy0⟩ := ih
      refine ⟨fun j => eval y (F' j), ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hy, happ]
      · rw [← happ y]; exact ideal_le_of_vanishing_preserved D hyI
      · rw [← happ y]; exact fun h => hy0 (D.nd _ hyI h)
  have reduce_polynomial_identity_to_S : ∀ n, C1 + δ * weighted_sum_sieve_parameters_and_approximation ((primrec_fst_of_tuple D.F)^[n] x) ≤ weighted_sum_sieve_parameters_and_approximation ((primrec_fst_of_tuple D.F)^[n + 1] x) := fun n => by
    obtain ⟨y, hy, hyI, -⟩ := h_stability n
    rw [Function.iterate_succ_apply', hy]; exact spectrum_map_comp_4 y hyI
  obtain ⟨n, h⟩ := hxP.2.2.2.orbit_action D.two weighted_sum_sieve_parameters_and_approximation (C := 0) fun _ => (add_zero _).ge
  have h1 := reduce_polynomial_identity_to_S n
  rw [Function.iterate_succ_apply'] at h1
  rcases h with h | h <;> linarith [abs_nonneg C1, neg_abs_le C1]

theorem word_map_in_power (integral_dependence_property_proof : integral_dependence_property_height_bound_dynamical_systems) : sharp_bound_property := fun M κ δ D k G ok => ⟨exists_valid_height_parameter integral_dependence_property_proof D k G ok, fun u hu hl => no_valid_configuration_with_height_bound D k G ok u hu hl⟩

end
end parametrization_bound_main_framework.rational_height_bounds
