module
public import Proofs.algebraic_height_bounds_setup

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3
open Polynomial

theorem polynomial_coeff_bound (M : ℝ) (hM : 1 ≤ M) (Z : Multiset ℂ) (morphism_evaluation_at_points : ∀ z ∈ Z, ‖z‖ ≤ M) :
    ∀ k, ‖((Z.map fun z => X - C z).prod).coeff k‖ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro k
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, pow_zero, mul_one, coeff_one]
    split_ifs <;> simp
  | cons a Z ih =>
    intro k
    have hQ := ih fun z hz => morphism_evaluation_at_points z (Multiset.mem_cons_of_mem hz)
    have ha : ‖a‖ ≤ M := morphism_evaluation_at_points a (Multiset.mem_cons_self a Z)
    have hB : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by positivity
    have b_mul_m_eq_one : 2 ^ Multiset.card Z * M ^ Multiset.card Z ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
      le_mul_of_one_le_right hB hM
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm]
    rcases k with _ | k
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      calc ‖((Z.map fun z => X - C z).prod).coeff 0‖ * ‖a‖
          ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := mul_le_mul (hQ 0) ha (norm_nonneg _) hB
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          have : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := by positivity
          rw [pow_succ, pow_succ]; nlinarith
    · rw [coeff_mul_X_sub_C]
      calc ‖((Z.map fun z => X - C z).prod).coeff k - ((Z.map fun z => X - C z).prod).coeff (k + 1) * a‖
          ≤ ‖((Z.map fun z => X - C z).prod).coeff k‖ + ‖((Z.map fun z => X - C z).prod).coeff (k + 1)‖ * ‖a‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z + 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
            add_le_add (hQ k) (mul_le_mul (hQ _) ha (norm_nonneg _) hB)
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          rw [pow_succ, pow_succ]; nlinarith

theorem multiset_sum_norm_bound (M : ℝ) (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ ≤ M) :
    ‖W.sum‖ ≤ Multiset.card W * M := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun w hw => hW w (Multiset.mem_cons_of_mem hw)
    have h2 := hW a (Multiset.mem_cons_self a W)
    push_cast
    linarith [norm_add_le a W.sum]

theorem nat_le_pow_algebraic_height_bounds_5 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N := by
  have h : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h.trans (pow_le_pow_left₀ (by norm_num) hu N)

theorem exp_bound_with_power {u : ℝ} (hu : 2 ≤ u) {d N : ℕ} (b : ℕ) (hd : d ≤ N) :
    2 ^ d * (u ^ b) ^ d ≤ u ^ (N * b + N) := by
  calc 2 ^ d * (u ^ b) ^ d ≤ u ^ d * (u ^ b) ^ d := by gcongr
    _ = u ^ (d + b * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ u ^ (N * b + N) := pow_le_pow_right₀ (by linarith) (by nlinarith)

theorem monic_map_next_coeff_2.monic_map_next_coeff {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {p : R[X]}
    (hp : p.Monic) (f : R →+* S) : (p.map f).nextCoeff = f p.nextCoeff := by
  unfold nextCoeff
  rw [hp.natDegree_map]
  split_ifs <;> simp [coeff_map]

variable {s : ℕ}

theorem integral_conjugate_extension_algebraic_height_bounds_5 {y a : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s} (hy : IsIntegral (mv_poly_over_int s) y)
    (ha : aeval a (minpoly (mv_poly_over_int s) y) = 0) : ∃ φ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s ≃ₐ[fraction_ring_of_mv_poly_algebraic_height_bounds_5 s] algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s, φ y = a := by
  have primitive_recursive_primitive_recursive_approximation_3 : IsIntegral (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) y := hy.tower_top
  have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) hy
  have bounded_integral_power_and_root : aeval a (minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) y) = 0 := by
    rw [hF, aeval_map_algebraMap]
    exact ha
  exact minpoly.exists_algEquiv_of_root' primitive_recursive_primitive_recursive_approximation_3.isAlgebraic bounded_integral_power_and_root

theorem minpoly_roots_are_conjugates_algebraic_height_bounds_5 (y : integral_closure_of_poly_in_alg_closure s) :
    ∃ Z : Multiset (integral_closure_of_poly_in_alg_closure s), (minpoly (mv_poly_over_int s) y).map poly_to_integral_closure_map = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (mv_poly_over_int s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s ≃ₐ[fraction_ring_of_mv_poly_algebraic_height_bounds_5 s] algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s, φ (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = (z : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by
  have h_c_exists_2 : IsIntegral (mv_poly_over_int s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := y.2
  have h_smooth_bound : minpoly (mv_poly_over_int s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = minpoly (mv_poly_over_int s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (mv_poly_over_int s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).Monic := minpoly.monic h_c_exists_2
  set p := (minpoly (mv_poly_over_int s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).map (algebraMap (mv_poly_over_int s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) with poly_map_exists
  have pm_intertwining_2 : p.Monic := hqm.map _
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have hp : (p.roots.map fun a => X - C a).prod = p := prod_multiset_X_sub_C_of_monic_of_roots_card_eq pm_intertwining_2 hcard
  have bounded_integral_power_and_root : ∀ a ∈ p.roots, aeval a (minpoly (mv_poly_over_int s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, poly_map_exists, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (mv_poly_over_int s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact bounded_integral_power_and_root a ha⟩
  set Z : Multiset (integral_closure_of_poly_in_alg_closure s) := p.roots.attach.map fun a => (⟨a.1, hint a.1 a.2⟩ : integral_closure_of_poly_in_alg_closure s) with morphism_evaluation_at_points
  refine ⟨Z, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) Subtype.val_injective
    have hL : ((minpoly (mv_poly_over_int s) y).map poly_to_integral_closure_map).map (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) = p := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← h_smooth_bound]
    have hR : ((Z.map fun z => X - C z).prod).map (algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) =
        (p.roots.map fun a => X - C a).prod := by
      rw [morphism_evaluation_at_points, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map,
        ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [hL, hR, hp]
  · rw [morphism_evaluation_at_points, Multiset.card_map, Multiset.card_attach, hcard, poly_map_exists, hqm.natDegree_map, h_smooth_bound]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 (morphism_evaluation_at_points ▸ hz)
    exact integral_conjugate_extension_algebraic_height_bounds_5 h_c_exists_2 (bounded_integral_power_and_root a ha)

end bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

open Polynomial IntermediateField bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 in
theorem bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.alias_of : bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.integral_height_implies_number_field_bounds := by
  intro main_structural_properties tensor_extension_with_matrix_compatibility C_times_X_plus_n2 b N s K _ y hy hX hN hH
  obtain ⟨Z, h_div_2, hZc, h_height_bound_31⟩ := minpoly_roots_are_conjugates_algebraic_height_bounds_5 y
  have hyI : IsIntegral (mv_poly_over_int s) y := integralClosure.isIntegral y
  have h_c_exists_2 : IsIntegral (mv_poly_over_int s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := y.2
  have hqm : (minpoly (mv_poly_over_int s) y).Monic := minpoly.monic hyI
  have h_smooth_bound : minpoly (mv_poly_over_int s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = minpoly (mv_poly_over_int s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hF : minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
      (minpoly (mv_poly_over_int s) y).map (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)) := by
    rw [← h_smooth_bound]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) h_c_exists_2
  have hK : minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (⟨y, hy⟩ : K) = (minpoly (mv_poly_over_int s) y).map (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).injective ⟨y, hy⟩).symm
  have y_hyp : IsIntegral (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have total_coeff_degree : (minpoly (mv_poly_over_int s) y).natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have h_intro_var_45 : ∀ z ∈ Z, bounded_growth_embeddings C_times_X_plus_n2 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := h_height_bound_31 z hz
    have hint : IsIntegral (mv_poly_over_int s) (φ (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) := by
      rw [hφ]
      exact z.2
    have h := (main_structural_properties s C_times_X_plus_n2 b b y y hX).2.2.2.2.2.2 φ hint hH
    have e : (⟨φ (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s), hint⟩ : integral_closure_of_poly_in_alg_closure s) = z := Subtype.ext hφ
    rwa [e] at h
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ χ : integral_closure_of_poly_in_alg_closure s →+* ℂ,
      ((minpoly (mv_poly_over_int s) y).map poly_to_integral_closure_map).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [h_div_2, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ C_times_X_plus_n2 * r := fun r hr => by
    have : (2 : ℝ) ≤ C_times_X_plus_n2 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (poly_to_integral_closure_map (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((C_times_X_plus_n2 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact h_intro_var_45 z hz χ r hr hχ
  have hcoeff : ∀ k, bounded_growth_embeddings C_times_X_plus_n2 (N * b + N) (poly_to_integral_closure_map ((minpoly (mv_poly_over_int s) y).coeff k)) := by
    intro k χ r hr hχ
    have e : χ (poly_to_integral_closure_map ((minpoly (mv_poly_over_int s) y).coeff k)) = (((Z.map χ).map fun w => X - C w).prod).coeff k := by
      rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, coeff_map, coeff_map]
    rw [e]
    refine (polynomial_coeff_bound _ (one_le_pow₀ (by linarith [hu r hr])) _ (hbound χ r hr hχ) k).trans ?_
    rw [Multiset.card_map, hZc]
    exact exp_bound_with_power (hu r hr) b total_coeff_degree
  refine ⟨⟨total_coeff_degree.trans ?_, fun k => ?_⟩, total_coeff_degree, ?_, ?_⟩
  · calc N ≤ N * b + N := Nat.le_add_left _ _
      _ ≤ (s + 1) * (N * b + N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  · have h := (tensor_extension_with_matrix_compatibility C_times_X_plus_n2 (N * b + N) s _ hX (hcoeff k)).2.2
    have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    rw [e]
    exact h
  · have pred_trace := trace_eq_finrank_mul_minpoly_nextCoeff (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (⟨y, hy⟩ : K)
    refine ⟨(Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ K : mv_poly_over_int s) * -(minpoly (mv_poly_over_int s) y).nextCoeff, ?_, ?_⟩
    · rw [pred_trace, hK, nextCoeff_map (IsFractionRing.injective (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)), map_mul, map_neg, map_natCast]
    · intro χ r hr hχ
      have hu0 : (0 : ℝ) ≤ C_times_X_plus_n2 * r := by linarith [hu r hr]
      have hfd : Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ = (minpoly (mv_poly_over_int s) y).natDegree := by
        rw [IntermediateField.adjoin.finrank y_hyp, hK, hqm.natDegree_map]
      have : Module.Free (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have hmul := Module.finrank_mul_finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ K
      have hnext : χ (poly_to_integral_closure_map (minpoly (mv_poly_over_int s) y).nextCoeff) = -(Z.map χ).sum := by
        rw [← monic_map_next_coeff_2.monic_map_next_coeff hqm, ← monic_map_next_coeff_2.monic_map_next_coeff (hqm.map _), map_commutes_homogeneous_component_linear_forms_and_integrality_conditions,
          multiset_prod_X_sub_C_nextCoeff]
      simp only [map_mul, map_neg, map_natCast]
      rw [hnext, neg_neg, norm_mul, Complex.norm_natCast]
      have hs := multiset_sum_norm_bound _ _ (hbound χ r hr hχ)
      rw [Multiset.card_map, hZc] at hs
      have h_half_dim : Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ K * (minpoly (mv_poly_over_int s) y).natDegree ≤ N := by
        rw [mul_comm, ← hfd, hmul]
        exact hN
      have h_tau_last : ((Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (mv_poly_over_int s) y).natDegree : ℝ)) ≤ N := by
        exact_mod_cast h_half_dim
      calc (Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
          ≤ (Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) *
            ((minpoly (mv_poly_over_int s) y).natDegree * ((C_times_X_plus_n2 : ℝ) * r) ^ b) :=
            mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
        _ = ((Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (mv_poly_over_int s) y).natDegree : ℝ)) *
            ((C_times_X_plus_n2 : ℝ) * r) ^ b := by ring
        _ ≤ N * ((C_times_X_plus_n2 : ℝ) * r) ^ b := mul_le_mul_of_nonneg_right h_tau_last (pow_nonneg hu0 _)
        _ ≤ ((C_times_X_plus_n2 : ℝ) * r) ^ N * ((C_times_X_plus_n2 : ℝ) * r) ^ b :=
            mul_le_mul_of_nonneg_right (nat_le_pow_algebraic_height_bounds_5 (hu r hr) N) (pow_nonneg hu0 _)
        _ = ((C_times_X_plus_n2 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  · by_cases hy0 : y = 0
    · have h0 : ∀ c, bounded_growth_embeddings C_times_X_plus_n2 c (0 : integral_closure_of_poly_in_alg_closure s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      refine ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, ?_, h0 _⟩
      rw [map_zero]
      exact h0 _
    · have moller_character_formula : 0 < (minpoly (mv_poly_over_int s) y).natDegree := minpoly.natDegree_pos hyI
      refine ⟨(minpoly (mv_poly_over_int s) y).coeff 0, -aeval y (divX (minpoly (mv_poly_over_int s) y)), ?_, ?_,
        fun _ h => ?_,
        (main_structural_properties s C_times_X_plus_n2 (N * b + N) (2 * (N * b + N)) (poly_to_integral_closure_map ((minpoly (mv_poly_over_int s) y).coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
      · have e : ((-aeval y (divX (minpoly (mv_poly_over_int s) y)) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
            -aeval (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (divX (minpoly (mv_poly_over_int s) y)) := by
          rw [show ((-aeval y (divX (minpoly (mv_poly_over_int s) y)) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
            -((aeval y (divX (minpoly (mv_poly_over_int s) y)) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) from rfl]
          congr 1
          exact (aeval_algHom_apply (integral_closure_of_poly_in_alg_closure s).val y _).symm
        have e2 : aeval (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (divX (minpoly (mv_poly_over_int s) y)) =
            K.val (aeval (⟨y, hy⟩ : K) ((divX (minpoly (mv_poly_over_int s) y)).map (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)))) := by
          rw [← aeval_algHom_apply, aeval_map_algebraMap]
          rfl
        rw [e, e2]
        exact neg_mem (aeval (⟨y, hy⟩ : K) _).2
      · have h0 := minpoly.aeval (mv_poly_over_int s) y
        have h := congrArg (aeval y) (divX_mul_X_add (minpoly (mv_poly_over_int s) y))
        rw [h0, map_add, map_mul, aeval_X, aeval_C] at h
        linear_combination h
      · have primitive_recursive_primitive_recursive_approximation_3 : IsIntegral (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := h_c_exists_2.tower_top
        have h_valued_nonzero : (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := fun h' => hy0 (Subtype.ext h')
        have h1 := minpoly.coeff_zero_ne_zero primitive_recursive_primitive_recursive_approximation_3 h_valued_nonzero
        rw [hF, coeff_map, h, map_zero] at h1
        exact h1 rfl
      · intro χ r hr hχ
        have hu0 : (0 : ℝ) ≤ C_times_X_plus_n2 * r := by linarith [hu r hr]
        have hsum : aeval y (divX (minpoly (mv_poly_over_int s) y)) =
            ∑ i ∈ Finset.range (minpoly (mv_poly_over_int s) y).natDegree, poly_to_integral_closure_map ((minpoly (mv_poly_over_int s) y).coeff (i + 1)) * y ^ i := by
          rw [aeval_eq_sum_range' (show (divX (minpoly (mv_poly_over_int s) y)).natDegree < (minpoly (mv_poly_over_int s) y).natDegree by
            rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_divX, Algebra.smul_def]
        rw [hsum, map_neg, map_sum, norm_neg]
        calc ‖∑ i ∈ Finset.range (minpoly (mv_poly_over_int s) y).natDegree,
              χ (poly_to_integral_closure_map ((minpoly (mv_poly_over_int s) y).coeff (i + 1)) * y ^ i)‖
            ≤ ∑ i ∈ Finset.range (minpoly (mv_poly_over_int s) y).natDegree,
              ‖χ (poly_to_integral_closure_map ((minpoly (mv_poly_over_int s) y).coeff (i + 1)) * y ^ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (minpoly (mv_poly_over_int s) y).natDegree,
              ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b + N) * ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [map_mul, map_pow, norm_mul, norm_pow]
            refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (pow_nonneg (norm_nonneg _) _) (pow_nonneg hu0 _)
            calc ‖χ y‖ ^ i ≤ (((C_times_X_plus_n2 : ℝ) * r) ^ b) ^ i := pow_le_pow_left₀ (norm_nonneg _) (hH χ r hr hχ) i
              _ ≤ (((C_times_X_plus_n2 : ℝ) * r) ^ b) ^ N :=
                pow_le_pow_right₀ (one_le_pow₀ (by linarith [hu r hr])) (by have := Finset.mem_range.1 hi; omega)
              _ = ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, Nat.mul_comm b N]
          _ = (minpoly (mv_poly_over_int s) y).natDegree * (((C_times_X_plus_n2 : ℝ) * r) ^ (N * b + N) * ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((C_times_X_plus_n2 : ℝ) * r) ^ N * (((C_times_X_plus_n2 : ℝ) * r) ^ (N * b + N) * ((C_times_X_plus_n2 : ℝ) * r) ^ (N * b)) :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.2 total_coeff_degree).trans (nat_le_pow_algebraic_height_bounds_5 (hu r hr) N))
              (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu0 _))
          _ = ((C_times_X_plus_n2 : ℝ) * r) ^ (2 * (N * b + N)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
