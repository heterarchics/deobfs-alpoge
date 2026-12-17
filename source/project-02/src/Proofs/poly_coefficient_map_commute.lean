import Proofs.root_height_complexity_bound
import Proofs.graded_polynomial_condition
import Proofs.monomial_degree_bound

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def degree_bound_formula_root_height_bounds_3_2 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section Lemmas

variable {F : Type} [Field F] [NumberField F]

private theorem homogeneous_support_bound {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {D : ℕ}
    (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have total_coeff_degree : ∀ m ∈ P.support, m 0 + m 1 = D := by
    intro m hm
    have h := hP (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa [Fin.sum_univ_two] using h
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) ?_ ?_
        · intro m hm
          have := total_coeff_degree m hm
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro m hm m' hm' h
          have h1 := total_coeff_degree m hm
          have h2 := total_coeff_degree m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem witt_vector_nonzero {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : witt_vector_constant_coeff (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, frame_derivative_formula⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := by
    have := congrArg (witt_vector_constant_coeff.comp σ) frame_derivative_formula
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] at h1
  exact Int.natCast_dvd.2 h1

private theorem eval_commutes_with_ring_hom_root_height_bounds_3 {R S σ : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : σ → R)
    (P : MvPolynomial σ R) : φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem eval_two_var_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin 2) R)
    (x z : R) : φ (MvPolynomial.eval ![x, z] P) = MvPolynomial.eval ![φ x, φ z] (MvPolynomial.map φ P) := by
  have h : (φ ∘ ![x, z]) = ![φ x, φ z] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_commutes_with_ring_hom_root_height_bounds_3, h]

private theorem derivative_coeff_formula_root_height_bounds_3 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  rw [map_add (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R), map_natCast, map_one]

private theorem monic_preserved_under_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_degree_structure a N G) (φ : R →+* S) :
    monic_homogeneous_degree_structure a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

private theorem coefficient_map_commutes {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X])
    (m0 : R) (q : Fin 2) : valuation_subring_ring_hom_quadratic_adjoin_valuation (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (valuation_subring_ring_hom_quadratic_adjoin_valuation G m0 q) := by
  fin_cases q
  · simp only [valuation_subring_ring_hom_quadratic_adjoin_valuation, extend_index_to_fin7, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [valuation_subring_ring_hom_quadratic_adjoin_valuation]

private theorem derivative_coeff_homogeneous_degree_root_height_bounds_3_3 {K : Type} [Field K] {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : quotient_etale_pderiv_vanishing a N G)
    (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [derivative_coeff_formula_root_height_bounds_3]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem derivative_coeff_vanishes {K : Type} [Field K] {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : quotient_etale_pderiv_vanishing a N G)
    (i : ℕ) (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have h := Nat.lt_of_mul_lt_mul_left hi
  rw [derivative_coeff_formula_root_height_bounds_3, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

private theorem resultant_homogeneity (hr : resultant_map_commutes_statement) {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : monic_homogeneous_degree_structure a N G) : (resultant_norm_root_height_bounds_3 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) := by
  have hF : quotient_etale_pderiv_vanishing a N (lift_to_field G) := by
    have h := monic_preserved_under_map hG (algebraMap (𝓞 F) F)
    exact ⟨h.monic, h.deg, h.hom⟩
  have hres := resultant_is_homogeneous_root_height_bounds_3 hF (derivative_coeff_homogeneous_degree_root_height_bounds_3_3 hF) (derivative_coeff_vanishes hF)
  have is_unit_preserved_under_ring_map : residue_map_abbrev (lift_to_field G) (derivative (lift_to_field G)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) (resultant_norm_root_height_bounds_3 G (derivative G)) := by
    rw [hr _ _ _ G _ hG.monic, Polynomial.derivative_map]
    rfl
  rw [is_unit_preserved_under_ring_map] at hres
  intro m hm
  apply hres
  rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]

private theorem house_bound_for_evaluation {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ} (hP : P.IsHomogeneous D)
    (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B) (g : Fin 2 → 𝓞 F)
    (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤ Real.log (D + 1) + B + D * L := by
  have exp_nilpotent_intertiner : ∀ {y : 𝓞 F} {c : ℝ}, Real.log (max 1 (house (y : F))) ≤ c → house (y : F) ≤ Real.exp c := fun h =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)
  have log_height_bound : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have total_coeff_degree : m 0 + m 1 = D := by
      have h := hP (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
      simpa [Fin.sum_univ_two] using h
    have l_pos : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => exp_nilpotent_intertiner (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← total_coeff_degree, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (exp_nilpotent_intertiner (hB m)) ((house_mul_le _ _).trans ?_) (house_nonneg _)
      (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (l_pos 0) _) (pow_le_pow_left₀ (house_nonneg _) (l_pos 1) _)
      (pow_nonneg (house_nonneg _) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have hc : ((MvPolynomial.eval g P : 𝓞 F) : F) =
        ∑ m ∈ P.support, (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) := by
      rw [MvPolynomial.eval_eq']
      push_cast
      rfl
    rw [hc]
    unfold house
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum log_height_bound).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneous_support_bound hP) (by positivity)
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have l_pos : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have h1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    exact one_le_mul_of_one_le_of_one_le h1
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp l_pos)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) := Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end Lemmas

theorem auxiliary_bound_under_height_hypotheses {cr : ℕ → ℕ → ℕ → ℕ} (hr : resultant_map_commutes_statement) (hs : resultant_height_bound_statement cr) : p_adic_lift_statement (degree_bound_formula_root_height_bounds_3_2 cr) := by
  intro a N d F _ _ hd index_type_b_index_type_construction m0 z E₃ Λ L hΛ hL lie_adj_intertwining h_ring power_series_homogenized_eval preservation norm_nonneg_z hz2 hm0 hx0 height_zero_one_bound hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := resultant_norm_root_height_bounds_3 index_type_b_index_type_construction (derivative index_type_b_index_type_construction) with hR
  have hRh : R.IsHomogeneous D := resultant_homogeneity hr h_ring
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative index_type_b_index_type_construction).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
    intro i m
    rw [derivative_coeff_formula_root_height_bounds_3, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have hc : ((((i : 𝓞 F) + 1) * (index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F) =
          (((i + 1 : ℕ) : ℤ) : F) * (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F) := by
        push_cast
        rfl
      have hk : house ((((i + 1 : ℕ) : ℤ) : F)) = (i : ℝ) + 1 := by
        rw [house_intCast]
        push_cast
        exact abs_of_nonneg (by positivity)
      have h1 := house_mul_le ((((i + 1 : ℕ) : ℤ) : F)) (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F)
      rw [hk] at h1
      have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hmax : max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F))) ≤
          ((i : ℝ) + 1) * max 1 (house (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F)) :=
        max_le (one_le_mul_of_one_le_of_one_le hi1 (le_max_left _ _))
          (h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
      have nonvanishing_log_representation : Real.log ((i : ℝ) + 1) ≤ N := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
        have epsilon_bound_v2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith
      rw [hc]
      calc Real.log (max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F))))
          ≤ Real.log (((i : ℝ) + 1) * max 1 (house (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_le_log (by positivity) hmax
        _ = Real.log ((i : ℝ) + 1) + Real.log (max 1 (house (((index_type_b_index_type_construction.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ Λ + N := by linarith [power_series_homogenized_eval (i + 1) m]
    · have hz : (index_type_b_index_type_construction.coeff (i + 1)).coeff m = 0 := by
        rw [coeff_eq_zero_of_natDegree_lt (by rw [h_ring.deg]; omega)]
        simp
      rw [hz, mul_zero]
      have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0 := by
        have := height_bound_monomial_system.height_of_small_integer_le_two (F := F) (c := 0) (by norm_num)
        have h2 : house ((0 : 𝓞 F) : F) = 0 := by
          have := house_intCast (K := F) 0
          simpa using this
        rw [h2, max_eq_left zero_le_one, Real.log_one]
      linarith
  have h_deriv_degree : (derivative index_type_b_index_type_construction).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by rw [h_ring.deg]; omega)
  have h_deriv_total_deg : ∀ i, ((derivative index_type_b_index_type_construction).coeff i).totalDegree ≤ a * N := by
    intro i
    rw [derivative_coeff_formula_root_height_bounds_3]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    by_cases hi : i + 1 ≤ N
    · by_cases h0 : index_type_b_index_type_construction.coeff (i + 1) = 0
      · simp [h0]
      · rw [(h_ring.hom (i + 1) hi).totalDegree h0]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [h_ring.deg]; omega)]
      simp
  have h_transform_set_2 := hs a N d F hd index_type_b_index_type_construction (derivative index_type_b_index_type_construction) (Λ + N) (by positivity) h_ring h_deriv_degree h_deriv_total_deg
    (fun i m => (power_series_homogenized_eval i m).trans (by linarith)) hH
  have lift_zmod_deriv_eq_map : residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (hr _ _ _ index_type_b_index_type_construction _ h_ring.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with norm_inv_two_real_le_one
  have h_r1_ne_zero : r1 ≠ 0 := by
    intro h
    apply height_zero_one_bound
    rw [lift_zmod_deriv_eq_map]
    have := eval_two_var_commutes_with_ring_hom (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h, map_zero, map_one] at this
    exact this.symm
  have r2_ne_zero : r2 ≠ 0 := by
    intro h
    apply hxz
    rw [lift_zmod_deriv_eq_map]
    have := eval_two_var_commutes_with_ring_hom (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← norm_inv_two_real_le_one, h, map_zero] at this
    exact this.symm
  have h_bound_31 : ∀ u : 𝓞 F, u ≠ 0 → Algebra.norm ℤ u ≠ 0 := fun u hu => Algebra.norm_ne_zero_iff.2 hu
  refine ⟨E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), ?_,
    dvd_mul_right _ _, ?_, ?_⟩
  · exact mul_ne_zero lie_adj_intertwining (mul_ne_zero (h_bound_31 _ hx0) (mul_ne_zero (h_bound_31 _ hm0)
      (mul_ne_zero (h_bound_31 _ h_r1_ne_zero) (h_bound_31 _ r2_ne_zero))))
  ·
    have hnorm : ∀ u : 𝓞 F, negation_vector (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) := by
      intro u
      have := height_bound_monomial_system.norm_bounded_by_height_number_field_approximation_and_witt_vectors u
      rw [hd] at this
      exact this
    have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + (Λ + N)) := h_transform_set_2
    have h_log_bound_18 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 2 := by
      intro i
      fin_cases i
      · have := height_bound_monomial_system.height_of_small_integer_le_two (F := F) (c := 0) (by norm_num)
        simp only [Int.cast_zero] at this
        exact this
      · have := height_bound_monomial_system.height_of_small_integer_le_two (F := F) (c := 1) (by norm_num)
        simp only [Int.cast_one] at this
        exact this
    have h_log_house_bound_16 : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ L := by
      intro i
      fin_cases i
      · exact norm_nonneg_z
      · exact hz2
    have e1 := hnorm (z 0)
    have e2 := hnorm m0
    have eval_one_neg_three_sum_twelve := hnorm r1
    have eval_one_plus_three_sum_twelve := hnorm r2
    have parametric_hypotheses_imply_cardinality_bound := house_bound_for_evaluation hRh hB ![0, 1] h_log_bound_18
    have pair_four_eq_and := house_bound_for_evaluation hRh hB ![z 0, z 2] h_log_house_bound_16
    have h_log_nonneg_14 : Real.log ((D : ℝ) + 1) ≤ D := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)
      linarith
    have h_obtain_mid : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have g1 : (d : ℝ) * Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ d * L := mul_le_mul_of_nonneg_left norm_nonneg_z moller_character_formula
    have g2 : (d : ℝ) * Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ d * Λ := mul_le_mul_of_nonneg_left preservation moller_character_formula
    have galois_factor_multiplicative : (d : ℝ) * Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤
        d * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) := by
      refine mul_le_mul_of_nonneg_left (parametric_hypotheses_imply_cardinality_bound.trans ?_) moller_character_formula
      linarith
    have analytic_zeta_polynomial_dependence_result : (d : ℝ) * Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤
        d * (D + cr a N d * (1 + (Λ + N)) + D * L) := by
      refine mul_le_mul_of_nonneg_left (pair_four_eq_and.trans ?_) moller_character_formula
      linarith
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_obtain_mid hL) moller_character_formula
    have s2 : (d : ℝ) * (cr a N d * (1 + (Λ + N))) ≤ d * (cr a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) moller_character_formula
      nlinarith
    have hsplit : negation_vector (E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))) ≤
        negation_vector E₃ + (negation_vector (Algebra.norm ℤ (z 0)) + (negation_vector (Algebra.norm ℤ m0) + (negation_vector (Algebra.norm ℤ r1) +
          negation_vector (Algebra.norm ℤ r2)))) := by
      have ceiling_quotient_formula := height_bound_monomial_system.p_adic_mul_le_add E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))
      have degree_formula_local_embedding_approximation := height_bound_monomial_system.p_adic_mul_le_add (Algebra.norm ℤ (z 0)) (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))
      have unit_shift_lemma := height_bound_monomial_system.p_adic_mul_le_add (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)
      have pair_four_eq_neg_2 := height_bound_monomial_system.p_adic_mul_le_add (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)
      linarith
    have h_applied_11 : ((degree_bound_formula_root_height_bounds_3_2 cr a N d : ℕ) : ℝ) = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := by
      have h : degree_bound_formula_root_height_bounds_3_2 cr a N d = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := rfl
      rw [h]
      push_cast
      ring
    rw [h_applied_11]
    have t1 : 0 ≤ (d : ℝ) * D * Λ := mul_nonneg (mul_nonneg moller_character_formula hD0) hΛ
    have t2 : 0 ≤ (d : ℝ) * L := mul_nonneg moller_character_formula hL
    have hsum := add_le_add (e1.trans g1) (add_le_add (e2.trans g2) (add_le_add (eval_one_neg_three_sum_twelve.trans galois_factor_multiplicative) (eval_one_plus_three_sum_twelve.trans analytic_zeta_polynomial_dependence_result)))
    have hfin : (d : ℝ) * L + ((d : ℝ) * Λ + ((d : ℝ) * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) +
        (d : ℝ) * (D + cr a N d * (1 + (Λ + N)) + D * L))) ≤
        d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L := by
      nlinarith [t1, t2, s1, s2, moller_character_formula]
    linarith [hsplit, hsum, hfin]
  · intro p _ σ h_mul_ne_zero
    haveI : Nontrivial (WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := (witt_vector_constant_coeff : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p).domain_nontrivial
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣
        E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) →
        witt_vector_constant_coeff (σ u) ≠ 0 :=
      fun u hu => witt_vector_nonzero σ u fun h => h_mul_ne_zero (h.trans hu)
    have h_main_bound_4 : residue_map_abbrev (reduce_mod_p_witt σ index_type_b_index_type_construction) (derivative (reduce_mod_p_witt σ index_type_b_index_type_construction)) = MvPolynomial.map (witt_vector_constant_coeff.comp σ) R := by
      have he : reduce_mod_p_witt σ index_type_b_index_type_construction = index_type_b_index_type_construction.map (MvPolynomial.map (witt_vector_constant_coeff.comp σ)) := by
        rw [reduce_mod_p_witt, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (hr _ _ _ index_type_b_index_type_construction _ h_ring.monic).symm
    refine ⟨monic_preserved_under_map h_ring σ, ?_, ?_, hnd _ ?_, hnd _ ?_, fun q => ?_⟩
    · rw [h_main_bound_4]
      have := eval_two_var_commutes_with_ring_hom (witt_vector_constant_coeff.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact hnd r1 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_right _ _) _) _) _)
    · rw [h_main_bound_4]
      intro h
      exact hnd r2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_left _ _) _) _) _) ((eval_two_var_commutes_with_ring_hom (witt_vector_constant_coeff.comp σ) R (z 0) (z 2)).trans h)
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    · rw [coefficient_map_commutes]
      have := eval_commutes_with_ring_hom_root_height_bounds_3 σ z (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 q)
      rw [hrel q, map_zero] at this
      exact this.symm

end bounded_height_framework.D
