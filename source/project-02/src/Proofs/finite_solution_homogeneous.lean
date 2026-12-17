import Proofs.schneider_transcendence_height
import Proofs.coordinate_subsystem_ideal
import Proofs.kahler_differential_span
import Proofs.homogenization_division_identity
import Proofs.alg_indep_denominator

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.schneider_transcendence_height.kahler_differential_homogenization

open coordinate_subsystem_ideal_vanishing

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem kaehler_differential_zero {p : ℕ} (m : ℕ) (τ : Fin p → K) : omega_tprod k m τ 0 = 0 :=
  zero_smul _ _

theorem encoding_smul_compat {p : ℕ} (m : ℕ) (τ : Fin p → K) (a b : K) :
    a • omega_tprod k m τ b = omega_tprod k m τ (a * b) :=
  smul_smul _ _ _

theorem holds_kahler_differential_homogenization (Y : auxiliary_polynomial_system_height_bound_transcendence k K) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : (trivial_valuation_data Y).valuation_subring_condition_schneider_transcendence_height T y :=
  fun _ _ j => j.elim0

theorem scalar_invariance_kahler_differential_homogenization (Y : auxiliary_polynomial_system_height_bound_transcendence k K) {F : Type} [Field F] [Algebra k F] {y : Fin (Y.M + 1) → F}
    (hy : is_special_point_height_valuation_transfer Y y) {c : F} (hc : c ≠ 0) : is_special_point_height_valuation_transfer Y fun i => c * y i := by
  refine ⟨fun h => hy.1 (funext fun i => ?_), fun G e hG scaled_denominator_result => ?_⟩
  · have := congrFun h i
    simpa [hc] using this
  · rw [aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hG, hy.2 G e hG scaled_denominator_result, mul_zero]

theorem pullback_solution_preservation {V : projective_scheme_data k} (Y : auxiliary_polynomial_system_height_bound_transcendence k V.adjoin_y_gamma)
    (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.homogeneous_fraction_ring) = V.mv_polynomial_var_image (ι j) / V.mv_polynomial_var_image (ι 0)) (hc : V.mv_polynomial_var_image (ι 0) ≠ 0)
    (hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i) {F : Type} [Field F] [Algebra k F]
    {y : Fin (V.M + 1) → F} (hy : V.is_cone_point y) : is_special_point_height_valuation_transfer Y (y ∘ ι) := by
  refine ⟨fun h0 => ?_, fun H e hH h_remaining_21 => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
    have h_not_in_ideal_3 : X i ∉ V.ideal := fun h_not_in_ideal_3 => hi (by simpa using hy.2 _ h_not_in_ideal_3)
    obtain ⟨j, rfl⟩ := hsurj i h_not_in_ideal_3
    exact hi (congrFun h0 j)
  · rw [← aeval_rename]
    exact hy.2 _ ((aeval_vanishes_iff_rename_in_ideal V Y ι hx hc hH).1 h_remaining_21)

theorem finite_solution_set_with_valuation_constraint (hFI : finite_solution_set_property_schneider_transcendence_height_2) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (Δ : delta_structure Y) {n m : ℕ} (hn : 0 < n) (pred_trace : has_transcendence_basis k K n)
    (ω : Fin (n + 1) → tensor_exterior_power k K n m) (hind : is_proportional_family k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.is_integral_over_adjoin O (ω i)) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ is_special_point_height_valuation_transfer Y r ∧ aeval r G ≠ 0 ∧ Δ.valuation_subring_condition_schneider_transcendence_height T r}.Finite := by
  classical
  obtain ⟨s, hs⟩ := pred_trace
  obtain ⟨h_orthogonal_nilpotent, g, hg, h_remainder_21⟩ := hind
  obtain ⟨f₀, hf₀⟩ := kaehler_differential_form_from_transcendence_basis hs m (ω 0)
  have f0_ne_zero : f₀ ≠ 0 := by
    rintro rfl
    exact h_orthogonal_nilpotent (hf₀.trans (kaehler_differential_zero _ _))
  let f : Fin (n + 1) → K := Fin.cons f₀ fun i => g i * f₀
  have house_pow_le_pow_house : ∀ i, ω i = omega_tprod k m s (f i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hf₀
    · rw [h_remainder_21, hf₀, encoding_smul_compat]
      rfl
  have last_component_3 : Δ.delta_solution_property m s f := by
    refine ⟨hn, ?_, fun i O hO => (house_pow_le_pow_house i) ▸ hreg i O hO⟩
    have h : (fun i => omega_tprod k m s (f i)) = ω := funext fun i => (house_pow_le_pow_house i).symm
    rw [h]
    exact ⟨h_orthogonal_nilpotent, g, hg, h_remainder_21⟩
  obtain ⟨Q, P, hQ, hP⟩ := existence_of_common_denominator Y f
  have h_divides : ∀ i, (P i).totalDegree ≤ Finset.univ.sup fun i => (P i).totalDegree :=
    fun i => Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)
  choose q h_choose_q hqv using fun i => homogenization_exists_kahler_differential_homogenization (P i) (h_divides i)
  have hq : ∀ i, (q i).IsHomogeneous (Finset.univ.sup fun i => (P i).totalDegree) ∧
      aeval Y.x (q i) = aeval Y.x Q * f i := fun i =>
    ⟨h_choose_q i, by rw [hqv i _ Y.x Y.x_zero, ← hP i, mul_comm]⟩
  obtain ⟨G, energy_function_graded_submodule_complex_bounds, h_extra_prop_2, scaled_denominator_result, hfin⟩ := hFI k K Y Δ n m _ s f q (aeval Y.x Q) hk last_component_3 hQ hq
  have hP0 : aeval Y.x (P 0) ≠ 0 := by
    rw [← hP 0]
    exact mul_ne_zero f0_ne_zero hQ
  have hgx : (fun i => aeval Y.x (P i.succ) / aeval Y.x (P 0)) = g := by
    funext i
    rw [← hP, ← hP]
    change g i * f₀ * aeval Y.x Q / (f₀ * aeval Y.x Q) = g i
    field_simp
  choose R h_poly_satisfied poly_satisfies_exists using fun j : Fin (Y.M + 1) => algebraic_element_satisfies_polynomial hg ⟨s, hs⟩ (Y.x j)
  let D := Finset.univ.sup fun j => (Finset.range ((R j).natDegree + 1)).sup
    fun l => ((R j).coeff l).totalDegree
  have h_obtain_mid : ∀ j l, ((R j).coeff l).totalDegree ≤ D := by
    intro j l
    by_cases hl : l ≤ (R j).natDegree
    · exact le_trans (Finset.le_sup (f := fun l => ((R j).coeff l).totalDegree)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
        (Finset.le_sup (f := fun j => (Finset.range ((R j).natDegree + 1)).sup
          fun l => ((R j).coeff l).totalDegree) (Finset.mem_univ j))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hl), totalDegree_zero]
      exact Nat.zero_le _
  choose H hH using fun j l => multivariate_polynomial_division_identity_kahler_differential_homogenization ((R j).coeff l) (h_obtain_mid j l) (P 0)
    fun i => P i.succ
  let Rel : Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun j =>
    ∑ l ∈ Finset.range ((R j).natDegree + 1), H j l * X j ^ l
  let W : MvPolynomial (Fin (Y.M + 1)) k := P 0 * ∏ j, H j (R j).natDegree
  have polynomial_evaluation_main_result : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (Rel j) = aeval z (P 0) ^ D * (R j).eval₂
        (aeval fun i => aeval z (P i.succ) / aeval z (P 0) :
          MvPolynomial (Fin n) k →ₐ[k] S).toRingHom (z j) := by
    intro j S _ _ z hz
    simp only [Rel, map_sum, map_mul, map_pow, aeval_X, hH j _ S z hz,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_assoc]
  have h_val_bound_11 : ∀ j (S : Type) [Field S] [Algebra k S] (z : Fin (Y.M + 1) → S), aeval z (P 0) ≠ 0 →
      aeval z (H j (R j).natDegree) = aeval z (P 0) ^ D *
        aeval (fun i => aeval z (P i.succ) / aeval z (P 0)) (R j).leadingCoeff := by
    intro j S _ _ z hz
    rw [hH j _ S z hz, Polynomial.coeff_natDegree]
  have h_aeval_zero_13 : ∀ j, aeval Y.x (Rel j) = 0 := by
    intro j
    rw [polynomial_evaluation_main_result j K Y.x hP0, hgx, poly_satisfies_exists j, mul_zero]
  have hWx : aeval Y.x W ≠ 0 := by
    simp only [W, map_mul, map_prod]
    refine mul_ne_zero hP0 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    rw [h_val_bound_11 j K Y.x hP0, hgx]
    exact mul_ne_zero (pow_ne_zero _ hP0) (h_poly_satisfied j)
  obtain ⟨base_index_type_multivariate_system_construction, h_scaled_weight, h_homogenization⟩ := homogenization_exists_kahler_differential_homogenization W le_rfl
  refine ⟨G * base_index_type_multivariate_system_construction, _, h_extra_prop_2.mul h_scaled_weight, by rw [map_mul, h_homogenization _ Y.x Y.x_zero]; exact mul_ne_zero scaled_denominator_result hWx,
    fun F _ _ T hF => ?_⟩
  let Poly : Fin (Y.M + 1) → (Fin n → F) → Polynomial F := fun j v =>
    (R j).map (aeval v : MvPolynomial (Fin n) k →ₐ[k] F).toRingHom
  refine ((hfin F T hF).biUnion fun v _ => finite_common_roots fun j => Poly j v).subset ?_
  rintro r ⟨hr0, hr, h_condition_11, h_r_ne_zero⟩
  rw [map_mul, h_homogenization _ r hr0] at h_condition_11
  have h_right_ne_zero := right_ne_zero_of_mul h_condition_11
  simp only [W, map_mul, map_prod] at h_right_ne_zero
  have h_aeval_in_p_2 : aeval r (P 0) ≠ 0 := left_ne_zero_of_mul h_right_ne_zero
  have h_r_in_l : ∀ j, aeval r (H j (R j).natDegree) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h_right_ne_zero) j (Finset.mem_univ j)
  refine Set.mem_biUnion (x := fun i => aeval r (P i.succ) / aeval r (P 0))
    ⟨r, hr, left_ne_zero_of_mul h_condition_11, h_r_ne_zero, fun i => ?_⟩ fun j => ⟨?_, ?_⟩
  · rw [hqv 0 _ r hr0, hqv i.succ _ r hr0]
    exact div_mul_cancel₀ _ h_aeval_in_p_2
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p (R j).natDegree) h0
    simp only [Poly, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
    apply h_r_in_l j
    rw [h_val_bound_11 j F r h_aeval_in_p_2]
    exact mul_eq_zero_of_right _ h1
  · have h1 := aeval_preserved_under_specialization Y hr hr0 (h_aeval_zero_13 j)
    rw [polynomial_evaluation_main_result j F r h_aeval_in_p_2] at h1
    simp only [Poly, Polynomial.eval_map]
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h_aeval_in_p_2)

theorem frame_set_finite (hFI : finite_solution_set_property_schneider_transcendence_height_2) [CharZero k] (hk : (⊤ : IntermediateField ℚ k).FG)
    (Y : auxiliary_polynomial_system_height_bound_transcendence k K) {n : ℕ} (hn : 0 < n) (hgt : property_v_valuation_subring_cover k K n) :
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {r : Fin (Y.M + 1) → F | r 0 = 1 ∧ is_special_point_height_valuation_transfer Y r ∧ aeval r G ≠ 0}.Finite := by
  obtain ⟨pred_trace, m, ω, hind, hreg⟩ := hgt
  obtain ⟨G, e, hG, scaled_denominator_result, hfin⟩ := finite_solution_set_with_valuation_constraint hFI hk Y (trivial_valuation_data Y) hn pred_trace ω hind
    fun i O hO => trivial_datum_satisfies_condition Y O (hreg i O hO)
  exact ⟨G, e, hG, scaled_denominator_result, fun F _ _ hF => (hfin F ∅ hF).subset
    fun r hr => ⟨hr.1, hr.2.1, hr.2.2, holds_kahler_differential_homogenization Y ∅ r⟩⟩

end bounded_height_framework.schneider_transcendence_height.kahler_differential_homogenization

namespace bounded_height_framework.schneider_transcendence_height

open kahler_differential_homogenization coordinate_subsystem_ideal_vanishing

theorem finite_solution_set_implies_homogeneous_polynomial_finiteness_schneider_transcendence_height_3 : finite_solution_set_implies_homogeneous_polynomial_finiteness_schneider_transcendence_height_2 := by
  classical
  intro hFI k _ _ V n hn hk hgt
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := core_extension_existence V
  have hc0 : V.mv_polynomial_var_image (ι 0) ≠ 0 := (variable_vanishes_iff_in_ideal V _).not.2 (hι 0)
  obtain ⟨G, e, hG, scaled_denominator_result, hfin⟩ := frame_set_finite hFI hk Y hn hgt
  have hGX : (G * X 0).IsHomogeneous (e + 1) := hG.mul (isHomogeneous_X _ _)
  refine ⟨rename ι (G * X 0), e + 1, hGX.rename_isHomogeneous, fun hmem => ?_, fun F _ _ hF => ?_⟩
  · have h := (aeval_vanishes_iff_rename_in_ideal V Y ι hx hc0 hGX).2 hmem
    rw [map_mul, aeval_X, Y.x_zero, mul_one] at h
    exact scaled_denominator_result h
  let φ : Projectivization F (Fin (V.M + 1) → F) → Fin (Y.M + 1) → F :=
    fun x j => (x.rep (ι 0))⁻¹ * x.rep (ι j)
  have kernel_nonzero : ∀ x : Projectivization F (Fin (V.M + 1) → F),
      aeval x.rep (rename ι (G * X 0)) ≠ 0 → x.rep (ι 0) ≠ 0 ∧ aeval (x.rep ∘ ι) G ≠ 0 := by
    intro x h
    rw [aeval_rename, map_mul, aeval_X] at h
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hxV, h_g_def_2⟩, rfl⟩
    obtain ⟨hy0, h_y_property_3⟩ := kernel_nonzero x h_g_def_2
    refine ⟨inv_mul_cancel₀ hy0, scalar_invariance_kahler_differential_homogenization Y (pullback_solution_preservation Y ι hx hc0 hsurj hxV)
      (inv_ne_zero hy0), ?_⟩
    change aeval (fun i => (x.rep (ι 0))⁻¹ * (x.rep ∘ ι) i) G ≠ 0
    rw [aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hG]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hy0)) h_y_property_3
  · rintro x ⟨hxV, h_g_def_2⟩ x' ⟨h_x_in_set, h_x_prime_mem_3⟩ hxx'
    have hy0 := (kernel_nonzero x h_g_def_2).1
    have h_valued_nonzero := (kernel_nonzero x' h_x_prime_mem_3).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep (ι 0) * (x'.rep (ι 0))⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : X i ∈ V.ideal
    · have h1 := hxV.2 _ hi
      have h_coeff_eq_15 := h_x_in_set.2 _ hi
      rw [aeval_X] at h1 h_coeff_eq_15
      rw [h1, h_coeff_eq_15, mul_zero]
    · obtain ⟨j, rfl⟩ := hsurj i hi
      have h := congrFun hxx' j
      simp only [φ] at h
      rw [mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]

end bounded_height_framework.schneider_transcendence_height
