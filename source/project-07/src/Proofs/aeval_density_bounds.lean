module

public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial
open scoped Polynomial

namespace aeval_density_bounds

theorem rational_root_rationality (Q : lie_adjoint_and_bilinear_forms) : ∃ D : ℕ, 0 < D ∧ ∀ z : ℤ × ℤ, ∃ m : ℤ, (D : ℚ) * val Q z = m := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_pos, fun z => ⟨a.num, ?_⟩⟩
    simp only [val, ev, eval_C]
    rw [mul_comm]
    exact Rat.mul_den_eq_num a
  | add p q hp hq =>
    obtain ⟨integral_closure_level_bounds, h_prime_2, hp⟩ := hp
    obtain ⟨character_span_and_polynomial_separation, h_bound_20, hq⟩ := hq
    refine ⟨integral_closure_level_bounds * character_span_and_polynomial_separation, Nat.mul_pos h_prime_2 h_bound_20, fun z => ?_⟩
    obtain ⟨mp, hmp⟩ := hp z
    obtain ⟨map_int_poly_to_rat, integrality_iff_real_cast⟩ := hq z
    refine ⟨character_span_and_polynomial_separation * mp + integral_closure_level_bounds * map_int_poly_to_rat, ?_⟩
    simp only [val, ev, map_add] at hmp integrality_iff_real_cast ⊢
    push_cast
    linear_combination (character_span_and_polynomial_separation : ℚ) * hmp + (integral_closure_level_bounds : ℚ) * integrality_iff_real_cast
  | mul_X p n hp =>
    obtain ⟨D, hD, hp⟩ := hp
    refine ⟨D, hD, fun z => ?_⟩
    obtain ⟨m, hm⟩ := hp z
    refine ⟨m * ![z.1, z.2] n, ?_⟩
    simp only [val, ev, map_mul, eval_X] at hm ⊢
    fin_cases n <;> simp [← hm] <;> ring

theorem val_aeval_on_A (Q : lie_adjoint_and_bilinear_forms) (P : ℚ[X]) (z : ℤ × ℤ) :
    val (Polynomial.aeval Q P) z = P.eval (val Q z) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℚ) ![(z.1 : ℚ), (z.2 : ℚ)]) Q P
  simp only [Polynomial.coe_aeval_eq_eval] at h
  simp only [val, ev]
  exact h.symm

theorem sqrt_log_growth_bounds (N : ℝ) (hN : 2 ≤ N) : 0 < Real.sqrt (Real.log N) ∧
    1 ≤ N / Real.sqrt (Real.log N) ∧ Real.sqrt N ≤ N / Real.sqrt (Real.log N) := by
  have nonvanishing_log_representation : 0 < Real.log N := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr nonvanishing_log_representation
  have hle : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h1 : Real.sqrt (Real.log N) ≤ Real.sqrt N := Real.sqrt_le_sqrt hle
  have h2 : Real.sqrt N * Real.sqrt (Real.log N) ≤ N :=
    calc Real.sqrt N * Real.sqrt (Real.log N) ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt (by linarith)
  have h3 : Real.sqrt N ≤ N / Real.sqrt (Real.log N) := by
    rw [le_div_iff₀ hs]
    exact h2
  have h4 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  exact ⟨hs, h4.trans h3, h3⟩

theorem root_bound_by_sqrt (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 2 ≤ k) :
    x ^ (1 / (k : ℝ)) ≤ 1 + Real.sqrt x := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h (by positivity : (0 : ℝ) ≤ 1 / k)
    linarith [Real.sqrt_nonneg x]
  · rw [Real.sqrt_eq_rpow]
    have : x ^ (1 / (k : ℝ)) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h (one_div_le_one_div_of_le (by norm_num) hk')
    linarith

theorem iterated_derivative_leading_coeff (g : ℝ[X]) (t : ℝ) :
    (Polynomial.derivative^[g.natDegree] g).eval t = g.natDegree.factorial * g.leadingCoeff := by
  have h0 : (Polynomial.derivative^[g.natDegree] g).natDegree = 0 := by
    have := Polynomial.natDegree_iterate_derivative g g.natDegree
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C,
      Polynomial.coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  rfl

theorem aeval_preserves_property (hS : integer_root_counting) (P : ℚ[X]) (Q : lie_adjoint_and_bilinear_forms) (hP : 2 ≤ P.natDegree) :
    value_set_density_bound (Polynomial.aeval Q P) := by
  classical
  obtain ⟨D, hD, hQ⟩ := rational_root_rationality Q
  obtain ⟨C₀, hC₀⟩ := hS P.natDegree (by omega)
  set g : ℝ[X] := (P.map (algebraMap ℚ ℝ)).comp (Polynomial.C ((D : ℝ)⁻¹) * Polynomial.X) with hg
  have coproduct_pair_prop : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have h_nat_degree_le_p : g.natDegree = P.natDegree := by
    rw [hg, Polynomial.natDegree_comp, Polynomial.natDegree_map,
      Polynomial.natDegree_C_mul_X _ (inv_ne_zero coproduct_pair_prop), mul_one]
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at h_nat_degree_le_p
    omega
  set L : ℝ := |(P.natDegree.factorial : ℝ) * g.leadingCoeff| with hL
  have h_pow_pos_4 : 0 < L :=
    abs_pos.mpr (mul_ne_zero (by positivity) (Polynomial.leadingCoeff_ne_zero.mpr hg0))
  have homogeneous_poly_deriv_at_zero : ∀ t, (Polynomial.derivative^[P.natDegree] g).eval t =
      P.natDegree.factorial * g.leadingCoeff := by
    intro t
    have := iterated_derivative_leading_coeff g t
    rwa [h_nat_degree_le_p] at this
  have h_ev_recombine : ∀ m : ℤ, g.eval (m : ℝ) = ((P.eval ((m : ℚ) / D) : ℚ) : ℝ) := by
    intro m
    rw [hg, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_map,
      show (D : ℝ)⁻¹ * (m : ℝ) = algebraMap ℚ ℝ ((m : ℚ) / D) by
        rw [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_inv_mul],
      Polynomial.eval₂_at_apply]
    rfl
  refine ⟨max C₀ 0 * (2 + 1 / Real.sqrt L), fun N hN T hT => ?_⟩
  have key : ∀ r ∈ T, ∃ m : ℤ, P.eval ((m : ℚ) / D) = r := by
    intro r hr
    obtain ⟨z, hz⟩ := (hT r hr).1
    obtain ⟨m, hm⟩ := hQ z
    refine ⟨m, ?_⟩
    rw [← hz, val_aeval_on_A, ← hm]
    congr 1
    field_simp
  choose! μ hμ using key
  have hinj : Set.InjOn μ T := fun r₁ h₁ r₂ h₂ h => by rw [← hμ r₁ h₁, ← hμ r₂ h₂, h]
  have hcard := Finset.card_image_of_injOn hinj
  set U := T.image μ
  set S : ℝ := ∑ n ∈ U, |(n : ℝ)|
  have hU := hC₀ g (-S) S L N U h_pow_pos_4 (by linarith) (fun t _ => by rw [homogeneous_poly_deriv_at_zero]) (fun n hn => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hle := Finset.single_le_sum (f := fun n : ℤ => |(n : ℝ)|) (fun _ _ => abs_nonneg _) hn
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [neg_abs_le ((μ r : ℤ) : ℝ)]
    · linarith [le_abs_self ((μ r : ℤ) : ℝ)]
    · rw [h_ev_recombine, hμ r hr]
      exact (hT r hr).2)
  obtain ⟨hs, h1, h3⟩ := sqrt_log_growth_bounds N hN
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr h_pow_pos_4
  have hA : (N / L) ^ (1 / (P.natDegree : ℝ)) ≤ 1 + Real.sqrt N / Real.sqrt L := by
    rw [← Real.sqrt_div' N h_pow_pos_4.le]
    exact root_bound_by_sqrt _ (div_nonneg (by linarith) h_pow_pos_4.le) _ hP
  have hB : Real.sqrt N / Real.sqrt L ≤ (N / Real.sqrt (Real.log N)) / Real.sqrt L :=
    div_le_div_of_nonneg_right h3 hsL.le
  have hC : 0 ≤ max C₀ 0 := le_max_right _ _
  have hpos : 0 ≤ 1 + (N / L) ^ (1 / (P.natDegree : ℝ)) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg (by linarith) h_pow_pos_4.le) _)
  calc (T.card : ℝ) = U.card := by exact_mod_cast hcard.symm
    _ ≤ C₀ * (1 + (N / L) ^ (1 / (P.natDegree : ℝ))) := hU
    _ ≤ max C₀ 0 * (1 + (N / L) ^ (1 / (P.natDegree : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    _ ≤ max C₀ 0 * (2 + Real.sqrt N / Real.sqrt L) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ max C₀ 0 * (2 + 1 / Real.sqrt L) * N / Real.sqrt (Real.log N) := by
        rw [mul_div_assoc, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC
        have : (2 + 1 / Real.sqrt L) * (N / Real.sqrt (Real.log N)) =
            2 * (N / Real.sqrt (Real.log N)) + (N / Real.sqrt (Real.log N)) / Real.sqrt L := by ring
        rw [this]
        linarith

theorem quadratic_irrationality_property (hI : valuation_approximately_fixed) (h_n_ne_zero_2 : count_bounded_by_Y_over_sqrt_log) (u v : lie_adjoint_and_bilinear_forms) (Δ : ℤ) (c e : ℚ)
    (hΔ : ¬ IsSquare Δ) : value_set_density_bound (C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e) := by
  classical
  have complex_sign_to_zmod2 : ∀ z, val (C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e) z =
      c * (val u z ^ 2 - Δ * val v z ^ 2) + e := by
    intro z
    simp [val, ev]
  by_cases hc : c = 0
  · refine ⟨1, fun N hN T hT => ?_⟩
    obtain ⟨_, h1, _⟩ := sqrt_log_growth_bounds N hN
    have : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      obtain ⟨z, hz⟩ := (hT a ha).1
      obtain ⟨w, hw⟩ := (hT b hb).1
      rw [← hz, ← hw, complex_sign_to_zmod2, complex_sign_to_zmod2, hc]
      ring
    calc (T.card : ℝ) ≤ 1 := by exact_mod_cast this
      _ ≤ 1 * N / Real.sqrt (Real.log N) := by rw [one_mul]; exact h1
  obtain ⟨dual_basis_pair_for_submodule, h_dual_deriv_2, hu⟩ := rational_root_rationality u
  obtain ⟨derivation_structure_standard_etale_charts, h_etale_chart, boolean_component_weight⟩ := rational_root_rationality v
  obtain ⟨q, χ, hq, hχ, hnorm⟩ := hI Δ hΔ
  obtain ⟨C₀, hC₀⟩ := h_n_ne_zero_2 q χ hq hχ
  have h_deriv_ne_zero : (dual_basis_pair_for_submodule : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h_dual_deriv_2.ne'
  have chart_ne_zero : (derivation_structure_standard_etale_charts : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h_etale_chart.ne'
  set D : ℚ := (dual_basis_pair_for_submodule : ℚ) * derivation_structure_standard_etale_charts with hD
  have hD0 : D ≠ 0 := mul_ne_zero h_deriv_ne_zero chart_ne_zero
  set K : ℝ := max 1 ((1 + |(e : ℝ)|) * (D : ℝ) ^ 2 / |(c : ℝ)|) with hK
  refine ⟨2 + 2 * (max C₀ 0 * K), fun N hN T hT => ?_⟩
  have key : ∀ r ∈ T, ∃ n : ℤ, r = c * n / D ^ 2 + e ∧ (n ≠ 0 → even_factorization_at_neg_character_primes χ n.natAbs) := by
    intro r hr
    obtain ⟨z, hz⟩ := (hT r hr).1
    obtain ⟨x, hx⟩ := hu z
    obtain ⟨y, hy⟩ := boolean_component_weight z
    refine ⟨(derivation_structure_standard_etale_charts * x) ^ 2 - Δ * (dual_basis_pair_for_submodule * y) ^ 2, ?_, fun h => hnorm _ _ h⟩
    rw [← hz, complex_sign_to_zmod2]
    have hu' : val u z = derivation_structure_standard_etale_charts * x / D := by
      rw [hD, ← hx]
      field_simp
    have hv' : val v z = dual_basis_pair_for_submodule * y / D := by
      rw [hD, ← hy]
      field_simp
    rw [hu', hv']
    push_cast
    field_simp
  choose! ν hν using key
  have hinj : Set.InjOn ν T := fun r₁ h₁ r₂ h₂ h => by rw [(hν r₁ h₁).1, (hν r₂ h₂).1, h]
  set U := T.image ν
  have hTU : T.card = U.card := (Finset.card_image_of_injOn hinj).symm
  set W := U.image Int.natAbs
  have hUW : U.card ≤ 2 * W.card := by
    have hsub : U ⊆ W.image (fun m : ℕ => (m : ℤ)) ∪ W.image (fun m : ℕ => -(m : ℤ)) := by
      intro n hn
      have hm : n.natAbs ∈ W := Finset.mem_image_of_mem _ hn
      rcases Int.natAbs_eq n with h | h
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hm, h.symm⟩)
    calc U.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (W.image fun m : ℕ => (m : ℤ)).card + (W.image fun m : ℕ => -(m : ℤ)).card :=
          Finset.card_union_le _ _
      _ ≤ W.card + W.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * W.card := by ring
  set W' := W.filter (· ≠ 0)
  have hWW' : W.card ≤ W'.card + 1 := by
    have hsub : W ⊆ insert 0 W' := by
      intro m hm
      by_cases h0 : m = 0
      · simp [h0]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm, h0⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  obtain ⟨hs, h1, _⟩ := sqrt_log_growth_bounds N hN
  have hK1 : 1 ≤ K := le_max_left _ _
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have coproduct_pair_prop : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
  have hbound : ∀ m ∈ W', even_factorization_at_neg_character_primes χ m ∧ (m : ℝ) ≤ K * N := by
    intro m hm
    obtain ⟨threshold_bound, hm0⟩ := Finset.mem_filter.mp hm
    obtain ⟨n, nonnegativity_bound, rfl⟩ := Finset.mem_image.mp threshold_bound
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp nonnegativity_bound
    refine ⟨(hν r hr).2 (fun h => hm0 (by simp [h])), ?_⟩
    have hrR : (r : ℝ) = (c : ℝ) * (ν r : ℝ) / (D : ℝ) ^ 2 + e := by
      have := congrArg (fun x : ℚ => (x : ℝ)) (hν r hr).1
      push_cast at this
      exact this
    have hn : (ν r : ℝ) = ((r : ℝ) - e) * (D : ℝ) ^ 2 / c := by
      rw [hrR]
      field_simp
      ring
    have hrN := (hT r hr).2
    have hasFDeriv_re_of_hasDerivAt : |(r : ℝ) - e| ≤ N * (1 + |(e : ℝ)|) := by
      have h' : |(r : ℝ) - e| ≤ N + |(e : ℝ)| := by
        rw [abs_le] at hrN ⊢
        constructor <;> linarith [le_abs_self (e : ℝ), neg_abs_le (e : ℝ)]
      nlinarith [abs_nonneg (e : ℝ)]
    rw [Nat.cast_natAbs, Int.cast_abs, hn, abs_div, abs_mul, abs_pow]
    calc |(r : ℝ) - e| * |(D : ℝ)| ^ 2 / |(c : ℝ)|
        ≤ (N * (1 + |(e : ℝ)|)) * |(D : ℝ)| ^ 2 / |(c : ℝ)| := by gcongr
      _ = ((1 + |(e : ℝ)|) * (D : ℝ) ^ 2 / |(c : ℝ)|) * N := by rw [sq_abs]; ring
      _ ≤ K * N := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hKN : 2 ≤ K * N := by nlinarith
  have h_factorization_8 := hC₀ (K * N) hKN W' hbound
  have nonvanishing_log_representation : Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log (K * N)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by nlinarith))
  have h_kn_nonneg : 0 ≤ K * N := by linarith
  have hW' : (W'.card : ℝ) ≤ max C₀ 0 * K * (N / Real.sqrt (Real.log N)) :=
    calc (W'.card : ℝ) ≤ C₀ * (K * N) / Real.sqrt (Real.log (K * N)) := h_factorization_8
      _ ≤ max C₀ 0 * (K * N) / Real.sqrt (Real.log (K * N)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h_kn_nonneg)
            (Real.sqrt_nonneg _)
      _ ≤ max C₀ 0 * (K * N) / Real.sqrt (Real.log N) :=
          div_le_div_of_nonneg_left (mul_nonneg (le_max_right _ _) h_kn_nonneg) hs nonvanishing_log_representation
      _ = max C₀ 0 * K * (N / Real.sqrt (Real.log N)) := by ring
  have h_kernel_bound_3 : (T.card : ℝ) ≤ 2 * ((W'.card : ℝ) + 1) := by
    have : T.card ≤ 2 * (W'.card + 1) := by omega
    exact_mod_cast this
  calc (T.card : ℝ) ≤ 2 * ((W'.card : ℝ) + 1) := h_kernel_bound_3
    _ ≤ 2 * (max C₀ 0 * K * (N / Real.sqrt (Real.log N)) + N / Real.sqrt (Real.log N)) := by
        linarith
    _ = (2 + 2 * (max C₀ 0 * K)) * N / Real.sqrt (Real.log N) := by ring

end aeval_density_bounds

theorem number_theory_implies_density_instance : number_theory_implies_density := by
  intro hS hI h_n_ne_zero_2 f hf
  rcases hf with ⟨P, Q, hP, rfl⟩ | ⟨u, v, Δ, c, e, hΔ, rfl⟩
  · exact aeval_density_bounds.aeval_preserves_property hS P Q hP
  · exact aeval_density_bounds.quadratic_irrationality_property hI h_n_ne_zero_2 u v Δ c e hΔ

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
