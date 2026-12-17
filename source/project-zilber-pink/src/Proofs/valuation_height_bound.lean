import Mathlib
import Proofs.normalized_log_height
import Proofs.adic_height_inequality
import Proofs.isogeny_rational_function_weierstrass
import Proofs.elliptic_curve_frame
import Proofs.height_field_extension
import Proofs.place_height_bounds
import Proofs.divisor_cube_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F.height_bound_via_valuations

open NumberField IsDedekindDomain

noncomputable section

section valuation_transfer_main

variable {F : Type} [Field F] [NumberField F]

theorem log_absnorm_sum_bound (m : ℕ) (hm : 0 < m) (s : Finset (HeightOneSpectrum (𝓞 F)))
    (hs : ∀ v ∈ s, (m : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m := by
  have hdvd : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ v' _ kernel_nonzero
      rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne v.isMaximal v'.isMaximal
        (fun h => kernel_nonzero (HeightOneSpectrum.ext h))
    · intro v boolean_component_weight
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
      exact hs v boolean_component_weight
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h2
  have h3 := Nat.le_of_dvd (pow_pos hm _) h2
  have hpos : ∀ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    intro v _
    exact_mod_cast (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
  rw [← Real.log_prod hpos, ← Real.log_pow]
  apply Real.log_le_log
  · exact Finset.prod_pos (fun v boolean_component_weight => lt_of_le_of_ne (Nat.cast_nonneg _) (hpos v boolean_component_weight).symm)
  · exact_mod_cast h3

theorem finite_place_log_identity_height_bound_via_valuations (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ((FinitePlace.mk v) x)⁻¹ =
      ((-(WithZero.log (v.valuation F x)) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have boolean_component_weight : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight]
  have : (WithZero.unzero boolean_component_weight).toAdd = WithZero.log (v.valuation F x) := by
    revert boolean_component_weight
    generalize v.valuation F x = y
    intro hy
    obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    rfl
  rw [this]
  push_cast
  rw [Real.log_inv, Real.log_zpow]
  ring

end valuation_transfer_main

section Cyclic

theorem subgroup_of_cyclic_is_generated {G : Type*} [AddCommGroup G] (g : G) (N : ℕ) (hg : addOrderOf g = N)
    (hN : 0 < N) (H : AddSubgroup G) (hH : H ≤ AddSubgroup.zmultiples g) :
    H = AddSubgroup.zmultiples ((N / Nat.card H) • g) := by
  have hcg : Nat.card (AddSubgroup.zmultiples g) = N := by rw [Nat.card_zmultiples, hg]
  have : Finite (AddSubgroup.zmultiples g) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite H := Finite.of_injective _ (AddSubgroup.inclusion_injective hH)
  have hdvd : Nat.card H ∣ N := hcg ▸ AddSubgroup.card_dvd_of_le hH
  obtain ⟨k, hk⟩ := hdvd
  have hα : 0 < Nat.card H := Nat.card_pos
  have h_k_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have h_cast_left : N / Nat.card H = k := by rw [hk, Nat.mul_div_cancel_left _ hα]
  rw [h_cast_left]
  have hcard : Nat.card (AddSubgroup.zmultiples (k • g)) = Nat.card H := by
    rw [Nat.card_zmultiples, addOrderOf_nsmul' g h_k_pos.ne', hg, hk,
      Nat.gcd_eq_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ h_k_pos]
  have : Finite (AddSubgroup.zmultiples (k • g)) := Nat.finite_of_card_ne_zero (by omega)
  refine AddSubgroup.eq_of_le_of_card_ge (H := H) ?_ hcard.le
  intro x hx
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hH hx)
  have h0 : (Nat.card H) • (j • g) = 0 := by
    have := card_nsmul_eq_zero' (G := H) (x := ⟨j • g, hx⟩)
    exact congrArg Subtype.val this
  have h1 : ((Nat.card H : ℤ) * j) • g = 0 := by
    rw [mul_zsmul, natCast_zsmul]; exact h0
  have h2 : ((Nat.card H : ℤ) * (k : ℤ)) ∣ (Nat.card H : ℤ) * j := by
    have := (addOrderOf_dvd_iff_zsmul_eq_zero).mpr h1
    rw [hg, hk] at this
    exact_mod_cast this
  have h3 : (k : ℤ) ∣ j := (mul_dvd_mul_iff_left (by exact_mod_cast hα.ne')).mp h2
  obtain ⟨t, rfl⟩ := h3
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨t, by rw [mul_comm, mul_zsmul, natCast_zsmul]⟩

end Cyclic

end

end elliptic_torsion_conjecture.F.height_bound_via_valuations

namespace elliptic_torsion_conjecture.F.height_bound_via_valuations
open elliptic_torsion_conjecture

open NumberField IsDedekindDomain

noncomputable section

theorem log_abs_norm_nonneg_dedekind_zeta_ideal_counts {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm v.asIdeal ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

theorem valuation_trichotomy_height_bound_via_valuations {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (t : F)
    (h : v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1) :
    v.valuation F t < 1 ∨ v.valuation F (1 - t) < 1 ∨ v.valuation F t⁻¹ < 1 := by
  rcases lt_trichotomy (v.valuation F t) 1 with h1 | h1 | h1
  · exact Or.inl h1
  · right; left
    have h2 : v.valuation F (1 - t) ≠ 1 := by
      rcases h with h | h
      · exact absurd h1 h
      · exact h
    have h3 : v.valuation F (1 - t) ≤ 1 := by
      have := (v.valuation F).map_sub 1 t
      rw [map_one, h1, max_self] at this
      exact this
    exact lt_of_le_of_ne h3 h2
  · right; right
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1

theorem height_bound_via_three_sets (F : Type) [Field F] [NumberField F] (t : F) (m : ℕ) (hm : 0 < m)
    (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F t < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B)
    (hB1 : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F (1 - t) < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B)
    (hC : ∀ s : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ s, (m : 𝓞 F) ∉ v.asIdeal ∧ v.valuation F t⁻¹ < 1) →
        ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ B) :
    normalized_log_height_elliptic_torsion_conjecture F t ≤ Real.log m + 3 * B / (Module.finrank ℚ F : ℝ) := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_log_decomposition : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  unfold normalized_log_height_elliptic_torsion_conjecture norm_product_height
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v =>
    if v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1
    with hf
  by_cases hfin : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hfin.toFinset) (by simp)]
    set s := hfin.toFinset with hs
    have ht_result : ∀ v ∈ s, v.valuation F t ≠ 1 ∨ v.valuation F (1 - t) ≠ 1 := by
      intro v boolean_component_weight
      rw [hs, Set.Finite.mem_toFinset, Function.mem_mulSupport] at boolean_component_weight
      by_contra hcon
      exact boolean_component_weight (by rw [hf]; simp only [hcon, if_false])
    have H_product_rule : ∏ v ∈ s, f v = ∏ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) :=
      Finset.prod_congr rfl (fun v boolean_component_weight => by rw [hf]; simp only [ht_result v boolean_component_weight, if_true])
    have kernel_nonzero : ∀ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
      intro v _
      exact_mod_cast
        (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
    rw [H_product_rule, Real.log_prod kernel_nonzero]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun v => (m : 𝓞 F) ∈ v.asIdeal)]
    set s2 := s.filter (fun v => ¬ (m : 𝓞 F) ∈ v.asIdeal) with pfaffian_as_determinant_of_submatrix
    have h1 := log_absnorm_sum_bound m hm (s.filter (fun v => (m : 𝓞 F) ∈ v.asIdeal))
      (fun v boolean_component_weight => (Finset.mem_filter.mp boolean_component_weight).2)
    have hsA := hA (s2.filter (fun v => v.valuation F t < 1))
      (fun v boolean_component_weight => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp boolean_component_weight).1).2, (Finset.mem_filter.mp boolean_component_weight).2⟩)
    have hsB := hB1 (s2.filter (fun v => v.valuation F (1 - t) < 1))
      (fun v boolean_component_weight => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp boolean_component_weight).1).2, (Finset.mem_filter.mp boolean_component_weight).2⟩)
    have hsC := hC (s2.filter (fun v => v.valuation F t⁻¹ < 1))
      (fun v boolean_component_weight => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp boolean_component_weight).1).2, (Finset.mem_filter.mp boolean_component_weight).2⟩)
    rw [Finset.sum_filter] at hsA hsB hsC
    have h2 : ∑ v ∈ s2, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ s2, ((if v.valuation F t < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
          (if v.valuation F (1 - t) < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
          (if v.valuation F t⁻¹ < 1 then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro v boolean_component_weight
      have hb := valuation_trichotomy_height_bound_via_valuations v t (ht_result v (Finset.mem_filter.mp boolean_component_weight).1)
      have h0 := log_abs_norm_nonneg_dedekind_zeta_ideal_counts v
      rcases hb with h | h | h
      · simp only [h, if_true]
        split_ifs <;> linarith
      · simp only [h, if_true]
        split_ifs <;> linarith
      · simp only [h, if_true]
        split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
    rw [div_le_iff₀ hd]
    have : (Real.log m + 3 * B / (Module.finrank ℚ F : ℝ)) * (Module.finrank ℚ F : ℝ) =
        (Module.finrank ℚ F : ℝ) * Real.log m + 3 * B := by
      field_simp
    rw [this]
    linarith
  · rw [finprod_of_infinite_mulSupport hfin, Real.log_one, zero_div]
    have : 0 ≤ 3 * B / (Module.finrank ℚ F : ℝ) := by positivity
    linarith

end

end elliptic_torsion_conjecture.F.height_bound_via_valuations

namespace elliptic_torsion_conjecture.F.height_bound_via_valuations

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F NumberField IsDedekindDomain

noncomputable section

section Frames

variable {K : Type} [Field K] {W : WeierstrassCurve K}

theorem frame_e_one_minus_e_zero_nonzero [CharZero K] (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_dual_lambda_complement [CharZero K] (fr : Frame W) : fr.frame_swap_01.lam = 1 - fr.lam := by
  have h1 := frame_e_one_minus_e_zero_nonzero fr
  have h_coeff_eq_15 : fr.e 0 - fr.e 1 ≠ 0 := fun h => h1 (by linear_combination -h)
  have he : fr.frame_swap_01.e = ![fr.e 1, fr.e 0, fr.e 2] := by
    funext i
    fin_cases i <;> simp [Frame.frame_swap_01, Frame.reorder, Equiv.swap_apply_def]
  unfold Frame.lam
  rw [he]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

theorem frame_inverse_lambda [CharZero K] (fr : Frame W) : fr.frame_swap_12.lam = fr.lam⁻¹ := by
  have he : fr.frame_swap_12.e = ![fr.e 0, fr.e 2, fr.e 1] := by
    funext i
    fin_cases i <;> simp [Frame.frame_swap_12, Frame.reorder, Equiv.swap_apply_def]
  unfold Frame.lam
  rw [he]
  simp

variable [NumberField K]

theorem frame_dual_j_complement (fr : Frame W) : fr.frame_swap_01.frame_lambda_in_torsion_field = 1 - fr.frame_lambda_in_torsion_field :=
  Subtype.ext (by simp [Frame.frame_lambda_in_torsion_field, frame_dual_lambda_complement])

theorem frame_inverse_j (fr : Frame W) : fr.frame_swap_12.frame_lambda_in_torsion_field = fr.frame_lambda_in_torsion_field⁻¹ :=
  Subtype.ext (by simp [Frame.frame_lambda_in_torsion_field, frame_inverse_lambda])

theorem frame_j_equals_lambda (fr : Frame W) : weighted_sum_sieve_parameters_and_approximation fr.frame_lambda_in_torsion_field = weighted_sum_sieve_parameters_and_approximation fr.lam :=
  (elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations (peirce_condition W) (AlgebraicClosure K) (algebraMap (peirce_condition W) (AlgebraicClosure K))
    fr.frame_lambda_in_torsion_field).symm

end Frames

theorem one_minus_x_bound {F : Type} [Field F] [NumberField F] (x : F) :
    weighted_sum_sieve_parameters_and_approximation (1 - x) ≤ weighted_sum_sieve_parameters_and_approximation x + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) x
  rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank, elliptic_torsion_conjecture.G.log_height_one_eq_degree_times,
    elliptic_torsion_conjecture.G.log_height_one_eq_degree_times] at h
  nlinarith

theorem naive_height_inv_eq {F : Type} [Field F] [NumberField F] (x : F) : weighted_sum_sieve_parameters_and_approximation x⁻¹ = weighted_sum_sieve_parameters_and_approximation x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_inv x
  rw [elliptic_torsion_conjecture.G.log_height_one_eq_degree_times, elliptic_torsion_conjecture.G.log_height_one_eq_degree_times] at h
  exact mul_left_cancel₀ hd.ne' h

theorem elliptic_curve_height_bound_via_pigeonhole
    (h_weierstrass_bound : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
      (T : triplet_structure W), torsion_valuation_setup W N T → ∀ (fr : Frame W) (s : Finset (HeightOneSpectrum (𝓞 (peirce_condition W)))),
        (∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (peirce_condition W)) ∉ v.asIdeal ∧ v.valuation (peirce_condition W) fr.frame_lambda_in_torsion_field < 1) →
          ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
            8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (peirce_condition W) : ℝ) *
              (2 * weighted_sum_sieve_parameters_and_approximation fr.lam + 20 * Real.log (2 * N))) :
    height_bound_for_frame_elliptic_curve_torsion_height_bounds_2 := by
  intro K _ _ W _ N T hS fr
  have hN : 0 < N := hS.1
  have hd : (0 : ℝ) < Module.finrank ℚ (peirce_condition W) := by exact_mod_cast Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have term_hjesdr : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have h_log_nonneg_11 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ weighted_sum_sieve_parameters_and_approximation fr.lam := by
    rw [← frame_j_equals_lambda, weighted_sum_sieve_parameters_and_approximation]
    unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
    split_ifs with h
    · apply Real.log_nonneg
      exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
    · simp
  have h_log_two_nonneg : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set B : ℝ := 8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (peirce_condition W) : ℝ) *
    (2 * fr.H + 20 * Real.log (2 * N)) with b_def
  have sum_nonneg_2 : ∀ x : ℝ, x ≤ 2 * fr.H →
      8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (peirce_condition W) : ℝ) * (x + 20 * Real.log (2 * N)) ≤ B := by
    intro x hx
    rw [b_def]
    apply mul_le_mul_of_nonneg_left (by linarith)
    positivity
  have hB0 : 0 ≤ B := by
    rw [b_def]; unfold Frame.H; positivity
  have key := height_bound_via_three_sets (peirce_condition W) fr.frame_lambda_in_torsion_field (2 * N) (by omega) B hB0 ?_ ?_ ?_
  · have : Real.log ((2 * N : ℕ) : ℝ) = Real.log (2 * N) := by push_cast; rfl
    rw [this] at key
    refine le_trans key (le_of_eq ?_)
    rw [b_def]
    field_simp
    ring
  · intro s hs
    refine le_trans (h_weierstrass_bound K W N T hS fr s hs) (sum_nonneg_2 _ ?_)
    unfold Frame.H; linarith
  · intro s hs
    have hs' : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (peirce_condition W)) ∉ v.asIdeal ∧
        v.valuation (peirce_condition W) fr.frame_swap_01.frame_lambda_in_torsion_field < 1 := by
      intro v boolean_component_weight; rw [frame_dual_j_complement]; exact hs v boolean_component_weight
    refine le_trans (h_weierstrass_bound K W N T hS fr.frame_swap_01 s hs') (sum_nonneg_2 _ ?_)
    have h1 : weighted_sum_sieve_parameters_and_approximation fr.frame_swap_01.lam ≤ weighted_sum_sieve_parameters_and_approximation fr.lam + Real.log 2 := by
      rw [← frame_j_equals_lambda, ← frame_j_equals_lambda, frame_dual_j_complement]; exact one_minus_x_bound _
    unfold Frame.H; linarith
  · intro s hs
    have hs' : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (peirce_condition W)) ∉ v.asIdeal ∧
        v.valuation (peirce_condition W) fr.frame_swap_12.frame_lambda_in_torsion_field < 1 := by
      intro v boolean_component_weight; rw [frame_inverse_j]; exact hs v boolean_component_weight
    refine le_trans (h_weierstrass_bound K W N T hS fr.frame_swap_12 s hs') (sum_nonneg_2 _ ?_)
    have h1 : weighted_sum_sieve_parameters_and_approximation fr.frame_swap_12.lam = weighted_sum_sieve_parameters_and_approximation fr.lam := by
      rw [← frame_j_equals_lambda, ← frame_j_equals_lambda, frame_inverse_j]; exact naive_height_inv_eq _
    unfold Frame.H; linarith

end

end elliptic_torsion_conjecture.F.height_bound_via_valuations

namespace elliptic_torsion_conjecture.F.height_bound_via_valuations

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F NumberField IsDedekindDomain

noncomputable section

section section_hyp_2

variable {F : Type} [Field F] [NumberField F]

theorem valuation_eq_finite_place_eval (v : HeightOneSpectrum (𝓞 F)) (x : F) : Core.adic_abv_on_spectrum v x = (FinitePlace.mk v) x := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]

theorem valuation_lt_one_of_valuation_lt_one (v : HeightOneSpectrum (𝓞 F)) {x : F} (h : v.valuation F x < 1) :
    Core.adic_abv_on_spectrum v x < 1 := by
  have h1 := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) h
  rw [map_one] at h1
  show (NumberField.HeightOneSpectrum.adicAbv F v) x < 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem valuation_of_integer_coprime_eq_one (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (h : (m : 𝓞 F) ∉ v.asIdeal) :
    Core.adic_abv_on_spectrum v (m : F) = 1 := by
  have h1 : v.valuation F (m : F) = 1 := by
    have : (m : F) = algebraMap (𝓞 F) F (m : 𝓞 F) := by simp
    rw [this, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  show (NumberField.HeightOneSpectrum.adicAbv F v) (m : F) = 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def, h1, map_one]
  rfl

theorem sum_log_norm_bound_from_decay (s : Finset (HeightOneSpectrum (𝓞 F))) (γ : F) (hγ : γ ≠ 0) (c : ℝ)
    (hc : 0 < c) (h : ∀ v ∈ s, Core.adic_abv_on_spectrum v γ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c)) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (1 / c) * ((Module.finrank ℚ F : ℝ) * weighted_sum_sieve_parameters_and_approximation γ) := by
  have existence_special_eigenvector : ∀ v ∈ s, c * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      Real.log ((FinitePlace.mk v) γ)⁻¹ := by
    intro v boolean_component_weight
    have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
      have : Ideal.absNorm v.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
      exact_mod_cast Nat.pos_of_ne_zero this
    have hpos : 0 < (FinitePlace.mk v) γ := FinitePlace.pos_iff.mpr hγ
    have h1 := h v boolean_component_weight
    rw [valuation_eq_finite_place_eval] at h1
    rw [Real.log_inv]
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_rpow hN] at h2
    linarith
  have hsum : c * ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ v ∈ s, Real.log ((FinitePlace.mk v) γ)⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum existence_special_eigenvector
  have h_next_component : Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
    fun a b hab => FinitePlace.mk_eq_iff.mp hab
  have hG := elliptic_torsion_conjecture.G.finite_place_sum_le_log_height_height_bounds_and_derivations_2 F (s.map ⟨FinitePlace.mk, h_next_component⟩) γ
  rw [Finset.sum_map] at hG
  simp only [Function.Embedding.coeFn_mk] at hG
  rw [elliptic_torsion_conjecture.G.log_height_one_eq_degree_times] at hG
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

theorem sum_log_norm_bound_by_partition (s : Finset (HeightOneSpectrum (𝓞 F))) (D : Finset ℕ)
    (P : HeightOneSpectrum (𝓞 F) → ℕ → Prop) [∀ v a, Decidable (P v a)]
    (hP : ∀ v ∈ s, ∃ a ∈ D, P v a) (X : ℝ)
    (hX : ∀ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ X) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ D.card * X := by
  have h1 : ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v boolean_component_weight
    obtain ⟨a, ha, hPa⟩ := hP v boolean_component_weight
    have hnn : ∀ b ∈ D, 0 ≤ (if P v b then Real.log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
      intro b _; split_ifs
      · exact log_abs_norm_nonneg_dedekind_zeta_ideal_counts v
      · exact le_refl 0
    have := Finset.single_le_sum hnn ha
    simp only [hPa, if_true] at this
    exact this
  have h2 : ∑ a ∈ D, ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ _a ∈ D, X := Finset.sum_le_sum hX
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

end section_hyp_2

theorem divisor_count_bound_height_bound_via_valuations (N : ℕ) (hN : 0 < N) :
    (N.divisors.card : ℝ) ≤ 4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by
  have hu : 0 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have reduction_coordinate_height_dichotomy : ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = N := by
    have := Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 6) (Nat.cast_nonneg _) (by norm_num)
    rw [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] at this
    exact this
  have hG : (N.divisors.card : ℝ) ^ 3 ≤ 64 * N := by exact_mod_cast elliptic_torsion_conjecture.G.divisor_count_cubed_bound_instance N
  rw [← reduction_coordinate_height_dichotomy] at hG
  have : (N.divisors.card : ℝ) ^ 3 ≤ (4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2) ^ 3 := by
    calc (N.divisors.card : ℝ) ^ 3 ≤ 64 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 6 := hG
      _ = (4 * ((N : ℝ) ^ (1 / 6 : ℝ)) ^ 2) ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this

theorem elliptic_curve_height_bound_main
    (h_weierstrass_curve : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
      (T : triplet_structure W), torsion_valuation_setup W N T → ∀ fr : Frame W, ∀ v : HeightOneSpectrum (𝓞 (peirce_condition W)),
        Core.adic_abv_on_spectrum v (2 * (N : peirce_condition W)) = 1 → Core.adic_abv_on_spectrum v fr.frame_lambda_in_torsion_field < 1 →
        ∃ α : ℕ, α ∣ N ∧ ∃ hγ : V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T α) ∈ peirce_condition W,
          V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T α) ≠ 0 ∧
          Core.adic_abv_on_spectrum v (⟨V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T α), hγ⟩ : peirce_condition W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            weighted_sum_sieve_parameters_and_approximation (V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T α)) ≤ 2 * weighted_sum_sieve_parameters_and_approximation fr.lam + 20 * Real.log (2 * N))
    (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (T : triplet_structure W) (hS : torsion_valuation_setup W N T) (fr : Frame W) (s : Finset (HeightOneSpectrum (𝓞 (peirce_condition W))))
    (hs : ∀ v ∈ s, (((2 * N : ℕ) : ℕ) : 𝓞 (peirce_condition W)) ∉ v.asIdeal ∧ v.valuation (peirce_condition W) fr.frame_lambda_in_torsion_field < 1) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (peirce_condition W) : ℝ) *
        (2 * weighted_sum_sieve_parameters_and_approximation fr.lam + 20 * Real.log (2 * N)) := by
  classical
  have hN : 0 < N := hS.1
  set u : ℝ := (N : ℝ) ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have reduction_coordinate_height_dichotomy : u ^ 6 = N := by
    have := Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 6) (Nat.cast_nonneg _) (by norm_num)
    rw [show ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) by norm_num] at this
    exact this
  have hsq : Real.sqrt N = u ^ 3 := by
    rw [← reduction_coordinate_height_dichotomy, show u ^ 6 = (u ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hneg : (N : ℝ) ^ (-(1 / 6 : ℝ)) = u⁻¹ := by rw [Real.rpow_neg (Nat.cast_nonneg _)]
  have hd : (0 : ℝ) < Module.finrank ℚ (peirce_condition W) := by exact_mod_cast Module.finrank_pos
  set Y : ℝ := 2 * weighted_sum_sieve_parameters_and_approximation fr.lam + 20 * Real.log (2 * N) with hY
  set X : ℝ := (1 / (u ^ 3 / 2)) * ((Module.finrank ℚ (peirce_condition W) : ℝ) * Y) with hX
  let P : HeightOneSpectrum (𝓞 (peirce_condition W)) → ℕ → Prop := fun v α =>
    α ∣ N ∧ ∃ hγ : V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T α) ∈ peirce_condition W,
          V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T α) ≠ 0 ∧
          Core.adic_abv_on_spectrum v (⟨V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T α), hγ⟩ : peirce_condition W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            weighted_sum_sieve_parameters_and_approximation (V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T α)) ≤ 2 * weighted_sum_sieve_parameters_and_approximation fr.lam + 20 * Real.log (2 * N)
  have hP : ∀ v ∈ s, ∃ a ∈ N.divisors, P v a := by
    intro v boolean_component_weight
    have h_divisibility_4 : Core.adic_abv_on_spectrum v (2 * (N : peirce_condition W)) = 1 := by
      have := valuation_of_integer_coprime_eq_one v (2 * N) (hs v boolean_component_weight).1
      push_cast at this
      exact this
    obtain ⟨α, alpha_le_n, h_prod_bound⟩ := h_weierstrass_curve K W N T hS fr v h_divisibility_4 (valuation_lt_one_of_valuation_lt_one v (hs v boolean_component_weight).2)
    exact ⟨α, Nat.mem_divisors.mpr ⟨alpha_le_n, hN.ne'⟩, alpha_le_n, h_prod_bound⟩
  have h_witness_72 : ∀ a ∈ N.divisors,
      ∑ v ∈ s.filter (fun v => P v a), Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ X := by
    intro a _
    by_cases kernel_nonzero : (s.filter (fun v => P v a)).Nonempty
    · obtain ⟨v0, cons_le_sum_pairs⟩ := kernel_nonzero
      obtain ⟨_, hγ, h_diag_bound_2, _, hh⟩ := (Finset.mem_filter.mp cons_le_sum_pairs).2
      have teichmuller_ne_zero : (⟨V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T a), hγ⟩ : peirce_condition W) ≠ 0 := by
        intro h; apply h_diag_bound_2; exact congrArg Subtype.val h
      have hfb := sum_log_norm_bound_from_decay (s.filter (fun v => P v a)) ⟨V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T a), hγ⟩ teichmuller_ne_zero
        (u ^ 3 / 2) (by positivity) (by
          intro v boolean_component_weight
          obtain ⟨_, hγ', _, hb, _⟩ := (Finset.mem_filter.mp boolean_component_weight).2
          rw [← hsq]; exact hb)
      have hh' : weighted_sum_sieve_parameters_and_approximation (⟨V.indicator_nnreal_module_map_teichmuller fr.lam (fr.differential_matrix_data N T a), hγ⟩ : peirce_condition W) ≤ Y := by
        rw [← elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations (peirce_condition W) (AlgebraicClosure K) (algebraMap (peirce_condition W) (AlgebraicClosure K))]
        exact hh
      refine le_trans hfb ?_
      rw [hX]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hh' hd.le
    · rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero
      rw [kernel_nonzero, Finset.sum_empty, hX]
      have log_height_nonneg_2 : 0 ≤ Y := by
        have hh : 0 ≤ weighted_sum_sieve_parameters_and_approximation fr.lam := by
          rw [← frame_j_equals_lambda, weighted_sum_sieve_parameters_and_approximation]
          unfold NumberField.absLogHeight₁ NumberField.absMulHeight₁
          split_ifs with h
          · apply Real.log_nonneg
            exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
          · simp
        have : 0 ≤ Real.log (2 * N) :=
          Real.log_nonneg (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                              linarith)
        rw [hY]; positivity
      positivity
  have hg := sum_log_norm_bound_by_partition s N.divisors P hP X h_witness_72
  have ht := divisor_count_bound_height_bound_via_valuations N hN
  rw [← hu] at ht
  refine le_trans hg ?_
  have h_log_height_nonneg_3 : 0 ≤ X := by
    have := h_witness_72 1 (Nat.mem_divisors.mpr ⟨one_dvd N, hN.ne'⟩)
    exact le_trans (Finset.sum_nonneg (fun v _ => log_abs_norm_nonneg_dedekind_zeta_ideal_counts v)) this
  calc (N.divisors.card : ℝ) * X ≤ 4 * u ^ 2 * X := mul_le_mul_of_nonneg_right ht h_log_height_nonneg_3
    _ = 8 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (Module.finrank ℚ (peirce_condition W) : ℝ) * Y := by
      rw [hneg, hX]
      field_simp
      ring

end

end elliptic_torsion_conjecture.F.height_bound_via_valuations
