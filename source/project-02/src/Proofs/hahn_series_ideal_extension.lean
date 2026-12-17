import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

variable {R : Type} [CommRing R]

private def ideal_extension_to_hahn_series (J : Ideal R) : Ideal R⸨X⸩ where
  carrier := {y | bounded_support_step (J : Set R) y}
  add_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_add]
    exact J.add_mem (hx n) (hy n)
  zero_mem' n := by simp
  smul_mem' c y hy n := by
    rw [smul_eq_mul, HahnSeries.coeff_mul]
    exact J.sum_mem fun _ _ => J.mul_mem_left _ (hy _)

private theorem ideal_extension_membership_iff {J : Ideal R} {y : R⸨X⸩} : y ∈ ideal_extension_to_hahn_series J ↔ bounded_support_step (J : Set R) y :=
  Iff.rfl

private theorem ideal_extension_mul_in_product {I J : Ideal R} {x y : R⸨X⸩} (hx : x ∈ ideal_extension_to_hahn_series I)
    (hy : y ∈ ideal_extension_to_hahn_series J) : x * y ∈ ideal_extension_to_hahn_series (I * J) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_mul (hx _) (hy _)

private theorem coeff_negative_indices_finite (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem tsum_in_ideal {ι : Type*} {J : Ideal R} {f : ι → R} (hf : ∀ i, f i ∈ J) :
    ∑ᶠ i, f i ∈ J := by
  classical
  rw [finsum_def]
  split_ifs
  · exact J.sum_mem fun i _ => hf _
  · exact J.zero_mem

variable {g : ℕ}

private theorem coefficient_product_support_finite (C : step_function_structure_matrix_step_filtration_foundations R g) (i : ℕ) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))).Finite :=
  (coeff_negative_indices_finite y).subset fun _ hl => left_ne_zero_of_mul hl

private theorem cauchy_component_additive (C : step_function_structure_matrix_step_filtration_foundations R g) (i : ℕ) (x y : R⸨X⸩) :
    C.swap_properties i (x + y) = C.swap_properties i x + C.swap_properties i y := by
  unfold step_function_structure_matrix_step_filtration_foundations.swap_properties
  simp only [HahnSeries.coeff_add, add_mul]
  rw [finsum_add_distrib (coefficient_product_support_finite C i x) (coefficient_product_support_finite C i y)]
  ring

private theorem cauchy_component_smul (C : step_function_structure_matrix_step_filtration_foundations R g) (i : ℕ) (a : R) (y : R⸨X⸩) :
    C.swap_properties i (a • y) = a * C.swap_properties i y := by
  unfold step_function_structure_matrix_step_filtration_foundations.swap_properties
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  rw [← mul_finsum' _ _ (coefficient_product_support_finite C i y)]
  ring

private theorem coeff_map_in_ideal_jacobian_chart_compatibility_lifting (C : step_function_structure_matrix_step_filtration_foundations R g) (i : ℕ) {J : Ideal R} {y : R⸨X⸩} (hy : bounded_support_step (J : Set R) y) :
    C.swap_properties i y ∈ J := by
  unfold step_function_structure_matrix_step_filtration_foundations.swap_properties
  exact J.sub_mem (hy _) (tsum_in_ideal fun _ => J.mul_mem_right _ (hy _))

private def coeff_add_monoid_hom (C : step_function_structure_matrix_step_filtration_foundations R g) (i : ℕ) : R⸨X⸩ →+ R :=
  AddMonoidHom.mk' (C.swap_properties i) (cauchy_component_additive C i)

private theorem two_g_is_unit_hahn_series_coefficient_bounds (hg : 0 < g) (h : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hd : 2 * g ∣ small g :=
    Nat.dvd_factorial (by omega) ((by omega : 2 * g ≤ 4 * g + 2).trans (Nat.le_self_pow (by norm_num) _))
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) h

private theorem curve_f_j_coefficients_vanish_low (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) {h : ℕ} (hh : h < 2 * g) {n : ℤ}
    (hn : n ≤ -(2 * g : ℕ)) : (C.f h).coeff n = 0 := by
  by_cases sieve_nonzero_cond : h ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero h sieve_nonzero_cond]
    simp
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.cardinality_delta_norm_bounds := fun hi => by
    have := (hC.range i hi).2
    omega
  rw [hC.valuation_subring_span_decomposition h sieve_nonzero_cond i hi, ite_eq_right_iff.2 fun e => absurd e (by omega)]

private theorem valuation_bound_of_C_eval (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses)
    (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (b : Fin (2 * g) → R) : leading_term_at_k (2 * g) (C.snd_via_image b) := by
  have hsum : ∀ n ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun h _ => by
      rw [HahnSeries.coeff_smul, curve_f_j_coefficients_vanish_low C hC h.2 hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [step_function_structure_matrix_step_filtration_foundations.snd_via_image, HahnSeries.coeff_add, hsum _ le_rfl, h2g, HahnSeries.coeff_single_same, add_zero]
  · rw [step_function_structure_matrix_step_filtration_foundations.snd_via_image, HahnSeries.coeff_add, hsum _ hn.le, h2g, HahnSeries.coeff_single_of_ne hn.ne, add_zero]

private theorem lincomb_minus_single_in_ideal (C : step_function_structure_matrix_step_filtration_foundations R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) :
    C.snd_via_image b - single (-(2 * g : ℕ) : ℤ) 1 ∈ ideal_extension_to_hahn_series I := by
  rw [ideal_extension_membership_iff]
  intro n
  rw [step_function_structure_matrix_step_filtration_foundations.snd_via_image, h2g, add_sub_cancel_left, HahnSeries.coeff_sum]
  exact I.sum_mem fun h _ => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)

private theorem auto_diff_in_ideal (hS : main_structure_prop) (C : step_function_structure_matrix_step_filtration_foundations R g) (hg : 0 < g)
    (h_j_bound_5 : IsUnit (small g : R)) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) {I : Ideal R}
    {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism 1 Φ)
    (chosen_prop : Φ (C.snd_via_image b) = single (-(2 * g : ℕ) : ℤ) 1) (y : R⸨X⸩) : Φ y - y ∈ ideal_extension_to_hahn_series I := by
  classical
  set ρ := Ideal.Quotient.mk I
  obtain ⟨Φ', diagonalize_cover_result, quotient_rho_witness⟩ := (((hS.jacobian_groupoid_props R).2 1).2 Φ hΦ).2.2.1 (R ⧸ I) ρ
  rw [map_one] at diagonalize_cover_result
  have sieve_exists : (single (-(2 * g : ℕ) : ℤ) (1 : R)).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hy0 : (C.snd_via_image b).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← sieve_exists]
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using lincomb_minus_single_in_ideal C h2g hb n)
  have hmonic : leading_term_at_k (2 * g) ((C.snd_via_image b).map ρ) := by
    rw [hy0]
    refine ⟨HahnSeries.coeff_single_same _ _, fun n hn => HahnSeries.coeff_single_of_ne hn.ne⟩
  have hunit : IsUnit ((2 * g : ℕ) : R ⧸ I) := by
    have := (two_g_is_unit_hahn_series_coefficient_bounds hg h_j_bound_5).map ρ
    rwa [map_natCast] at this
  have hrefl : Φ' = AlgEquiv.refl :=
    (hS.root (R ⧸ I) (2 * g) ((C.snd_via_image b).map ρ) (by omega) hunit hmonic).unique
      ⟨diagonalize_cover_result, by rw [quotient_rho_witness, chosen_prop, sieve_exists]⟩ ⟨(hS.jacobian_groupoid_props (R ⧸ I)).1, hy0⟩
  have is_unit_preserved_under_ring_map : (Φ y).map ρ = y.map ρ := by rw [← quotient_rho_witness, hrefl]; rfl
  intro n
  have := congrArg (fun z : (R ⧸ I)⸨X⸩ => z.coeff n) is_unit_preserved_under_ring_map
  simp only [HahnSeries.map_coeff] at this
  simpa [HahnSeries.coeff_sub] using Ideal.Quotient.eq.1 this

private theorem unit_from_ideal_containment (C : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : ∀ y, Φ y - y ∈ ideal_extension_to_hahn_series I) : IsUnit (C.unnamed_integral_covering_and_lifting Φ C.cardinality_delta_norm_bounds) := by
  classical
  set ρ := Ideal.Quotient.mk I
  have hinf : {n : ℕ | n ∉ C.cardinality_delta_norm_bounds}.Infinite := C.cardinality_delta_norm_bounds.finite_toSet.infinite_compl
  have det_bound_divisibility : ρ (C.unnamed_integral_covering_and_lifting Φ C.cardinality_delta_norm_bounds) = ρ 1 := by
    unfold step_function_structure_matrix_step_filtration_foundations.unnamed_integral_covering_and_lifting
    rw [RingHom.map_det, map_one, ← Matrix.det_one (n := Fin g) (R := R ⧸ I)]
    congr 1
    ext a a'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have hm0 := hΦ (C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a)) (-(Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a' : ℤ))
    rw [HahnSeries.coeff_sub] at hm0
    have hm := Ideal.Quotient.eq.2 hm0
    rw [hm, hC.valuation_subring_span_decomposition _ (Nat.nth_mem_of_infinite hinf a) _ (Nat.nth_mem_of_infinite hinf a')]
    by_cases h : a = a'
    · subst h
      simp
    · have kernel_nonzero : Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a' ≠ Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a :=
        fun e => h (Fin.ext (Nat.nth_injective hinf e).symm)
      simp [kernel_nonzero, h]
  have hmem : C.unnamed_integral_covering_and_lifting Φ C.cardinality_delta_norm_bounds - 1 ∈ Ideal.jacobson ⊥ := hI (Ideal.Quotient.eq.1 det_bound_divisibility)
  simpa using Ideal.mem_jacobson_bot.1 hmem 1

private theorem coeff_diff_in_ideal (hS : main_structure_prop) (C C' : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (hC' : C'.good_hypotheses)
    (hr_intro : C'.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.matroid_isomorphism C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ ideal_extension_to_hahn_series I) (j : ℕ) (w : ℤ) : C'.c j w - C.c j w ∈ I := by
  classical
  set ρ := Ideal.Quotient.mk I
  have is_unit_preserved_under_ring_map : ∀ y : R⸨X⸩, (Φ y).map ρ = y.map ρ := fun y => by
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using hΦ y n)
  obtain ⟨hvalid, -, -, -, h_valid⟩ := (hS.ring_span_char R g C hC).2.2.2.2.2.1 (R ⧸ I) ρ
  have hvalid' := ((hS.ring_span_char R g C' hC').2.2.2.2.2.1 (R ⧸ I) ρ).1
  have h_intro_var_5 : graded_automorphism (Units.map (ρ : R →* R ⧸ I) 1) AlgEquiv.refl := by
    rw [map_one]
    exact (hS.jacobian_groupoid_props (R ⧸ I)).1
  have mv_poly_bounded := (h_valid C' 1 Φ AlgEquiv.refl hC' hiso h_intro_var_5 fun y => (is_unit_preserved_under_ring_map y).symm).2
  have h_ring_eq : (C'.map ρ).ring = (C.map ρ).ring := by
    rw [← mv_poly_bounded]
    ext z
    simp
  have heq := (hS.ring_span_char (R ⧸ I) g (C.map ρ) hvalid).2.2.1 (C'.map ρ) hvalid'
    (by simp only [step_function_structure_matrix_step_filtration_foundations.map, hr_intro]) h_ring_eq
  have := congrArg (fun D : step_function_structure_matrix_step_filtration_foundations (R ⧸ I) g => (D.f j).coeff (w - j)) heq
  simp only [step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map_coeff] at this
  exact Ideal.Quotient.eq.1 this

private theorem scalar_diff_in_ideal_sq (hS : main_structure_prop) (C : step_function_structure_matrix_step_filtration_foundations R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism 1 Φ)
    (phi_minus_id : ∀ y, Φ y - y ∈ ideal_extension_to_hahn_series I) (chosen_prop : Φ (C.snd_via_image b) = single (-(2 * g : ℕ) : ℤ) 1) :
    (2 * g : ℕ) • (Φ (single 1 1) - single 1 1) - single (2 * g + 1 : ℤ) 1 * ∑ h, b h • C.f h ∈
      ideal_extension_to_hahn_series (I ^ 2) := by
  set ε := Φ (single 1 1) - single 1 1
  set B := ∑ h, b h • C.f h
  set one_then_delta := LaurentSeries.derivative R (single (-(2 * g : ℕ) : ℤ) (1 : R))
  have hy0 : C.snd_via_image b = single (-(2 * g : ℕ) : ℤ) 1 + B := by rw [step_function_structure_matrix_step_filtration_foundations.snd_via_image, h2g]
  have morphism_evaluation_at_points := ((((hS.jacobian_groupoid_props R).2 1).2 Φ hΦ).2.2.2 I (phi_minus_id (single 1 1)) (C.snd_via_image b)).2
  rw [chosen_prop, hy0, map_add] at morphism_evaluation_at_points
  have hB : B ∈ ideal_extension_to_hahn_series I := (ideal_extension_to_hahn_series I).sum_mem fun h _ n => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)
  have hB' : LaurentSeries.derivative R B ∈ ideal_extension_to_hahn_series I := fun n => by
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
    exact zsmul_mem (hB _) _
  have h_eps_b_bound : ε * LaurentSeries.derivative R B ∈ ideal_extension_to_hahn_series (I ^ 2) := by
    rw [sq]
    exact ideal_extension_mul_in_product (phi_minus_id _) hB'
  have theorem_aux : single (2 * g + 1 : ℤ) 1 * one_then_delta = -((2 * g : ℕ) : R⸨X⸩) := by
    rw [← HahnSeries.single_zero_natCast, ← HahnSeries.single_neg]
    simp only [one_then_delta, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
      HahnSeries.single_mul_single, Ring.choose_one_right, one_mul]
    congr 1
    · congr 1
      push_cast
      ring
    · simp
  have key : (2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * B =
      single (2 * g + 1 : ℤ) 1 * (single (-(2 * g : ℕ) : ℤ) 1 - (single (-(2 * g : ℕ) : ℤ) 1 + B) -
        ε * (one_then_delta + LaurentSeries.derivative R B)) + single (2 * g + 1 : ℤ) 1 * (ε * LaurentSeries.derivative R B) := by
    rw [nsmul_eq_mul]
    linear_combination ε * theorem_aux
  rw [key]
  exact (ideal_extension_to_hahn_series (I ^ 2)).add_mem ((ideal_extension_to_hahn_series (I ^ 2)).mul_mem_left _ morphism_evaluation_at_points)
    ((ideal_extension_to_hahn_series (I ^ 2)).mul_mem_left _ h_eps_b_bound)

private theorem coeff_top_diff_in_ideal_sq (hS : main_structure_prop) (C C' : step_function_structure_matrix_step_filtration_foundations R g) (hC : C.good_hypotheses) (hC' : C'.good_hypotheses)
    (hr_intro : C'.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.matroid_isomorphism C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ ideal_extension_to_hahn_series I) (k : ℕ) :
    (C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) - C.swap_properties C.top (Φ (C.f k) - C.f k) ∈
      I ^ 2 := by
  set t := C.top
  set y := Φ (C.f k)
  have hfin : ∀ (x : R⸨X⸩) (e : ℕ → R), (Function.support fun l : ℕ => x.coeff (-(l : ℤ)) * e l).Finite :=
    fun x e => (coeff_negative_indices_finite x).subset fun l hl => left_ne_zero_of_mul hl
  have hy : y ∈ C'.ring := by
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩
  have exp_nilpotent_intertiner := ((hS.ring_span_char R g C' hC').1 y).1 hy
  have h_deg : y.coeff (-(t : ℤ)) = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    have hs : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • C'.f l).Finite :=
      (coeff_negative_indices_finite y).subset fun l hl h0 => hl (by simp only [h0, zero_smul])
    have := (HahnSeries.coeff.addMonoidHom (R := R) (-(t : ℤ))).map_finsum hs
    simp only [HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [← this, ← exp_nilpotent_intertiner]
  have hA : ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) = (C'.f k).coeff (-(t : ℤ)) := by
    rw [finsum_eq_single _ k]
    · by_cases hk : k ∈ C.cardinality_delta_norm_bounds
      · simp [hC.zero k hk, hC'.zero k (hr_intro ▸ hk)]
      · simp [hC.valuation_subring_span_decomposition k hk k hk]
    · intro l hl
      by_cases hlg : l ∈ C.cardinality_delta_norm_bounds
      · simp [hC'.zero l (hr_intro ▸ hlg)]
      by_cases hk : k ∈ C.cardinality_delta_norm_bounds
      · simp [hC.zero k hk]
      · simp [hC.valuation_subring_span_decomposition k hk l hlg, hl]
  have hdiff : ∀ l : ℕ, (C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ)) ∈ I := fun l => by
    have := coeff_diff_in_ideal hS C C' hC hC' hr_intro hiso hΦ l ((l : ℤ) - t)
    simpa only [step_function_structure_matrix_step_filtration_foundations.c, sub_sub_cancel_left] using this
  have h1 : ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) =
      ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) +
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_add_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by rw [HahnSeries.coeff_sub]; ring
  have h2 : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) =
      ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) -
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_sub_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by ring
  have hmem : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) *
      ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) ∈ I ^ 2 :=
    tsum_in_ideal fun l => by
      rw [sq]
      exact Ideal.mul_mem_mul (hΦ (C.f k) _) (hdiff l)
  have hE : (C'.f k).coeff (-(t : ℤ)) - (C.f k).coeff (-(t : ℤ)) - C.swap_properties t (y - C.f k) =
      -∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) := by
    unfold step_function_structure_matrix_step_filtration_foundations.swap_properties
    rw [HahnSeries.coeff_sub]
    linear_combination (-1 : R) * h_deg - h1 - hA + h2
  rw [hE]
  exact (I ^ 2).neg_mem hmem

theorem main_result_63 : jacobian_approximation_alias := by
  intro hS R _ g C I b hg h_j_bound_5 hC h2g hI h_b_in_ideal hypothesis_7
  obtain ⟨Φ, ⟨hΦ, chosen_prop⟩, -⟩ :=
    hS.root R (2 * g) (C.snd_via_image b) (by omega) (two_g_is_unit_hahn_series_coefficient_bounds hg h_j_bound_5) (valuation_bound_of_C_eval C hC h2g b)
  have phi_minus_id := auto_diff_in_ideal hS C hg h_j_bound_5 h2g h_b_in_ideal hΦ chosen_prop
  obtain ⟨C', hC', hr_intro, hiso⟩ :=
    (hS.move R g C 1 Φ C.cardinality_delta_norm_bounds hC hΦ ⟨hC.card, hC.range⟩).1 (unit_from_ideal_containment C hC hI phi_minus_id)
  refine ⟨C', ⟨hypothesis_7, hC', hr_intro, Φ, hiso, chosen_prop⟩, coeff_diff_in_ideal hS C C' hC hC' hr_intro hiso phi_minus_id, ?_⟩
  intro h _
  have htop : C'.top = C.top := by simp only [step_function_structure_matrix_step_filtration_foundations.top, hr_intro]
  set k := C.top + 2 * g - h
  set P := coeff_add_monoid_hom C C.top
  set ε := Φ (single 1 1) - single 1 1
  set d := LaurentSeries.derivative R (C.f k)
  have h1 := coeff_top_diff_in_ideal_sq hS C C' hC hC' hr_intro hiso phi_minus_id k
  have h2 := scalar_diff_in_ideal_sq hS C h2g h_b_in_ideal hΦ phi_minus_id chosen_prop
  have h3 : P (Φ (C.f k) - C.f k - ε * d) ∈ I ^ 2 :=
    coeff_map_in_ideal_jacobian_chart_compatibility_lifting C C.top ((((hS.jacobian_groupoid_props R).2 1).2 Φ hΦ).2.2.2 I (phi_minus_id (single 1 1)) (C.f k)).2
  have h4 : P (((2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * ∑ h', b h' • C.f h') * d) ∈ I ^ 2 :=
    coeff_map_in_ideal_jacobian_chart_compatibility_lifting C C.top ((ideal_extension_to_hahn_series (I ^ 2)).mul_mem_right d h2)
  have h5 : P (single (2 * g + 1 : ℤ) 1 * (∑ h', b h' • C.f h') * d) =
      ∑ h', b h' * C.swap_properties C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) := by
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [show single (2 * g + 1 : ℤ) 1 * (b h' • C.f h'.1) * d =
        b h' • (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) by
      rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul]; ring]
    exact cauchy_component_smul C C.top _ _
  rw [sub_mul, map_sub, smul_mul_assoc, map_nsmul, h5] at h4
  rw [map_sub] at h3
  have hP : ∀ y, P y = C.swap_properties C.top y := fun _ => rfl
  simp only [hP] at h1 h3 h4
  unfold step_function_structure_matrix_step_filtration_foundations.denominator_2
  rw [htop]
  have key : ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ))) -
      ∑ h', b h' * C.swap_properties C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) =
      ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) -
        C.swap_properties C.top (Φ (C.f k) - C.f k)) +
      ((2 * g : ℕ) : R) * (C.swap_properties C.top (Φ (C.f k) - C.f k) - C.swap_properties C.top (ε * d)) +
      ((2 * g : ℕ) • C.swap_properties C.top (ε * d) -
        ∑ h', b h' * C.swap_properties C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d)) := by
    rw [nsmul_eq_mul]
    ring
  rw [key]
  exact (I ^ 2).add_mem ((I ^ 2).add_mem ((I ^ 2).mul_mem_left _ h1) ((I ^ 2).mul_mem_left _ h3)) h4

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
