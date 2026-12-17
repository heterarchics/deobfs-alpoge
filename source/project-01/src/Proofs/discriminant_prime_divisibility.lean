module
public import Proofs.valuation_power_conditions

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results
open Polynomial

public theorem discr_prime_divides_degree_or_base_valuation_subring_main_results : derivative_minpoly_valuation := by
  intro F E _ _ _ O s ε ϖ e hs hε he hϖ hunif gauss_theta_result h hh
  classical
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have h_remainder_12 : s ∈ O := by
    rw [← O.valuation_le_one_iff]
    by_contra hlt
    have := one_lt_pow₀ (lt_of_not_ge hlt) he0
    rw [← map_pow, hs, hε] at this
    exact lt_irrefl _ this
  let valuation_subring_2 : ValuationSubring F := O.comap (algebraMap F E)
  let φ : valuation_subring_2 →+* O := (algebraMap F E).restrict valuation_subring_2 O fun x hx => hx
  have hφ : ∀ a : valuation_subring_2, (φ a : E) = algebraMap F E a := fun a => rfl
  haveI : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have ha0 : (a : F) ≠ 0 := by
      intro h0
      have := congrArg (fun x : O => (x : E)) hb
      simp [hφ, h0] at this
    have hinv : (a : F)⁻¹ ∈ valuation_subring_2 := by
      show algebraMap F E (a : F)⁻¹ ∈ O
      have : (b : E) = algebraMap F E (a : F)⁻¹ := by
        have := congrArg (fun x : O => (x : E)) hb
        simp only [Subring.coe_mul, hφ, OneMemClass.coe_one] at this
        rw [map_inv₀]
        exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact this)
      rw [← this]; exact b.2
    have h1 : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha0)
    exact ⟨⟨a, ⟨_, hinv⟩, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  let ρ : IsLocalRing.ResidueField valuation_subring_2 →+* IsLocalRing.ResidueField O := IsLocalRing.ResidueField.map φ
  letI : Algebra (IsLocalRing.ResidueField valuation_subring_2) (IsLocalRing.ResidueField O) := ρ.toAlgebra
  let s' : O := ⟨s, h_remainder_12⟩
  let pointwise_subset_of_family_eq : IsLocalRing.ResidueField O := IsLocalRing.residue O s'
  have hρ : ∀ a : valuation_subring_2, ρ (IsLocalRing.residue valuation_subring_2 a) = IsLocalRing.residue O (φ a) := fun a =>
    IsLocalRing.ResidueField.map_residue φ a
  have h_main_bound_3 : ∀ p : valuation_subring_2[X], IsLocalRing.residue O (p.eval₂ φ s') = aeval pointwise_subset_of_family_eq (p.map (IsLocalRing.residue valuation_subring_2)) := by
    intro p
    rw [aeval_def, eval₂_map, Polynomial.hom_eval₂]
    congr 1
  have hlt : ∀ x : O, IsLocalRing.residue O x = 0 → O.valuation (x : E) < 1 := fun x hx =>
    (O.valuation_lt_one_iff x).mp ((IsLocalRing.residue_eq_zero_iff x).mp hx)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ x : O, IsLocalRing.residue O x ≠ 0 → O.valuation (x : E) = 1 := fun x hx => by
    by_contra kernel_nonzero
    exact hx ((IsLocalRing.residue_eq_zero_iff x).mpr ((O.valuation_lt_one_iff x).mpr
      (lt_of_le_of_ne (O.valuation_le_one x) kernel_nonzero)))
  have h_residue_nonzero : ∀ x : O, O.valuation (x : E) = 1 → IsLocalRing.residue O x ≠ 0 := fun x hx h0 => by
    have := hlt x h0
    rw [hx] at this
    exact lt_irrefl _ this
  let ε' : valuation_subring_2 := ⟨ε, (O.valuation_le_one_iff _).mp hε.le⟩
  let h_param_20 : valuation_subring_2 := ⟨ϖ, (O.valuation_le_one_iff _).mp hϖ.le⟩
  have quadratic_form_bound_by_rank : pointwise_subset_of_family_eq ^ e = ρ (IsLocalRing.residue valuation_subring_2 ε') := by
    rw [hρ, ← map_pow]
    congr 1
    exact Subtype.ext hs
  have hε0 : IsLocalRing.residue O (φ ε') ≠ 0 := h_residue_nonzero _ hε
  have h_eval_sum_ne_zero : pointwise_subset_of_family_eq ≠ 0 := by
    intro h0
    rw [h0, zero_pow he0, hρ] at quadratic_form_bound_by_rank
    exact hε0 quadratic_form_bound_by_rank.symm
  have hee : (e : IsLocalRing.ResidueField O) ≠ 0 := by
    have := h_residue_nonzero (e : O) (by simpa using he)
    simpa using this
  let P0 : (IsLocalRing.ResidueField valuation_subring_2)[X] := X ^ e - C (IsLocalRing.residue valuation_subring_2 ε')
  have hP0 : aeval pointwise_subset_of_family_eq P0 = 0 := by
    simp only [P0, map_sub, map_pow, aeval_X, aeval_C, RingHom.algebraMap_toAlgebra, quadratic_form_bound_by_rank, sub_self]
  have hint : IsIntegral (IsLocalRing.ResidueField valuation_subring_2) pointwise_subset_of_family_eq := ⟨P0, monic_X_pow_sub_C _ he0, hP0⟩
  obtain ⟨index_degree, diophantine_approximation_property_holds_integral_extension_auto⟩ := minpoly.dvd (IsLocalRing.ResidueField valuation_subring_2) pointwise_subset_of_family_eq hP0
  have h_ne_zero_4 : aeval pointwise_subset_of_family_eq index_degree ≠ 0 := by
    intro h0
    have hd := congrArg (fun p => aeval pointwise_subset_of_family_eq (derivative p)) diophantine_approximation_property_holds_integral_extension_auto
    simp only [P0, derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul, map_add, map_mul,
      minpoly.aeval, h0, mul_zero, zero_mul, add_zero, aeval_C, aeval_X_pow, map_natCast] at hd
    rcases mul_eq_zero.mp hd with h | h
    · exact hee h
    · exact h_eval_sum_ne_zero (pow_eq_zero_iff'.mp h).1
  have hsurj := Polynomial.map_surjective (IsLocalRing.residue valuation_subring_2) IsLocalRing.residue_surjective
  obtain ⟨g, hg⟩ := hsurj (minpoly (IsLocalRing.ResidueField valuation_subring_2) pointwise_subset_of_family_eq)
  obtain ⟨k, hk⟩ := hsurj index_degree
  have log_height_division_bound : ∀ d : valuation_subring_2[X], d.map (IsLocalRing.residue valuation_subring_2) = 0 → ∃ r, d = C h_param_20 * r := by
    intro d hd
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have h0 : IsLocalRing.residue valuation_subring_2 (d.coeff i) = 0 := by rw [← coeff_map, hd, coeff_zero]
    have hl : O.valuation (algebraMap F E (d.coeff i)) < 1 := hlt (φ (d.coeff i)) (by rw [← hρ, h0, map_zero])
    by_cases hp : ϖ = 0
    · have h_val_bound_12 : O.valuation (algebraMap F E (d.coeff i)) = 0 :=
        le_antisymm (by simpa [hp] using hunif _ hl) zero_le'
      have : ((d.coeff i : valuation_subring_2) : F) = 0 := by simpa using h_val_bound_12
      exact ⟨0, Subtype.ext (by simp [this])⟩
    · refine ⟨⟨(d.coeff i : F) / ϖ, ?_⟩, Subtype.ext ?_⟩
      · show algebraMap F E _ ∈ O
        rw [← O.valuation_le_one_iff, map_div₀, map_div₀]
        exact div_le_one_of_le₀ (hunif _ hl) zero_le'
      · show (d.coeff i : F) = ϖ * ((d.coeff i : F) / ϖ)
        rw [mul_div_cancel₀ _ hp]
  have f_eval_zero : (X ^ e - C ε' : valuation_subring_2[X]).eval₂ φ s' = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hs)
  have derivation_coefficient_uniqueness : ∀ n : ℕ, ∀ p : valuation_subring_2[X], ((p.eval₂ φ s' : O) : E) ≠ 0 →
      O.valuation (algebraMap F E ϖ) ^ n < O.valuation ((p.eval₂ φ s' : O) : E) →
        ∃ c : F, O.valuation ((p.eval₂ φ s' : O) : E) = O.valuation (algebraMap F E c) := by
    intro n
    induction n with
    | zero =>
      intro p _ hp
      rw [pow_zero] at hp
      exact absurd (O.valuation_le_one _) (not_le.mpr hp)
    | succ n ih =>
      intro p hp0 hp
      by_cases h1 : O.valuation ((p.eval₂ φ s' : O) : E) = 1
      · exact ⟨1, by rw [h1, map_one, map_one]⟩
      have hr0 : IsLocalRing.residue O (p.eval₂ φ s') = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr ((O.valuation_lt_one_iff _).mpr
          (lt_of_le_of_ne (O.valuation_le_one _) h1))
      have bounded_integral_power_and_root : aeval pointwise_subset_of_family_eq (p.map (IsLocalRing.residue valuation_subring_2)) = 0 := by rw [← h_main_bound_3]; exact hr0
      obtain ⟨field_hom_surjective_on_algebraic, hqb⟩ := minpoly.dvd (IsLocalRing.ResidueField valuation_subring_2) pointwise_subset_of_family_eq bounded_integral_power_and_root
      obtain ⟨q, hq⟩ := hsurj field_hom_surjective_on_algebraic
      obtain ⟨r, hr⟩ := log_height_division_bound (p - g * q) (by rw [Polynomial.map_sub, Polynomial.map_mul, hg, hq, ← hqb, sub_self])
      obtain ⟨j, hj⟩ := log_height_division_bound (X ^ e - C ε' - g * k) (by
        rw [Polynomial.map_sub, Polynomial.map_mul, hg, hk, ← diophantine_approximation_property_holds_integral_extension_auto]
        simp [P0])
      have e1 : p.eval₂ φ s' = g.eval₂ φ s' * q.eval₂ φ s' + φ h_param_20 * r.eval₂ φ s' := by
        have : p = g * q + C h_param_20 * r := by rw [← hr]; ring
        rw [this, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C]
      have e2 : (0 : O) = g.eval₂ φ s' * k.eval₂ φ s' + φ h_param_20 * j.eval₂ φ s' := by
        have : (X ^ e - C ε' : valuation_subring_2[X]) = g * k + C h_param_20 * j := by rw [← hj]; ring
        rw [← f_eval_zero, this, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C]
      have from_membership : O.valuation ((k.eval₂ φ s' : O) : E) = 1 := house_one_le_one_house_function_and_theta_polynomials _ (by rw [h_main_bound_3, hk]; exact h_ne_zero_4)
      have phi_preserves_sum_condition : k.eval₂ φ s' * p.eval₂ φ s' = φ h_param_20 * (k * r - q * j).eval₂ φ s' := by
        rw [eval₂_sub, eval₂_mul, eval₂_mul]
        linear_combination (k.eval₂ φ s') * e1 - (q.eval₂ φ s') * e2
      have h_projection_2 : O.valuation ((p.eval₂ φ s' : O) : E) =
          O.valuation (algebraMap F E ϖ) * O.valuation (((k * r - q * j).eval₂ φ s' : O) : E) := by
        have := congrArg (fun x : O => O.valuation (x : E)) phi_preserves_sum_condition
        simp only [MulMemClass.coe_mul, map_mul, from_membership, one_mul] at this
        exact this
      have h_w_nonneg : O.valuation (algebraMap F E ϖ) ≠ 0 := fun h0 =>
        hp0 ((Valuation.zero_iff _).mp (by rw [h_projection_2, h0, zero_mul]))
      have h_eval_ne_zero_4 : (((k * r - q * j).eval₂ φ s' : O) : E) ≠ 0 := fun h0 =>
        hp0 ((Valuation.zero_iff _).mp (by rw [h_projection_2, h0, map_zero, mul_zero]))
      have hlt' : O.valuation (algebraMap F E ϖ) ^ n < O.valuation (((k * r - q * j).eval₂ φ s' : O) : E) := by
        rw [h_projection_2, pow_succ, mul_comm (O.valuation (algebraMap F E ϖ))] at hp
        exact (mul_lt_mul_iff_of_pos_right (zero_lt_iff.mpr h_w_nonneg)).mp hp
      obtain ⟨c, hc⟩ := ih _ h_eval_ne_zero_4 hlt'
      exact ⟨ϖ * c, by rw [h_projection_2, hc, map_mul, map_mul]⟩
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; simp at hh
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hmax⟩ := h.support.exists_max_image (fun i => O.valuation (algebraMap F E (h.coeff i)))
    (Polynomial.nonempty_support_iff.mpr height_bound_with_discriminant_height_and_lattice_definitions)
  have hc0 : h.coeff i0 ≠ 0 := mem_support_iff.mp kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hcoeff : ∀ i, O.valuation (algebraMap F E ((h.coeff i0)⁻¹ * h.coeff i)) ≤ 1 := by
    intro i
    by_cases hi : i ∈ h.support
    · rw [map_mul, map_mul, map_inv₀, map_inv₀, ← div_eq_inv_mul]
      exact div_le_one_of_le₀ (hmax i hi) zero_le'
    · rw [notMem_support_iff.mp hi, mul_zero, map_zero, map_zero]
      exact zero_le'
  have hlift : C (h.coeff i0)⁻¹ * h ∈ lifts valuation_subring_2.subtype := (lifts_iff_coeff_lifts _).mpr fun n =>
    ⟨⟨(C (h.coeff i0)⁻¹ * h).coeff n, show algebraMap F E _ ∈ O from
      (O.valuation_le_one_iff _).mp (by rw [coeff_C_mul]; exact hcoeff n)⟩, rfl⟩
  obtain ⟨p, hp⟩ := (mem_lifts _).mp hlift
  have h_eval_eq_6 : ((p.eval₂ φ s' : O) : E) = algebraMap F E (h.coeff i0)⁻¹ * aeval s h := by
    have h1 : ((p.eval₂ φ s' : O) : E) = p.eval₂ ((algebraMap F E).comp valuation_subring_2.subtype) s := by
      rw [show ((p.eval₂ φ s' : O) : E) = O.subtype (p.eval₂ φ s') from rfl, Polynomial.hom_eval₂]
      rfl
    rw [h1, ← eval₂_map, hp, aeval_def, eval₂_mul, eval₂_C]
  have kernel_nonzero : ((p.eval₂ φ s' : O) : E) ≠ 0 := by
    rw [h_eval_eq_6]
    exact mul_ne_zero (by simpa using hc0) hh
  obtain ⟨n, hn⟩ := gauss_theta_result _ kernel_nonzero
  obtain ⟨c', hc'⟩ := derivation_coefficient_uniqueness n p kernel_nonzero hn
  refine ⟨h.coeff i0 * c', ?_⟩
  have : aeval s h = algebraMap F E (h.coeff i0) * ((p.eval₂ φ s' : O) : E) := by
    rw [h_eval_eq_6, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  rw [this, map_mul, hc', map_mul, map_mul]

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results
