import Proofs.adic_valuation_chain
import Proofs.valuation_two_var_bound

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.coefficients_integrality
open coefficient_bundle

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : step_function_structure_matrix_step_filtration_foundations O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

theorem coefficients_in_integral_ring (cells : pair_with_step_bound) (val_ev_dominated_by_const : integral_closure_condition_integral_closure_valuation_correspondence) (hg : 0 < g) (hD : D.good_hypotheses)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ leading_term_at_k j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      bivariate_vanishing_with_weighted_degree_bound j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1)
    (h0 : ∀ n, (Y (2 * g)).coeff n ∈ O) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O := by
  classical
  set A := (D.map O.subtype).ring with hA
  obtain ⟨V, red, wronskian_valuation_bounds, hG⟩ := val_ev_dominated_by_const L (FractionRing A) O g D hD
  set ι : A →+* FractionRing A := algebraMap A (FractionRing A) with hι
  have is_unit_preserved_under_ring_map : ∀ y ∈ D.ring, y.map O.subtype ∈ A := fun y hy =>
    ((cells.height_with_iff.ring_span_char O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1 y hy
  have orbit_separation : ∀ c : L, algebraMap L L⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have h_param_scheme : ∀ c : O, algebraMap O O⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have hK2 : ∀ c : L, ι (algebraMap L A c) ∈ V → c ∈ O := by
    intro c hc
    have := ((hG (algebraMap L A c)).1.mp hc) 0
    change (algebraMap L L⸨X⸩ c).coeff 0 ∈ O at this
    rwa [orbit_separation, HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
  have h_main_bound_4 : ∀ c : O, ∃ h : V, (h : FractionRing A) = ι (algebraMap L A c) ∧ red h = HahnSeries.C (residue O c) := by
    intro c
    have hmem : HahnSeries.C c ∈ D.ring := h_param_scheme c ▸ D.ring.algebraMap_mem c
    obtain ⟨h, hh, hr⟩ := (hG (algebraMap L A c)).2.1 (HahnSeries.C c) hmem (by
      change (HahnSeries.C c).map O.subtype = algebraMap L L⸨X⸩ c
      rw [HahnSeries.map_C, orbit_separation]; rfl)
    exact ⟨h, hh, by rw [hr, HahnSeries.map_C]⟩
  have hK1 : ∀ c : L, O.valuation c < 1 → V.valuation (ι (algebraMap L A c)) < 1 := by
    intro c hc
    have c_choice_2 : c ∈ O := (O.valuation_le_one_iff c).mp hc.le
    have hm : (⟨c, c_choice_2⟩ : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff ⟨c, c_choice_2⟩).mpr hc
    obtain ⟨h, hh, hr⟩ := h_main_bound_4 ⟨c, c_choice_2⟩
    rw [(residue_eq_zero_iff _).mpr hm, map_zero] at hr
    rw [← hh]
    exact (wronskian_valuation_bounds h).mp hr
  have hM : ∀ y : A, ∀ n, (y : L⸨X⸩).coeff n = 1 → 1 ≤ V.valuation (ι y) := by
    intro y n hn
    have hy0 : y ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨a, y₀, hy₀, hr0, hya⟩ := (hG y).2.2 hy0
    set a_unit_element : A := ⟨y₀.map O.subtype, is_unit_preserved_under_ring_map y₀ hy₀⟩
    have hsplit : y = algebraMap L A a * a_unit_element := by
      apply Subtype.ext
      change (y : L⸨X⸩) = algebraMap L L⸨X⸩ a * y₀.map O.subtype
      rw [hya, orbit_separation, HahnSeries.C_mul_eq_smul]
    have cons_le_sum_pairs : V.valuation (ι a_unit_element) = 1 := by
      have opaque_X_property_from_group_data : ι a_unit_element ∈ V := (hG a_unit_element).1.mpr fun m => by
        change (y₀.map O.subtype).coeff m ∈ O
        simp [HahnSeries.map_coeff]
      obtain ⟨h, hh, hr⟩ := (hG a_unit_element).2.1 y₀ hy₀ rfl
      refine le_antisymm ((V.valuation_le_one_iff _).mpr opaque_X_property_from_group_data) ?_
      rw [← hh]
      exact not_lt.mp fun hlt => hr0 (hr ▸ (wronskian_valuation_bounds h).mpr hlt)
    rw [hsplit, map_mul, map_mul, cons_le_sum_pairs, mul_one]
    by_contra hlt
    push Not at hlt
    have h_aeval_integral : a ∈ O := hK2 a ((V.valuation_le_one_iff _).mp hlt.le)
    obtain ⟨h, hh, hr⟩ := h_main_bound_4 ⟨a, h_aeval_integral⟩
    have hz : red h = 0 := (wronskian_valuation_bounds h).mpr (hh ▸ hlt)
    rw [hz] at hr
    have hres : residue O ⟨a, h_aeval_integral⟩ = 0 := by
      have := congrArg (fun x : (ResidueField O)⸨X⸩ => x.coeff 0) hr
      simpa using this.symm
    have hm : (⟨a, h_aeval_integral⟩ : O) ∈ maximalIdeal O := (residue_eq_zero_iff _).mp hres
    have h_deg : (⟨a, h_aeval_integral⟩ : O) * y₀.coeff n = 1 := by
      apply Subtype.ext
      have := hn
      rw [hya] at this
      simpa [HahnSeries.map_coeff] using this
    exact (mem_maximalIdeal _).mp hm ⟨⟨_, _, h_deg, by rw [mul_comm]; exact h_deg⟩, rfl⟩
  let interval_submap : ℕ → A := fun j => if h : j ∈ Set.Icc (2 * g) (4 * g + 1) then ⟨Y j, (hY j h).1⟩ else 0
  have y_in_z_set : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ((interval_submap j : A) : L⸨X⸩) = Y j := fun j hj => by
    simp only [interval_submap]
    split_ifs
    rfl
  have independent_on_Z : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), 1 ≤ V.valuation (ι (interval_submap j)) := fun j hj =>
    hM (interval_submap j) (-(j : ℤ)) (by rw [y_in_z_set j hj]; exact (hY j hj).2.1)
  have complex_sign_to_zmod2 : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      V.valuation (ι (interval_submap (j + 1))) ^ j = V.valuation (ι (interval_submap j)) ^ (j + 1) := by
    intro j hj
    obtain ⟨h_val_lt_one_3, h_j_eq_comp⟩ := hj
    have hj0 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨h_val_lt_one_3, by omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    obtain ⟨⟨hrel, hwt⟩, -, h_j_bound_5⟩ := hF j ⟨h_val_lt_one_3, h_j_eq_comp⟩
    set φ : L →+* FractionRing A := ι.comp (algebraMap L A) with hφ
    set H : MvPolynomial (Fin 2) L := F j - MvPolynomial.X 1 ^ j + MvPolynomial.X 0 ^ (j + 1) with hH
    have h_poly_coeff_nonneg : MvPolynomial.aeval ![interval_submap j, interval_submap (j + 1)] (F j) = 0 := by
      apply Subtype.ext
      have e := MvPolynomial.comp_aeval_apply ![interval_submap j, interval_submap (j + 1)] A.val (F j)
      rw [Subalgebra.coe_val] at e
      rw [e, ZeroMemClass.coe_zero]
      have h_sum_elim_eq_2 : (fun i => ((![interval_submap j, interval_submap (j + 1)] i : A) : L⸨X⸩)) = ![Y j, Y (j + 1)] := by
        funext i
        fin_cases i
        · exact y_in_z_set j hj0
        · exact y_in_z_set (j + 1) hj1
      rw [h_sum_elim_eq_2]
      exact hrel
    have hK0 : MvPolynomial.eval₂ φ ![ι (interval_submap j), ι (interval_submap (j + 1))] (F j) = 0 := by
      have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![interval_submap j, interval_submap (j + 1)] (F j)
      rw [← MvPolynomial.aeval_def, h_poly_coeff_nonneg, map_zero] at e
      have h_fun_eq_sum : (⇑ι ∘ ![interval_submap j, interval_submap (j + 1)]) = ![ι (interval_submap j), ι (interval_submap (j + 1))] := by
        funext i
        fin_cases i <;> rfl
      rw [h_fun_eq_sum] at e
      exact e.symm
    refine valuation_bound_inequalities.valuation_power_equality V.valuation (by omega) (by omega) (ι (interval_submap j)) (ι (interval_submap (j + 1)))
      (independent_on_Z j hj0) (independent_on_Z (j + 1) hj1) (H.map φ) (fun m hm => ?_) ?_
    · have hm' : m ∈ H.support := MvPolynomial.support_map_subset φ H hm
      have hw := hwt m hm'
      have h1 : m ≠ Finsupp.single 1 j := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (j + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : H.coeff m = (F j).coeff m := by
        have h2' : ¬(Finsupp.single 0 j + Finsupp.single 0 1 = m) := by
          rw [← Finsupp.single_add]; exact Ne.symm h2
        simp [hH, MvPolynomial.coeff_X_pow, Ne.symm h1, h2']
      rw [MvPolynomial.coeff_map, hc]
      exact hK1 _ (h_j_bound_5 m h1 h2)
    · rw [MvPolynomial.eval_map, hH]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  have house_one_le_one_house_function_and_theta_polynomials : ∀ t ≤ 2 * g + 1, V.valuation (ι (interval_submap (2 * g + t))) = 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hj : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((hG (interval_submap (2 * g))).1.mpr ?_)) (independent_on_Z _ hj)
      intro n; rw [y_in_z_set _ hj]; exact h0 n
    | succ t ih =>
      intro ht
      have h := complex_sign_to_zmod2 (2 * g + t) ⟨by omega, by omega⟩
      rw [ih (by omega), one_pow] at h
      have hpos : 2 * g + t ≠ 0 := by omega
      show V.valuation (ι (interval_submap (2 * g + t + 1))) = 1
      refine le_antisymm ?_ ?_
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
  intro j hj n
  obtain ⟨h_val_lt_one_3, h_j_eq_comp⟩ := hj
  have e : j = 2 * g + (j - 2 * g) := by omega
  have frame_derivative_formula := house_one_le_one_house_function_and_theta_polynomials (j - 2 * g) (by omega)
  rw [← e] at frame_derivative_formula
  have opaque_X_property_from_group_data : ι (interval_submap j) ∈ V := (V.valuation_le_one_iff _).mp frame_derivative_formula.le
  have := (hG (interval_submap j)).1.mp opaque_X_property_from_group_data n
  rwa [y_in_z_set j ⟨h_val_lt_one_3, h_j_eq_comp⟩] at this

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.coefficients_integrality
