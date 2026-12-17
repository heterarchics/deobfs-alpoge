import Proofs.adic_valuation_chain
import Proofs.valuation_two_var_bound
import Proofs.coeff_integral_closure
import Proofs.valuation_ring_approximation_3
import Proofs.aeval_order_formula
import Proofs.valuation_root_existence
import Proofs.adjoin_valuation_approx
import Proofs.hahn_series_order_power
import Proofs.aeval_order_leading_coeff

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.coefficients_in_ring
open coefficient_bundle

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : step_function_structure_matrix_step_filtration_foundations O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

set_option maxHeartbeats 800000 in
theorem coeff_in_ring_from_cell_data (cells : pair_with_step_bound) (integral_covering_prop : integral_closure_property_integral_covering_and_lifting) (val_ev_dominated_by_const : integral_closure_condition_integral_closure_valuation_correspondence) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.good_hypotheses)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ leading_term_at_k j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      bivariate_vanishing_with_weighted_degree_bound j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ n, (Y (2 * g)).coeff n ∈ O := by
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
  by_contra hnot
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h_multilinear_eq : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have hLK : ∀ c : L, algebraMap L (FractionRing A) c = ι (algebraMap L A c) := fun c =>
    IsScalarTower.algebraMap_apply L A (FractionRing A) c
  have valuation_gt_one_x : 1 < V.valuation (ι (interval_submap (2 * g))) := by
    by_contra hle
    push Not at hle
    refine hnot fun n => ?_
    have := (hG _).1.mp ((V.valuation_le_one_iff _).mp hle) n
    rwa [y_in_z_set _ h2g] at this
  have h_relfinrank_eq : V.valuation (ι (interval_submap (2 * g + 1))) ^ (2 * g) = V.valuation (ι (interval_submap (2 * g))) ^ (2 * g + 1) :=
    complex_sign_to_zmod2 (2 * g) ⟨le_rfl, by omega⟩
  obtain ⟨G, h_q_2, h_root_eq_zero⟩ : ∃ G : MvPolynomial (Fin 2) L, (∀ m ∈ G.support,
      m 0 * (2 * g) + m 1 * (2 * g + 1) < 2 * g * (2 * g + 1) ∧
        V.valuation (algebraMap L (FractionRing A) (G.coeff m)) < 1) ∧
      ι (interval_submap (2 * g + 1)) ^ (2 * g) - ι (interval_submap (2 * g)) ^ (2 * g + 1) +
        MvPolynomial.eval ![ι (interval_submap (2 * g)), ι (interval_submap (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) = 0 := by
    obtain ⟨⟨hrel, hwt⟩, -, h_j_bound_5⟩ := hF (2 * g) ⟨le_rfl, by omega⟩
    refine ⟨F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1), fun m hm => ?_, ?_⟩
    · have hw := hwt m hm
      have h1 : m ≠ Finsupp.single 1 (2 * g) := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (2 * g + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : (F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1)).coeff m =
          (F (2 * g)).coeff m := by
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow,
          if_neg (Ne.symm h1), if_neg (Ne.symm h2), sub_zero, add_zero]
      rw [hc, hLK]
      exact hK1 _ (h_j_bound_5 m h1 h2)
    · have h_poly_coeff_nonneg : MvPolynomial.aeval ![interval_submap (2 * g), interval_submap (2 * g + 1)] (F (2 * g)) = 0 := by
        apply Subtype.ext
        have e := MvPolynomial.comp_aeval_apply ![interval_submap (2 * g), interval_submap (2 * g + 1)] A.val (F (2 * g))
        rw [Subalgebra.coe_val] at e
        rw [e, ZeroMemClass.coe_zero]
        have h_sum_elim_eq_2 : (fun i => ((![interval_submap (2 * g), interval_submap (2 * g + 1)] i : A) : L⸨X⸩)) = ![Y (2 * g), Y (2 * g + 1)] := by
          funext i
          fin_cases i
          · exact y_in_z_set _ h2g
          · exact y_in_z_set _ h_multilinear_eq
        rw [h_sum_elim_eq_2]
        exact hrel
      have hK0 : MvPolynomial.eval₂ (algebraMap L (FractionRing A)) ![ι (interval_submap (2 * g)), ι (interval_submap (2 * g + 1))]
          (F (2 * g)) = 0 := by
        have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![interval_submap (2 * g), interval_submap (2 * g + 1)] (F (2 * g))
        rw [← MvPolynomial.aeval_def, h_poly_coeff_nonneg, map_zero] at e
        have h_fun_eq_sum : (⇑ι ∘ ![interval_submap (2 * g), interval_submap (2 * g + 1)]) = ![ι (interval_submap (2 * g)), ι (interval_submap (2 * g + 1))] := by
          funext i
          fin_cases i <;> rfl
        rw [h_fun_eq_sum, ← IsScalarTower.algebraMap_eq] at e
        exact e.symm
      rw [MvPolynomial.eval_map]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  obtain ⟨w, hw0, hwv, hwz⟩ : ∃ w : L, w ≠ 0 ∧
      V.valuation (algebraMap L (FractionRing A) w) = V.valuation (ι (interval_submap (2 * g + 1))) ∧
      V.valuation (ι (interval_submap (2 * g + 1)) / algebraMap L (FractionRing A) w - 1) < 1 := by
    have kernel_nonzero : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), interval_submap j ≠ 0 := fun j hj h => by
      have e := (hY j hj).2.1
      rw [← y_in_z_set j hj, h] at e
      simp at e
    have hv1 : ∀ u : V, red u ≠ 0 → V.valuation (u : FractionRing A) = 1 := fun u hu =>
      le_antisymm ((V.valuation_le_one_iff _).mpr u.2) (not_lt.mp fun hlt => hu ((wronskian_valuation_bounds u).mpr hlt))
    have hsplit : ∀ (s : A) (a : L) (W : O⸨X⸩) (hW : W ∈ D.ring), (s : L⸨X⸩) = a • W.map O.subtype →
        s = algebraMap L A a * ⟨_, is_unit_preserved_under_ring_map W hW⟩ := fun s a W hW h => Subtype.ext (by
      change (s : L⸨X⸩) = algebraMap L L⸨X⸩ a * W.map O.subtype
      rw [h, orbit_separation, HahnSeries.C_mul_eq_smul])
    obtain ⟨a, Y₀, h_trace_mem, h_ya, hya⟩ := (hG _).2.2 (kernel_nonzero _ h2g)
    obtain ⟨b, Z₀, zero_set_exists, h_witness_57, hzb⟩ := (hG _).2.2 (kernel_nonzero _ h_multilinear_eq)
    obtain ⟨evaluate_y_over_D, hyh, hyr⟩ := (hG ⟨_, is_unit_preserved_under_ring_map _ h_trace_mem⟩).2.1 Y₀ h_trace_mem rfl
    obtain ⟨evaluate_over_D, h_house_bound_5, hzr⟩ := (hG ⟨_, is_unit_preserved_under_ring_map _ zero_set_exists⟩).2.1 Z₀ zero_set_exists rfl
    have h_val_eq_one_4 : V.valuation (evaluate_y_over_D : FractionRing A) = 1 := hv1 evaluate_y_over_D (by rw [hyr]; exact h_ya)
    have valuation_eq_one_3 : V.valuation (evaluate_over_D : FractionRing A) = 1 := hv1 evaluate_over_D (by rw [hzr]; exact h_witness_57)
    have unique_derivation_implies_homogeneous_irreducibility : ι (interval_submap (2 * g)) = algebraMap L (FractionRing A) a * evaluate_y_over_D := by
      rw [hsplit _ a Y₀ h_trace_mem hya, map_mul, hLK, hyh]
    have hzs : ι (interval_submap (2 * g + 1)) = algebraMap L (FractionRing A) b * evaluate_over_D := by
      rw [hsplit _ b Z₀ zero_set_exists hzb, map_mul, hLK, h_house_bound_5]
    have hva : V.valuation (ι (interval_submap (2 * g))) = V.valuation (algebraMap L (FractionRing A) a) := by
      rw [unique_derivation_implies_homogeneous_irreducibility, map_mul, h_val_eq_one_4, mul_one]
    have hvb : V.valuation (ι (interval_submap (2 * g + 1))) = V.valuation (algebraMap L (FractionRing A) b) := by
      rw [hzs, map_mul, valuation_eq_one_3, mul_one]
    have h_val_gt_one : 1 < V.valuation (algebraMap L (FractionRing A) a) := hva ▸ valuation_gt_one_x
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at h_val_gt_one
    have h_v_pos_2 : V.valuation (ι (interval_submap (2 * g))) ^ (2 * g + 1) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one valuation_gt_one_x))
    have hE : V.valuation (MvPolynomial.eval ![ι (interval_submap (2 * g)), ι (interval_submap (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A)))) < V.valuation (ι (interval_submap (2 * g))) ^ (2 * g + 1) := by
      rw [MvPolynomial.eval_eq']
      refine Valuation.map_sum_lt _ h_v_pos_2 fun m hm => ?_
      have hm' : m ∈ G.support := MvPolynomial.support_map_subset _ G hm
      obtain ⟨hw, hc⟩ := h_q_2 m hm'
      rw [Fin.prod_univ_two, MvPolynomial.coeff_map, map_mul, map_mul, map_pow, map_pow]
      have hle : V.valuation (ι (interval_submap (2 * g))) ^ m 0 * V.valuation (ι (interval_submap (2 * g + 1))) ^ m 1 ≤
          V.valuation (ι (interval_submap (2 * g))) ^ (2 * g + 1) := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by omega : 2 * g ≠ 0)).mp ?_
        calc (V.valuation (ι (interval_submap (2 * g))) ^ m 0 * V.valuation (ι (interval_submap (2 * g + 1))) ^ m 1) ^ (2 * g)
            = V.valuation (ι (interval_submap (2 * g))) ^ (m 0 * (2 * g)) *
                (V.valuation (ι (interval_submap (2 * g + 1))) ^ (2 * g)) ^ m 1 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m 1)]
          _ = V.valuation (ι (interval_submap (2 * g))) ^ (m 0 * (2 * g) + m 1 * (2 * g + 1)) := by
              rw [h_relfinrank_eq, ← pow_mul, ← pow_add, mul_comm (2 * g + 1)]
          _ ≤ V.valuation (ι (interval_submap (2 * g))) ^ (2 * g * (2 * g + 1)) := pow_le_pow_right' valuation_gt_one_x.le hw.le
          _ = (V.valuation (ι (interval_submap (2 * g))) ^ (2 * g + 1)) ^ (2 * g) := by
              rw [← pow_mul, Nat.mul_comm (2 * g + 1) (2 * g)]
      calc V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            (V.valuation (ι (interval_submap (2 * g))) ^ m 0 * V.valuation (ι (interval_submap (2 * g + 1))) ^ m 1)
          ≤ V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            V.valuation (ι (interval_submap (2 * g))) ^ (2 * g + 1) := by gcongr
        _ < 1 * V.valuation (ι (interval_submap (2 * g))) ^ (2 * g + 1) :=
            mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h_v_pos_2)
        _ = _ := one_mul _
    set α := algebraMap L (FractionRing A) a with hα
    set β := algebraMap L (FractionRing A) b with hβ
    have hα0 : α ≠ 0 := by rw [hα]; exact (map_ne_zero _).mpr ha0
    set c : L := b ^ (2 * g) / a ^ (2 * g + 1) with h_c_def_4
    have hγ : algebraMap L (FractionRing A) c = β ^ (2 * g) / α ^ (2 * g + 1) := by
      rw [h_c_def_4, map_div₀, map_pow, map_pow]
    have h_val_ne_zero_6 : V.valuation (algebraMap L (FractionRing A) c) = 1 := by
      rw [hγ, map_div₀, map_pow, map_pow, ← hvb, ← hva, h_relfinrank_eq, div_self h_v_pos_2]
    have c_choice_2 : c ∈ O := hK2 c (by rw [← hLK]; exact (V.valuation_le_one_iff _).mp h_val_ne_zero_6.le)
    obtain ⟨h_witness_62, term_wlbzty, h_gamma_bound_7⟩ := h_main_bound_4 ⟨c, c_choice_2⟩
    have hres : residue O ⟨c, c_choice_2⟩ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_gamma_bound_7
      have := (wronskian_valuation_bounds h_witness_62).mp h_gamma_bound_7
      rw [term_wlbzty, ← hLK, h_val_ne_zero_6] at this
      exact lt_irrefl _ this
    set ε := MvPolynomial.eval ![ι (interval_submap (2 * g)), ι (interval_submap (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A))) / α ^ (2 * g + 1) with set_eps
    have h_val_lt_one_7 : V.valuation ε < 1 := by
      rw [set_eps, map_div₀, map_pow, ← hva]
      exact (div_lt_one₀ (zero_lt_iff.mpr h_v_pos_2)).mpr hE
    have h_ball_subset_2 : ε ∈ V := (V.valuation_le_one_iff _).mp h_val_lt_one_7.le
    have h_nullstellensatz_eq : (h_witness_62 : FractionRing A) * (evaluate_over_D : FractionRing A) ^ (2 * g) - (evaluate_y_over_D : FractionRing A) ^ (2 * g + 1) + ε = 0 := by
      rw [term_wlbzty, ← hLK, hγ, set_eps]
      have h : (β * evaluate_over_D) ^ (2 * g) - (α * evaluate_y_over_D) ^ (2 * g + 1) + MvPolynomial.eval ![ι (interval_submap (2 * g)), ι (interval_submap (2 * g + 1))]
          (G.map (algebraMap L (FractionRing A))) = 0 := by
        rw [hα, hβ, ← unique_derivation_implies_homogeneous_irreducibility, ← hzs]; exact h_root_eq_zero
      have e : β ^ (2 * g) / α ^ (2 * g + 1) * (evaluate_over_D : FractionRing A) ^ (2 * g) - (evaluate_y_over_D : FractionRing A) ^ (2 * g + 1) +
          MvPolynomial.eval ![ι (interval_submap (2 * g)), ι (interval_submap (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) /
            α ^ (2 * g + 1) = ((β * evaluate_over_D) ^ (2 * g) - (α * evaluate_y_over_D) ^ (2 * g + 1) + MvPolynomial.eval
              ![ι (interval_submap (2 * g)), ι (interval_submap (2 * g + 1))] (G.map (algebraMap L (FractionRing A)))) / α ^ (2 * g + 1) := by
        field_simp
        ring
      rw [e, h, zero_div]
    obtain ⟨h_preimage_2, fraction_ring_preimage⟩ : ∃ e : V, (e : FractionRing A) = ε := ⟨⟨ε, h_ball_subset_2⟩, rfl⟩
    have h_poly_identity_2 : h_witness_62 * evaluate_over_D ^ (2 * g) - evaluate_y_over_D ^ (2 * g + 1) + h_preimage_2 = 0 := by
      apply Subtype.ext
      rw [← fraction_ring_preimage] at h_nullstellensatz_eq
      exact h_nullstellensatz_eq
    have h_red_zero : red h_preimage_2 = 0 := (wronskian_valuation_bounds _).mpr (by rw [fraction_ring_preimage]; exact h_val_lt_one_7)
    have heqR := congrArg red h_poly_identity_2
    rw [red.map_add, red.map_sub, red.map_mul, red.map_pow, red.map_pow, h_red_zero, h_gamma_bound_7, hyr, hzr, add_zero,
      red.map_zero, sub_eq_zero] at heqR
    have h_good_hypotheses_16 : (D.map (residue O)).good_hypotheses :=
      ((cells.height_with_iff.ring_span_char O g D hD).2.2.2.2.2.1 _ (residue O)).1
    have hB : ∀ x ∈ (D.map (residue O)).ring, (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) → x = 0 := by
      intro x hx hx0
      rw [((cells.height_with_iff.ring_span_char _ g _ h_good_hypotheses_16).1 x).mp hx]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rw [hx0 _ (by omega), zero_smul]
    have aeval_in_ring : ∀ W ∈ D.ring, W.map (residue O) ∈ (D.map (residue O)).ring := fun W hW =>
      ((cells.height_with_iff.ring_span_char O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W hW
    have order_lower_bound : -((2 * g : ℕ) : ℤ) < (Y₀.map (residue O)).order := by
      by_contra hle
      push Not at hle
      apply (HahnSeries.coeff_order_eq_zero.not.mpr h_ya)
      have h_deg : ∀ n : ℤ, a * (Y₀.coeff n : L) = (Y (2 * g)).coeff n := fun n => by
        have := congrArg (fun s : L⸨X⸩ => s.coeff n) hya
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul] at this
        rw [← y_in_z_set _ h2g]; exact this.symm
      set n := (Y₀.map (residue O)).order
      rw [HahnSeries.map_coeff]
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0 := (hY _ h2g).2.2 n (by exact_mod_cast hlt)
        rw [← h_deg n, mul_eq_zero] at h0
        have : Y₀.coeff n = 0 := Subtype.ext (h0.resolve_left ha0)
        rw [this, map_zero]
      · have h1 := (hY _ h2g).2.1
        rw [← heq] at h1
        rw [← h_deg] at h1
        have h_strict_witness : (Y₀.coeff n : L) = a⁻¹ := by
          field_simp
          rw [mul_comm]; exact h1
        obtain ⟨hn, aux_result, hnr⟩ := h_main_bound_4 (Y₀.coeff n)
        have h_valuation_bound_8 : V.valuation (hn : FractionRing A) < 1 := by
          rw [aux_result, ← hLK, h_strict_witness, map_inv₀, map_inv₀]
          exact inv_lt_one_of_one_lt₀ h_val_gt_one
        have := (wronskian_valuation_bounds hn).mpr h_valuation_bound_8
        rw [hnr] at this
        have := congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) this
        simpa using this
    obtain ⟨t, height_of_finite_family_nonneg, h_radial_scaling_diff⟩ := hahn_series_order.hahn_series_power_relation_implies_constant hg _ hB _ _ (aeval_in_ring Y₀ h_trace_mem) (aeval_in_ring Z₀ zero_set_exists)
      h_ya h_witness_57 order_lower_bound _ hres heqR.symm
    obtain ⟨t', ht'⟩ := IsLocalRing.residue_surjective t
    obtain ⟨h_exists_25, h_bound_90, imag_part_lower_bound⟩ := h_main_bound_4 t'
    have hτ1 : V.valuation (h_exists_25 : FractionRing A) = 1 := hv1 h_exists_25 (by
      rw [imag_part_lower_bound, ht']; exact fun h => height_of_finite_family_nonneg (by simpa using congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) h))
    have g_nonzero_tau : (h_exists_25 : FractionRing A) ≠ 0 := fun h => by rw [h, map_zero] at hτ1; exact zero_ne_one hτ1
    have beta_ne_zero : β ≠ 0 := fun h => by
      have := lt_of_lt_of_le zero_lt_one (independent_on_Z _ h_multilinear_eq)
      rw [hvb, h, map_zero] at this
      exact lt_irrefl _ this
    refine ⟨b * t', ?_, ?_, ?_⟩
    · have corollary_Q : b ≠ 0 := fun h => beta_ne_zero (by rw [hβ, h, map_zero])
      have h_t_prime_ne_zero : (t' : L) ≠ 0 := fun h => g_nonzero_tau (by rw [h_bound_90, ← hLK, h, map_zero])
      exact mul_ne_zero corollary_Q h_t_prime_ne_zero
    · rw [map_mul, map_mul, ← hβ, ← hvb, hLK t', ← h_bound_90, hτ1, mul_one]
    · have ratio_minus_one : ι (interval_submap (2 * g + 1)) / algebraMap L (FractionRing A) (b * t') - 1 =
          ((evaluate_over_D : FractionRing A) - h_exists_25) / h_exists_25 := by
        rw [hzs, map_mul, hLK t', ← h_bound_90, ← hβ]
        field_simp
      rw [ratio_minus_one, map_div₀, hτ1, div_one]
      have hd : red (evaluate_over_D - h_exists_25) = 0 := by
        rw [red.map_sub, hzr, imag_part_lower_bound, h_radial_scaling_diff, ht', sub_self]
      have := (wronskian_valuation_bounds _).mp hd
      exact this
  have h_is_unit_12 : V.valuation ((2 * g : ℕ) : FractionRing A) = 1 := by
    have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    have hu : IsUnit ((2 * g : ℕ) : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hs
    obtain ⟨u, hu'⟩ := hu
    have h_span_membership_3 : ∀ c : O, algebraMap L (FractionRing A) c ∈ V := fun c =>
      hLK c ▸ (hG _).1.mpr fun n => by
        change (algebraMap L L⸨X⸩ c).coeff n ∈ O
        rw [orbit_separation, HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs
        · exact c.2
        · exact O.zero_mem
    have e1 : ((2 * g : ℕ) : FractionRing A) = algebraMap L (FractionRing A) ((u : O) : L) := by
      rw [hu', SubringClass.coe_natCast, map_natCast]
    have h1 := (V.valuation_le_one_iff _).mpr (h_span_membership_3 u)
    have h2 := (V.valuation_le_one_iff _).mpr (h_span_membership_3 (u⁻¹ : Oˣ))
    have H_product_rule : V.valuation (algebraMap L (FractionRing A) ((u : O) : L)) *
        V.valuation (algebraMap L (FractionRing A) (((u⁻¹ : Oˣ) : O) : L)) = 1 := by
      rw [← map_mul, ← map_mul]
      have : ((u : O) : L) * (((u⁻¹ : Oˣ) : O) : L) = 1 := by
        rw [← MulMemClass.coe_mul]; simp
      simp [this]
    rw [e1]
    exact le_antisymm h1 (by
      by_contra hlt
      push Not at hlt
      have := mul_lt_one_of_lt_of_le hlt h2
      rw [H_product_rule] at this
      exact lt_irrefl _ this)
  have htop : IntermediateField.adjoin L {ι (interval_submap (2 * g)), ι (interval_submap (2 * g + 1))} = ⊤ :=
    aeval_order_and_independence.adjoin_theta_is_top cells hg (D.map O.subtype)
      ((cells.height_with_iff.ring_span_char O g D hD).2.2.2.2.2.1 _ O.subtype).1 (interval_submap (2 * g)) (interval_submap (2 * g + 1))
      (by rw [y_in_z_set _ h2g]; exact (hY _ h2g).2) (by rw [y_in_z_set _ h_multilinear_eq]; exact (hY _ h_multilinear_eq).2)
  have h_approx_bound_7 := approximation_by_adjoin.approximation_by_adjoin_2 integral_covering_prop V hg _ _ w hw0 G h_q_2 h_root_eq_zero
    (independent_on_Z _ h2g) (by rw [hwv, h_relfinrank_eq]) hwz h_is_unit_12 htop
  obtain ⟨z₀, hyz, hz_span, h_base_change_zero_2⟩ : ∃ z₀ : V, ι (interval_submap (2 * g)) ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} ∧
      red z₀ ∈ (D.map (residue O)).ring ∧ (red z₀).order < 0 := by
    set c₀ := (Y (2 * g)).coeff 0
    set x : A := interval_submap (2 * g) - algebraMap L A c₀ with h_x_def
    have hxval : (x : L⸨X⸩) = Y (2 * g) - HahnSeries.C c₀ := by
      rw [h_x_def, Subalgebra.coe_sub, y_in_z_set _ h2g]
      rw [← orbit_separation]; rfl
    have hx0 : x ≠ 0 := by
      intro hx
      have e := congrArg (fun s : A => (s : L⸨X⸩).coeff (-((2 * g : ℕ) : ℤ))) hx
      simp only [hxval, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, HahnSeries.coeff_sub, HahnSeries.C_apply,
        HahnSeries.coeff_single] at e
      rw [(hY _ h2g).2.1, if_neg (by omega)] at e
      simp at e
    obtain ⟨a₁, W₀, h_min_model, hWr, hxa⟩ := (hG x).2.2 hx0
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, is_unit_preserved_under_ring_map _ h_min_model⟩).2.1 W₀ h_min_model rfl
    refine ⟨h, ?_, ?_, ?_⟩
    · have hsplit : interval_submap (2 * g) = algebraMap L A a₁ * ⟨_, is_unit_preserved_under_ring_map _ h_min_model⟩ + algebraMap L A c₀ := by
        rw [← sub_eq_iff_eq_add, ← h_x_def]
        apply Subtype.ext
        change (x : L⸨X⸩) = algebraMap L L⸨X⸩ a₁ * W₀.map O.subtype
        rw [hxa, orbit_separation, HahnSeries.C_mul_eq_smul]
      rw [hsplit, map_add, map_mul, ← hLK, ← hLK, ← hh]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self L _)) (IntermediateField.algebraMap_mem _ _)
    · rw [hr]
      exact ((cells.height_with_iff.ring_span_char O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ h_min_model
    · rw [hr]
      have h_good_hypotheses_16 : (D.map (residue O)).good_hypotheses :=
        ((cells.height_with_iff.ring_span_char O g D hD).2.2.2.2.2.1 _ (residue O)).1
      have adjoin_membership : W₀.map (residue O) ∈ (D.map (residue O)).ring :=
        ((cells.height_with_iff.ring_span_char O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ h_min_model
      have exp_nilpotent_intertiner := ((cells.height_with_iff.ring_span_char _ g _ h_good_hypotheses_16).1 _).mp adjoin_membership
      have hc0 : (W₀.map (residue O)).coeff 0 = 0 := by
        have e : (x : L⸨X⸩).coeff 0 = 0 := by
          rw [hxval, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same]
          exact sub_self _
        rw [hxa] at e
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          exact hx0 (Subtype.ext (by rw [hxa, zero_smul]; rfl))
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul, mul_eq_zero, ha₁, false_or] at e
        simp only [HahnSeries.map_coeff]
        have : W₀.coeff 0 = 0 := Subtype.ext e
        rw [this, map_zero]
      by_contra hg_witness
      push Not at hg_witness
      apply hWr
      rw [exp_nilpotent_intertiner]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [Nat.cast_zero, neg_zero, hc0, zero_smul]
      · have : (W₀.map (residue O)).coeff (-(l : ℤ)) = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by omega) hg_witness)
        rw [this, zero_smul]
  have hO : ∀ c : L, algebraMap L (FractionRing A) c ∈ V ↔ c ∈ O := by
    intro c
    rw [hLK]
    refine ⟨hK2 c, fun hc => (hG _).1.mpr fun n => ?_⟩
    change (algebraMap L L⸨X⸩ c).coeff n ∈ O
    rw [orbit_separation, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs
    · exact hc
    · exact O.zero_mem
  have hρ : ∀ c : O, ∃ h : V, (h : FractionRing A) = algebraMap L (FractionRing A) c ∧
      red h = HahnSeries.C (residue O c) := by
    intro c
    obtain ⟨h, hh, hr⟩ := h_main_bound_4 c
    exact ⟨h, by rw [hh, hLK], hr⟩
  have h_ratio_in_oval := valuation_ring_reduction.exists_r_mu_bound O V red (residue O) wronskian_valuation_bounds hO hρ z₀ h_base_change_zero_2
  have h_filter_cond : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∃ P Q : Polynomial (ResidueField O), Q ≠ 0 ∧
      (D.map (residue O)).f j * Polynomial.aeval (red z₀) Q = Polynomial.aeval (red z₀) P := by
    intro j _
    have hmem : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, is_unit_preserved_under_ring_map _ hmem⟩).2.1 (D.f j) hmem rfl
    obtain ⟨q, hq, hqv⟩ := h_approx_bound_7 h h.2
    have hqV : q ∈ V := by
      have hd : (h : FractionRing A) - q ∈ V := (V.valuation_le_one_iff _).mp hqv.le
      have := V.sub_mem h.2 hd
      rwa [sub_sub_cancel] at this
    have hq' : q ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} :=
      (IntermediateField.adjoin_simple_le_iff.mpr hyz) hq
    obtain ⟨P, Q, hQ, hPQ⟩ := h_ratio_in_oval q hq' hqV
    refine ⟨P, Q, hQ, ?_⟩
    have hdiff : red (h - ⟨q, hqV⟩) = 0 := by
      rw [wronskian_valuation_bounds]
      exact hqv
    have e := red.map_sub h ⟨q, hqV⟩
    rw [hdiff] at e
    have red_eq : red h = red ⟨q, hqV⟩ := sub_eq_zero.mp e.symm
    rw [← hPQ, ← red_eq, hr]
    rfl
  obtain ⟨valuation_subring_matrix_transfer, product_manifold_block_decomposition, h_q_plus_one_bound, h1⟩ := h_filter_cond (2 * g) h2g
  obtain ⟨lie_adjoint_and_bilinear_forms, matrix_auxiliary_linear_relation_existence, card_lower_bound_3, h2⟩ := h_filter_cond (2 * g + 1) h_multilinear_eq
  have h_good_hypotheses_16 : (D.map (residue O)).good_hypotheses :=
    ((cells.height_with_iff.ring_span_char O g D hD).2.2.2.2.2.1 _ (residue O)).1
  have h_nat_degree_bound_3 := (cells.height_with_iff.ring_span_char _ g _ h_good_hypotheses_16).2.1
  have hm1 := valuation_properties_and_root_existence.order_k_iff_characterization.mp (h_nat_degree_bound_3 (2 * g) le_rfl)
  have exponential_inverse_for_level_two := valuation_properties_and_root_existence.order_k_iff_characterization.mp (h_nat_degree_bound_3 (2 * g + 1) (by omega))
  have hr_intro := ((cells.height_with_iff.h_order_valuation (ResidueField O) g (D.map (residue O)).ring).2
    (D.map (residue O)) h_good_hypotheses_16 rfl).2.1
  exact aeval_order_formula.no_two_elements_with_prescribed_orders hg _ hr_intro (red z₀) hz_span h_base_change_zero_2 _ _ hm1.1 exponential_inverse_for_level_two.1 hm1.2.1 exponential_inverse_for_level_two.2.1
    ⟨valuation_subring_matrix_transfer, product_manifold_block_decomposition, h_q_plus_one_bound, h1⟩ ⟨lie_adjoint_and_bilinear_forms, matrix_auxiliary_linear_relation_existence, card_lower_bound_3, h2⟩

theorem all_Y_coeffs_in_ring (cells : pair_with_step_bound) (integral_covering_prop : integral_closure_property_integral_covering_and_lifting) (val_ev_dominated_by_const : integral_closure_condition_integral_closure_valuation_correspondence) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.good_hypotheses)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ leading_term_at_k j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      bivariate_vanishing_with_weighted_degree_bound j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O :=
  coefficients_integrality.coefficients_in_integral_ring O D Y F cells val_ev_dominated_by_const hg hD hY hF
    (coeff_in_ring_from_cell_data O D Y F cells integral_covering_prop val_ev_dominated_by_const hg hs hD hY hF)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.coefficients_in_ring
