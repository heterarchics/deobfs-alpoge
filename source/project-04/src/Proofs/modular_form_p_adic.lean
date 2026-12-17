module
public import Proofs.torsion_bound_weierstrass
public import Proofs.modular_construction_holds
public import Proofs.cyclotomic_valuation
import all Proofs.sl2z_action_mod_p

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4


open UpperHalfPlane
open scoped MatrixGroups NNReal

theorem modular_form_p_adic_valuation_construction {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ K) (h_not_in_ideal_3 : v' ((6 * p : ℕ) : K) = 1)
    (τ₀ : ℍ) (hj : modular_j_invariant_ratio τ₀ ∈ K) (h_j_comp_u : v' ⟨_, hj⟩ = 1) (height_bound_5 : v' (⟨_, hj⟩ - 1728) = 1)
    (hξ : ∀ k a, scaled_weierstrass_triple k p a τ₀ ∈ K) (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), qexp_weakly_holomorphic p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₀ ≠ γ • τ₀) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • τ₀) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∀ τ : ℍ, (∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ (h₁ : scaled_weierstrass_triple 0 p a τ ∈ K)
        (h₂ : scaled_weierstrass_triple 0 p a τ₀ ∈ K), v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) →
        ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have det_bound := theta_function_sl2z_invariance
  have h_w_le_lift := theta_q_expansion_existence_instance
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have intermediate_field_element_is_algebraic : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have search_step_with_A : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have global_presentation_existence_conjecture_trivial : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    have h := h_not_in_ideal_3
    rw [e, map_mul] at h
    refine le_antisymm (by simpa using valuation_nat_le_one_valuation_height_bounds_5_2 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := h.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (valuation_nat_le_one_valuation_height_bounds_5_2 v' _)
  have h_in_z_a : ((power_of_twelve_p 0 p : ℂ))⁻¹ ∈ A := by
    have norm_bound_2 : v' ((power_of_twelve_p 0 p : ℕ) : K) = 1 := by
      have e : ((power_of_twelve_p 0 p : ℕ) : K) = 2 * ((6 * p : ℕ) : K) := by
        simp only [power_of_twelve_p, Fin.val_zero, zero_add, pow_one]
        push_cast
        ring
      rw [e, map_mul, global_presentation_existence_conjecture_trivial, h_not_in_ideal_3, mul_one]
    refine Subring.mem_map.2 ⟨((power_of_twelve_p 0 p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, norm_bound_2, inv_one]
    · simp
  have h_cyclo_subset : (cyclotomic_subring p : Set ℂ) ⊆ A := by
    have h_z_pow_eq : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    have z_in_closed_ball : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K :=
      hcyc _ (by unfold cyclotomic_subring; exact Subring.subset_closure (Set.mem_singleton _))
    have h_z_in_analytic : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine intermediate_field_element_is_algebraic z_in_closed_ball (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, z_in_closed_ball⟩ : K) ^ p = 1 := by
        ext
        simpa using h_z_pow_eq
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : cyclotomic_subring p ≤ A := by
      unfold cyclotomic_subring
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 h_z_in_analytic)
    exact hle
  have hermitian_matrix_eq : ∀ b : Fin 2 → ZMod p, scaled_weierstrass_triple 0 p b τ₀ ∈ A := fun b =>
    intermediate_field_element_is_algebraic (hξ 0 b) (eisenstein_value_valuation_le_one K v' hcyc h_not_in_ideal_3 τ₀ hj h_j_comp_u.le 0 b (hξ 0 b))
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → Fin 2 → ZMod p, ∀ i, e i = Pi.single i 1 := ⟨_, fun _ => rfl⟩
  have he0 : ∀ i, e i ≠ 0 := fun i h => (one_ne_zero (α := ZMod p)) (by simpa [he] using congrFun h i)
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin 2 × (Fin 2 → ZMod p)), ∀ ib, ib ∈ P ↔
      ib.2 ≠ 0 ∧ ib.2 ≠ e ib.1 ∧ ib.2 ≠ -e ib.1 :=
    ⟨Finset.univ.filter fun ib => ib.2 ≠ 0 ∧ ib.2 ≠ e ib.1 ∧ ib.2 ≠ -e ib.1,
      fun ib => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ ib ∈ P,
      (scaled_weierstrass_triple 0 p (e ib.1) z - scaled_weierstrass_triple 0 p ib.2 τ₀) ^ μ₀ := ⟨_, fun _ => rfl⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun ib _ => ?_
    have h := det_bound 0 p δ (e ib.1) z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have h_sum_elim_eq : (fun z => T (γ • z)) = fun z => ∏ ib ∈ P,
        (scaled_weierstrass_triple 0 p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e ib.1)) z -
          scaled_weierstrass_triple 0 p ib.2 τ₀) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun ib _ => by rw [equivariant_function_sl2_action det_bound _ γ]
    obtain ⟨B, φ, hφ, exp_nilpotent_intertiner⟩ := qexp_in_subring_finprod P _ fun ib _ =>
      (qexp_eisenstein_minus_const h_w_le_lift 0 A h_cyclo_subset h_in_z_a (sl2_int_mulVec_nonzero_valuation_height_bounds_5_2 γ⁻¹ (he0 ib.1))
        (hermitian_matrix_eq ib.2)).pow μ₀
    exact ⟨B, φ, h_sum_elim_eq ▸ exp_nilpotent_intertiner, fun n => search_step_with_A (hφ n)⟩
  · intro γ hγ
    obtain ⟨i, hmem⟩ : ∃ i : Fin 2,
        (i, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i)) ∈ P := by
      by_contra hno
      push Not at hno
      have hcol : ∀ i, ∃ s : ZMod p, s * s = 1 ∧
          (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i) = s • e i := by
        intro i
        have h := hno i
        rw [hP] at h
        simp only [not_and, not_not] at h
        by_cases h1 : (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i) = e i
        · exact ⟨1, mul_one 1, by rw [h1, one_smul]⟩
        · exact ⟨-1, by ring, by rw [h (sl2_int_mulVec_nonzero_valuation_height_bounds_5_2 _ (he0 i)) h1, neg_one_smul]⟩
      choose s hs hcol using hcol
      have h_p_divides : ∀ i j, ((γ⁻¹.1 j i : ℤ) : ZMod p) =
          s i * (Pi.single i 1 : Fin 2 → ZMod p) j := by
        intro i j
        have h := congrFun (hcol i) j
        simpa [he, Matrix.mulVec_single_one] using h
      have h_val_bound_13 := h_p_divides 0 0
      have height_zero_one_bound := h_p_divides 1 0
      have eval_sum_result := h_p_divides 0 1
      have hd_one_one := h_p_divides 1 1
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h_val_bound_13 height_zero_one_bound eval_sum_result hd_one_one
      have det_bound_divisibility := congrArg (Int.cast : ℤ → ZMod p) (γ.2.symm.trans (Matrix.det_fin_two γ.1))
      push_cast at det_bound_divisibility
      rw [h_val_bound_13, height_zero_one_bound, eval_sum_result, hd_one_one] at det_bound_divisibility
      have quad_eq_three_q : s 1 = s 0 := by linear_combination (-s 1) * hs 0 - s 0 * det_bound_divisibility
      have hN : γ.1.map ((↑) : ℤ → ZMod p) = s 0 • 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [h_val_bound_13, height_zero_one_bound, eval_sum_result, hd_one_one, quad_eq_three_q]
      rcases mul_self_eq_one_iff.1 (hs 0) with h1 | h1
      · exact hγ γ (by rw [hN, h1, one_smul]) rfl
      · refine hγ (-γ) ?_ (ModularGroup.SL_neg_smul γ τ₀)
        have hneg : (-γ).1.map ((↑) : ℤ → ZMod p) = -(γ.1.map ((↑) : ℤ → ZMod p)) := by
          ext a b
          simp [Matrix.SpecialLinearGroup.coe_neg]
        rw [hneg, hN, h1, neg_one_smul, neg_neg]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ ib ∈ P.erase
        (i, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i)),
        (scaled_weierstrass_triple 0 p (e ib.1) z - scaled_weierstrass_triple 0 p ib.2 τ₀) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (scaled_weierstrass_triple 0 p (e i) z - scaled_weierstrass_triple 0 p (e i) (γ • τ₀)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, equivariant_function_sl2_action det_bound _ γ (e i)]
    have h_transform_set : Continuous R := by
      have r_expression : R = fun z => ∏ ib ∈ P.erase (i, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec (e i)),
          (scaled_weierstrass_triple 0 p (e ib.1) z - scaled_weierstrass_triple 0 p ib.2 τ₀) ^ μ₀ := funext hR
      rw [r_expression]
      exact continuous_finsetProd _ fun ib _ =>
        ((eisenstein_meromorphic_diff h_w_le_lift _ (he0 ib.1)).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • τ₀ with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ :=
      mdiff_lipschitz_local (eisenstein_meromorphic_diff h_w_le_lift _ (he0 i)) z₀
    obtain ⟨ε₂, hε₂, h_approx_bound_7⟩ := Metric.continuous_iff.1 h_transform_set z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have moller_column_decomposition : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have modular_difference_expression_derivative : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have h_witness_19 : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := h_approx_bound_7 z modular_difference_expression_derivative
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖scaled_weierstrass_triple 0 p (e i) z - scaled_weierstrass_triple 0 p (e i) z₀‖ ≤ C₁ * r :=
      (hlip z moller_column_decomposition).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖scaled_weierstrass_triple 0 p (e i) z - scaled_weierstrass_triple 0 p (e i) z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_witness_19 (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · intro τ hτ
    have hfac : ∀ ib ∈ P, ∃ h : scaled_weierstrass_triple 0 p (e ib.1) τ - scaled_weierstrass_triple 0 p ib.2 τ₀ ∈ K,
        v' ⟨_, h⟩ = 1 := by
      intro ib hib
      obtain ⟨corollary_Q, hb1, hb2⟩ := (hP ib).1 hib
      obtain ⟨h₁, h₂, hlt⟩ := hτ (e ib.1) (he0 ib.1)
      have h₂' := hξ 0 ib.2
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e' : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := eisenstein_difference_valuation_eq_one K v' hcyc h_not_in_ideal_3 τ₀ hj h_j_comp_u height_bound_5 (e ib.1) ib.2
        (he0 _) corollary_Q (Ne.symm hb1) (fun h => hb2 (by rw [h, neg_neg])) h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e', v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun ib hib => K.pow_mem (hfac ib hib).1 _
    refine ⟨hTK, ?_⟩
    have e' : (⟨T τ, hTK⟩ : K) = ∏ ib ∈ P.attach, (⟨_, (hfac ib.1 ib.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun ib => (scaled_weierstrass_triple 0 p (e ib.1) τ -
        scaled_weierstrass_triple 0 p ib.2 τ₀) ^ μ₀)).symm
    rw [e', map_prod]
    exact Finset.prod_eq_one fun ib _ => by rw [map_pow, (hfac ib.1 ib.2).2, one_pow]

end valuation_height_bounds_4.entropy_structure
