import Proofs.adelic_height_approximation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Height

namespace norm_and_height_monotonicity

open Module
open scoped NNReal

section Local
variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {W : Submodule Ω V}

theorem norm_decomposes_into_basis_elements (h : has_orthogonal_basis b ν W) {v : V} (frame_derivative_formula : v ∈ W) :
    ∃ (r : ℕ) (e : Fin r → V) (a : Fin r → Ω), orthogonal_basis b ν e ∧ ∑ i, a i • e i = v := by
  obtain ⟨r, e, hs, he⟩ := h
  rw [← hs] at frame_derivative_formula
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 frame_derivative_formula
  exact ⟨r, e, a, he, ha⟩

theorem norm_is_multiplicative_on_scalars (h : has_orthogonal_basis b ν W) {v : V} (frame_derivative_formula : v ∈ W) (c : Ω) : ν (c • v) = b c * ν v := by
  obtain ⟨r, e, a, he, rfl⟩ := norm_decomposes_into_basis_elements h frame_derivative_formula
  have h1 := he fun i => c * a i
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  rw [h1, he, NNReal.mul_finset_sup]
  simp only [map_mul]

theorem maps_to_zero (h : has_orthogonal_basis b ν W) {v : V} (frame_derivative_formula : v ∈ W) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨r, e, a, he, rfl⟩ := norm_decomposes_into_basis_elements h frame_derivative_formula
  rw [he] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hi := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    rw [h0] at hi
    exact b.zero_iff.1 (le_zero_iff.1 hi)
  simp [ha]

end Local

theorem is_antitone_norm_and_height_monotonicity {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : neg_log y ≤ neg_log x := by
  unfold neg_log
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem average_monotone {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hm : integral_valuation_structure L t)
    {φ ψ : ring_hom_data L t → ℝ} (hφ : finite_dg_structure φ) (hψ : finite_dg_structure ψ) (h : ∀ b, φ b ≤ ψ b) : step_mean φ ≤ step_mean ψ := by
  have hd : finite_dg_structure fun b => ψ b - φ b := hm.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have e : ψ = (fun b => ψ b - φ b) + φ := funext fun b => by simp
  rw [e, hm.integral_axioms_2.add _ _ hd hφ]
  have := hm.integral_axioms_2.nonneg _ hd fun b => sub_nonneg.2 (h b)
  linarith

end norm_and_height_monotonicity

open Module norm_and_height_monotonicity
open scoped NNReal

theorem height_main_existence : covering_slice_implies_linear_substitution := by
  unfold covering_slice_implies_linear_substitution adelic_height_approximation
  intro hA L Ω _ _ _ t ht V _ _ ν W l φ hW hl hφ
  have hm := hA.mean L Ω t ht
  have hd := hA.degree L Ω t ht V Ω Ω
  have h_total_degree_eq_d := hA.degree L Ω t ht Ω Ω Ω
  have h1 : (1 : Ω) ∈ W.map l := by
    obtain ⟨v, frame_derivative_formula, hlv⟩ := hl
    exact Submodule.mem_map.2 ⟨(l v)⁻¹ • v, W.smul_mem _ frame_derivative_formula, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]⟩
  have hq : ∀ b : ring_hom_data L t, ∃ v ∈ W, l v = 1 ∧ ν b v = derivation_quotient_rule_derivation_quotient_extension (ν b) l W 1 := fun b =>
    ((hA.norm Ω V Ω b.1).valuation_preserved_2 (ν b) l W (hW.1 b)).2 1 h1
  have h_prime_le_3 : ∀ (b : ring_hom_data L t) v, v ∈ W → l v ≠ 0 → derivation_quotient_rule_derivation_quotient_extension (ν b) l W 1 * b.1 (l v) ≤ ν b v := by
    intro b v frame_derivative_formula hlv
    have hb : b.1 (l v) ≠ 0 := fun h0 => hlv (b.1.zero_iff.1 h0)
    have hle : derivation_quotient_rule_derivation_quotient_extension (ν b) l W 1 ≤ ν b ((l v)⁻¹ • v) :=
      csInf_le (OrderBot.bddBelow _) ⟨_, W.smul_mem _ frame_derivative_formula, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv], rfl⟩
    rw [norm_is_multiplicative_on_scalars (hW.1 b) frame_derivative_formula, map_inv₀] at hle
    calc derivation_quotient_rule_derivation_quotient_extension (ν b) l W 1 * b.1 (l v) ≤ (b.1 (l v))⁻¹ * ν b v * b.1 (l v) := by gcongr
      _ = ν b v := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  have pos_power_term : ∀ b : ring_hom_data L t, 0 < derivation_quotient_rule_derivation_quotient_extension (ν b) l W 1 := fun b => by
    obtain ⟨v, frame_derivative_formula, hlv, he⟩ := hq b
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [← he] at h0
    have := maps_to_zero (hW.1 b) frame_derivative_formula h0
    simp [this] at hlv
  have valuation_bound_19 : ∀ b : ring_hom_data L t, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) → φ b ≤ derivation_quotient_rule_derivation_quotient_extension (ν b) l W 1 := by
    intro b h
    obtain ⟨v, frame_derivative_formula, hlv, he⟩ := hq b
    have := h v frame_derivative_formula
    rwa [hlv, map_one, one_mul, he] at this
  have h_restrict_le_phi : ∀ b : ring_hom_data L t, (∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) → derivation_quotient_rule_derivation_quotient_extension (ν b) l W 1 ≤ φ b := by
    rintro b ⟨v, frame_derivative_formula, hlv, bound_monotone_exponent⟩
    have hb : 0 < b.1 (l v) := pos_iff_ne_zero.2 fun h0 => hlv (b.1.zero_iff.1 h0)
    exact le_of_mul_le_mul_right ((h_prime_le_3 b v frame_derivative_formula hlv).trans (bound_monotone_exponent.trans_eq (mul_comm _ _))) hb
  have hQ := hd.derivation_quotient_well_defined_derivation_quotient_extension ν l W hW
  have has_deriv_at_smul_single := h_total_degree_eq_d.line (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) l W) (W.map l) 1 hQ.1 h1 one_ne_zero
  have htop : W.map l = Ω ∙ (1 : Ω) :=
    le_antisymm (fun x _ => Submodule.mem_span_singleton.2 ⟨x, by simp⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
  have total_coeff_degree : volume_of_submodule ν W - volume_of_submodule ν (W ⊓ LinearMap.ker l) = step_mean fun b => neg_log (derivation_quotient_rule_derivation_quotient_extension (ν b) l W 1) := by
    rw [← hQ.2, htop, has_deriv_at_smul_single.2]
    rfl
  refine ⟨fun h => ?_, fun hS => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e : (fun b => neg_log (φ b)) = fun b => neg_log (derivation_quotient_rule_derivation_quotient_extension (ν b) l W 1) :=
      funext fun b => congrArg neg_log (le_antisymm (valuation_bound_19 b (h b).1) (h_restrict_le_phi b (h b).2))
    rw [e]
    exact has_deriv_at_smul_single.1
  · rw [total_coeff_degree]
    exact average_monotone hm has_deriv_at_smul_single.1 hS fun b => is_antitone_norm_and_height_monotonicity (pos_iff_ne_zero.2 (hφ b)) (valuation_bound_19 b (h b))
  · rw [total_coeff_degree]
    exact average_monotone hm hS has_deriv_at_smul_single.1 fun b => is_antitone_norm_and_height_monotonicity (pos_power_term b) (h_restrict_le_phi b (h b))

end bounded_height_framework.reduced_basis_valuation.Height
