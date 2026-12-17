module
public import Proofs.derivation_valuation_norm_criterion

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Polynomial

def comap_valuation_subring_image {L' K : Type} [Field L'] [Field K] [Algebra L' K]
    (F : IntermediateField L' K) (O : ValuationSubring K) : Set K :=
  Set.range fun a : O.comap (algebraMap F K) => ((a : F) : K)

def ramification_property_statement : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∃ (h : F[X]) (ω ϖ w : K) (π : F) (e : ℕ), h.Monic ∧ (∀ i, ((h.coeff i : F) : K) ∈ O) ∧
      ω ∈ O ∧ aeval ω h = 0 ∧ aeval ω (derivative h) ≠ 0 ∧ (aeval ω (derivative h))⁻¹ ∈ O ∧
      (π : K) ∈ O ∧ π ≠ 0 ∧ ϖ ∈ O ∧ ¬ l ∣ e ∧ ϖ ^ e = π * w ∧ w⁻¹ ∈ O ∧
      w ∈ Subring.closure (comap_valuation_subring_image F O ∪ {ω}) ∧
      ∀ u ∈ M, u ∈ O → u ∈ Subring.closure (comap_valuation_subring_image F O ∪ {ω, ϖ})

def main_implication_hypotheses_gaussian_theta_transformations : Prop :=
  valuation_uniqueness_over_algebraic_extension → discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_2 → henselian_preserved_by_intermediate_extension →
    ramification_property_statement

def ramification_to_conclusion : Prop := ramification_property_statement → derivation_integrality_criterion

section Helpers

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem derivation_product_log_rule (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem derivation_power_log_rule_gaussian_theta_transformations (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivation_product_log_rule D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem valuation_lt_one_of_inverse_not_in_ring (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem valuation_of_coprime_natural (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
    (h_inv_not_mem : (l : K)⁻¹ ∉ O) (hk : ¬ l ∣ k) : (k : K)⁻¹ ∈ O := by
  have h_last_bound_4 : (l : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_inv_not_mem
    exact h_inv_not_mem O.zero_mem
  by_contra h_valuation_le_one
  have transition_matrix_existence : (k : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_valuation_le_one
    exact h_valuation_le_one O.zero_mem
  have v_eval_ratio_eq := valuation_lt_one_of_inverse_not_in_ring O h_last_bound_4 h_inv_not_mem
  have h_val_lt_one_4 := valuation_lt_one_of_inverse_not_in_ring O transition_matrix_existence h_valuation_le_one
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
  have hva : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O a)
  have hvb : O.valuation (b : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O b)
  have h1 : O.valuation ((a : K) * k) < 1 := by
    rw [map_mul]
    calc O.valuation (a : K) * O.valuation (k : K) ≤ 1 * O.valuation (k : K) :=
          mul_le_mul' hva le_rfl
      _ < 1 := by rwa [one_mul]
  have h2 : O.valuation ((b : K) * l) < 1 := by
    rw [map_mul]
    calc O.valuation (b : K) * O.valuation (l : K) ≤ 1 * O.valuation (l : K) :=
          mul_le_mul' hvb le_rfl
      _ < 1 := by rwa [one_mul]
  have h3 := Valuation.map_add_lt O.valuation h1 h2
  rw [hK, map_one] at h3
  exact lt_irrefl _ h3

private theorem derivation_eval_formula_derivation_evaluation_formula_2 (D : Derivation L' K K) (x : K) (p : K[X]) :
    D (p.eval x) = (p.sum fun n a => D a * x ^ n) + (derivative p).eval x * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add,
      Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n a b => by rw [map_add, add_mul])]
    ring
  | monomial n a =>
    rw [eval_monomial, derivative_monomial, eval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    ring

private theorem derivation_subring_closure_preservation (O : ValuationSubring K) (D : Derivation L' K K)
    (t : K) {G : Set K} (hG : ∀ g ∈ G, g ∈ O ∧ t * D g ∈ O) {x : K}
    (hx : x ∈ Subring.closure G) : x ∈ O ∧ t * D x ∈ O := by
  induction hx using Subring.closure_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨O.zero_mem, by rw [map_zero, mul_zero]; exact O.zero_mem⟩
  | one => exact ⟨O.one_mem, by rw [Derivation.map_one_eq_zero, mul_zero]; exact O.zero_mem⟩
  | add x y _ _ hx hy =>
    refine ⟨O.add_mem _ _ hx.1 hy.1, ?_⟩
    rw [map_add, mul_add]
    exact O.add_mem _ _ hx.2 hy.2
  | neg x _ hx =>
    refine ⟨O.neg_mem _ hx.1, ?_⟩
    rw [map_neg, mul_neg]
    exact O.neg_mem _ hx.2
  | mul x y _ _ hx hy =>
    refine ⟨O.mul_mem _ _ hx.1 hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show t * (x * D y + y * D x) = x * (t * D y) + y * (t * D x) by ring]
    exact O.add_mem _ _ (O.mul_mem _ _ hx.1 hy.2) (O.mul_mem _ _ hy.1 hx.2)

private theorem comap_element_valuation_and_derivation (F : IntermediateField L' K) (O : ValuationSubring K)
    (D : Derivation L' K K) (t : K) (hF : derivation_valuation_condition_gaussian_theta_transformations O D F t) {a : K}
    (ha : a ∈ comap_valuation_subring_image F O) : a ∈ O ∧ t * D a ∈ O := by
  obtain ⟨b, rfl⟩ := ha
  dsimp only
  have hbO : ((b : F) : K) ∈ O := b.2
  refine ⟨hbO, ?_⟩
  by_cases corollary_Q : ((b : F) : K) = 0
  · rw [corollary_Q, map_zero, mul_zero]
    exact O.zero_mem
  · have h := hF _ (b : F).2 corollary_Q
    rw [show t * D ((b : F) : K) = ((b : F) : K) * (t * (((b : F) : K)⁻¹ * D ((b : F) : K))) by
      field_simp]
    exact O.mul_mem _ _ hbO h

private theorem root_of_polynomial_derivation_bound (F : IntermediateField L' K) (O : ValuationSubring K)
    (D : Derivation L' K K) (t : K) (hF : derivation_valuation_condition_gaussian_theta_transformations O D F t) (h : F[X])
    (hh : ∀ i, ((h.coeff i : F) : K) ∈ O) {ω : K} (hω : ω ∈ O) (bounded_integral_power_and_root : aeval ω h = 0)
    (moller_character_formula : aeval ω (derivative h) ≠ 0) (h_derivation_vanishes : (aeval ω (derivative h))⁻¹ ∈ O) :
    t * D ω ∈ O := by
  set p : K[X] := h.map (algebraMap F K) with hp
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ q : F[X], aeval ω q = (q.map (algebraMap F K)).eval ω := fun q => by
    rw [aeval_def, eval₂_eq_eval_map]
  have hcoeff : ∀ i, t * D (p.coeff i) ∈ O := fun i => by
    rw [hp, coeff_map]
    exact (comap_element_valuation_and_derivation F O D t hF ⟨⟨h.coeff i, hh i⟩, rfl⟩).2
  have hD := derivation_eval_formula_derivation_evaluation_formula_2 D ω p
  rw [← homogeneous_form_eval_diophantine_approximation_main_2, bounded_integral_power_and_root, map_zero, hp, derivative_map, ← homogeneous_form_eval_diophantine_approximation_main_2] at hD
  have hsum : t * (p.sum fun n a => D a * ω ^ n) ∈ O := by
    rw [Polynomial.sum, Finset.mul_sum]
    exact O.sum_mem fun i _ => by
      rw [← mul_assoc]
      exact O.mul_mem _ _ (hcoeff i) (O.pow_mem hω i)
  rw [hp] at hsum
  set d := aeval ω (derivative h) with hd
  set S := (h.map (algebraMap F K)).sum fun n a => D a * ω ^ n with hS
  have hdω : d * D ω = -S := by linear_combination -hD
  have key : t * D ω = -(d⁻¹ * (t * S)) := by
    calc t * D ω = d⁻¹ * (t * (d * D ω)) := by
          rw [mul_left_comm t d, ← mul_assoc, inv_mul_cancel₀ moller_character_formula, one_mul]
      _ = -(d⁻¹ * (t * S)) := by rw [hdω]; ring
  rw [key]
  exact O.neg_mem _ (O.mul_mem _ _ h_derivation_vanishes hsum)

end Helpers

theorem ramification_property_implies_conclusion : ramification_to_conclusion := by
  intro hP L' K _ _ _ _ l c hl F M O adjoin_le_sup h_discrete_val_ring henselian_ring total_coeff_degree h_param_25 h_inv_not_mem D hDF h_mult_jacobian hF u h_u_in_m h_u_good _
  obtain ⟨h, ω, ϖ, w, π, e, _, hh, h_moller_result, bounded_integral_power_and_root, moller_character_formula, h_derivation_vanishes, pi_in_ring, pi_ne_zero_2, varpi_in_o, he, hϖ, h_w_bound_2, hw, hM⟩ :=
    hP L' K l hl F M O adjoin_le_sup h_discrete_val_ring henselian_ring total_coeff_degree h_param_25 h_inv_not_mem
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  set t : K := (l : K) ^ c
  have hA : ∀ a ∈ comap_valuation_subring_image F O, a ∈ O ∧ t * D a ∈ O :=
    fun a ha => comap_element_valuation_and_derivation F O D t hF ha
  have zeta_maps_to_omega := root_of_polynomial_derivation_bound F O D t hF h hh h_moller_result bounded_integral_power_and_root moller_character_formula h_derivation_vanishes
  have wronskian_valuation_bounds : ∀ g ∈ comap_valuation_subring_image F O ∪ {ω}, g ∈ O ∧ t * D g ∈ O := by
    rintro g (hg | hg)
    · exact hA _ hg
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨h_moller_result, zeta_maps_to_omega⟩
  have h_witness_67 := derivation_subring_closure_preservation O D t wronskian_valuation_bounds hw
  have td_in_o : t * D ϖ ∈ O := by
    by_cases h_varpi_ne_zero : ϖ = 0
    · rw [h_varpi_ne_zero, map_zero, mul_zero]
      exact O.zero_mem
    have he0 : e ≠ 0 := by
      rintro rfl
      exact he (dvd_zero l)
    have h_level : (π : K) ≠ 0 := fun h0 => pi_ne_zero_2 (Subtype.val_injective h0)
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hϖ
      exact pow_ne_zero e h_varpi_ne_zero hϖ
    have hsum : (e : K) * (ϖ⁻¹ * D ϖ) = (π : K)⁻¹ * D π + w⁻¹ * D w := by
      rw [← derivation_power_log_rule_gaussian_theta_transformations D h_varpi_ne_zero, hϖ, derivation_product_log_rule D h_level hw0]
    have h_derivation_2 : (e : K)⁻¹ ∈ O := valuation_of_coprime_natural O hl h_inv_not_mem he
    have h_all_e_in_k2 : (e : K) ≠ 0 := Nat.cast_ne_zero.2 he0
    have key : t * D ϖ = ϖ * ((e : K)⁻¹ * (t * ((π : K)⁻¹ * D π) + w⁻¹ * (t * D w))) := by
      rw [mul_left_comm w⁻¹, ← mul_add, ← hsum]
      field_simp
    rw [key]
    exact O.mul_mem _ _ varpi_in_o (O.mul_mem _ _ h_derivation_2 (O.add_mem _ _ (hF _ π.2 h_level)
      (O.mul_mem _ _ h_w_bound_2 h_witness_67.2)))
  have term_vzvylp : ∀ g ∈ comap_valuation_subring_image F O ∪ {ω, ϖ}, g ∈ O ∧ t * D g ∈ O := by
    rintro g (hg | hg | hg)
    · exact hA _ hg
    · rw [hg]
      exact ⟨h_moller_result, zeta_maps_to_omega⟩
    · rw [Set.mem_singleton_iff.1 hg]
      exact ⟨varpi_in_o, td_in_o⟩
  exact (derivation_subring_closure_preservation O D t term_vzvylp (hM u h_u_in_m h_u_good)).2

end bounded_height_framework.gaussian_theta_transformations
