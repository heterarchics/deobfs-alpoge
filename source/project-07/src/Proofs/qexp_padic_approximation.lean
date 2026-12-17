module
public import Proofs.modular_invariant_axioms
public import Proofs.lipschitz_upper_half_plane
public import Proofs.q_expansion_algebra

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Manifold

private theorem qexp_base_case_valuation_height_bounds_5_3 (p : ℕ) :
    qparam_expansion_property p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem qparam_expansion_property.qexp_subtract_constant_valuation_height_bounds_5_3 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : qparam_expansion_property p B f φ) (c : ℂ) :
    qparam_expansion_property p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem qparam_expansion_property.mul {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : qparam_expansion_property p a f φ) (hg : qparam_expansion_property p b g ψ) :
    qparam_expansion_property p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.hassum_cauchy_product (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private theorem qexp_of_theta_power (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (cyclotomic_subring p : Set ℂ) ⊆ A) {v : Fin 2 → ZMod p}
    (boolean_component_weight : v ≠ 0) {c : ℂ} (hc : c ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      qparam_expansion_property p B (fun z => ((power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p v z - c) ^ μ) φ := by
  obtain ⟨β, hβ, exp_nilpotent_intertiner⟩ := h_w_le_lift k p v boolean_component_weight
  have h1 := exp_nilpotent_intertiner.qexp_subtract_constant_valuation_height_bounds_5_3 c
  have h_a_plus_two_ge_one : ∀ n, (β n - if n = p then c else 0) ∈ A := fun n =>
    A.sub_mem (hA (hβ n)) (by split_ifs; exacts [hc, A.zero_mem])
  induction μ with
  | zero =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using qexp_base_case_valuation_height_bounds_5_3 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | succ m ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih
    refine ⟨B + p, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      φ x.1 * (β x.2 - if x.2 = p then c else 0),
      fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (h_a_plus_two_ge_one _), ?_⟩
    simpa only [pow_succ] using h.mul h1

theorem product_transform_under_sl2z (det_bound : theta_modular_covariance) (k : Fin 3) (p : ℕ) [Fact p.Prime] {ι : Type}
    (S : Finset ι) (v : ι → Fin 2 → ZMod p) (c : ι → ℂ) (μ : ℕ) (γ : SL(2, ℤ)) (z : ℍ) :
    ∏ i ∈ S, ((power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p (v i) (γ • z) - c i) ^ μ =
      ∏ i ∈ S, ((power_of_twelve_p k p : ℂ) *
        scaled_weierstrass_triple k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (v i)) z - c i) ^ μ := by
  have h1 : γ.1.map ((↑) : ℤ → ZMod p) * (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
    change γ.1.map (Int.castRingHom (ZMod p)) * (γ⁻¹).1.map (Int.castRingHom (ZMod p)) = 1
    rw [← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← det_bound k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (v i)) z, Matrix.mulVec_mulVec, h1,
    Matrix.one_mulVec]

theorem padic_approx_product_factors (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (cyclotomic_subring p : Set ℂ) ⊆ A) {ι : Type} (S : Finset ι)
    (v : ι → Fin 2 → ZMod p) (boolean_component_weight : ∀ i ∈ S, v i ≠ 0) (c : ι → ℂ) (hc : ∀ i ∈ S, c i ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ qparam_expansion_property p B
      (fun z => ∏ i ∈ S, ((power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p (v i) z - c i) ^ μ) φ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using qexp_base_case_valuation_height_bounds_5_3 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | insert i S hi ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih (fun j hj => boolean_component_weight j (Finset.mem_insert_of_mem hj))
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    obtain ⟨B', ψ, hψ, h'⟩ := qexp_of_theta_power h_w_le_lift k A hA
      (boolean_component_weight i (Finset.mem_insert_self i S)) (hc i (Finset.mem_insert_self i S)) μ
    refine ⟨B' + B, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ψ x.1 * φ x.2,
      fun n => A.sum_mem fun x _ => A.mul_mem (hψ _) (hφ _), ?_⟩
    simpa only [Finset.prod_insert hi] using h'.mul h

theorem product_vanishing_bound (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {ι : Type} (S : Finset ι) (v : ι → Fin 2 → ZMod p) (boolean_component_weight : ∀ i ∈ S, v i ≠ 0) (c : ι → ℂ) (μ : ℕ)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (z₀ : ℍ) (hz₀ : c i₀ = power_of_twelve_p k p * scaled_weierstrass_triple k p (v i₀) z₀) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z z₀ ≤ ε →
      ‖∏ i ∈ S, ((power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p (v i) z - c i) ^ μ‖ ≤ C * ε ^ μ := by
  classical
  have h_det_eq_d : ∀ i ∈ S, MDiff fun z => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p (v i) z - c i :=
    fun i hi => (h_w_le_lift k p (v i) (boolean_component_weight i hi)).choose_spec.2.1.sub mdifferentiable_const
  set f : ℍ → ℂ := fun z => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p (v i₀) z - c i₀ with hf
  have rational_in_zmultiples_implies_zero : f z₀ = 0 := by simp only [hf, hz₀, sub_self]
  obtain ⟨C₁, δ₁, hδ₁, hC₁⟩ := locally_lipschitz_on_upper_half_plane (h_det_eq_d i₀ hi₀) z₀
  set h_to_c_map : ℍ → ℂ := fun z => ∏ i ∈ S.erase i₀,
    ((power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p (v i) z - c i) ^ μ with hw_2
  have h_transform_set : Continuous h_to_c_map := continuous_finsetProd _ fun i hi =>
    (h_det_eq_d i (Finset.mem_of_mem_erase hi)).continuous.pow _
  obtain ⟨δ₂, hδ₂, hR₂⟩ := Metric.continuous_iff.1 h_transform_set z₀ 1 one_pos
  refine ⟨(max C₁ 0) ^ μ * (‖h_to_c_map z₀‖ + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ε hε hz => ?_⟩
  have moller_character_formula : 0 ≤ dist z z₀ := dist_nonneg
  have hz₁ : dist z z₀ < δ₁ := lt_of_le_of_lt hz (hε.trans_le (min_le_left _ _))
  have hz₂ : dist z z₀ < δ₂ := lt_of_le_of_lt hz (hε.trans_le (min_le_right _ _))
  have hfz : ‖f z‖ ≤ max C₁ 0 * ε :=
    calc ‖f z‖ = ‖f z - f z₀‖ := by rw [rational_in_zmultiples_implies_zero, sub_zero]
      _ ≤ C₁ * dist z z₀ := hC₁ z hz₁
      _ ≤ max C₁ 0 * dist z z₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) moller_character_formula
      _ ≤ max C₁ 0 * ε := mul_le_mul_of_nonneg_left hz (le_max_right _ _)
  have h_witness_8 : ‖h_to_c_map z‖ ≤ ‖h_to_c_map z₀‖ + 1 := by
    have h := hR₂ z hz₂
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le (h_to_c_map z) (h_to_c_map z₀)]
  have hsplit : ∏ i ∈ S, ((power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p (v i) z - c i) ^ μ =
      f z ^ μ * h_to_c_map z :=
    (Finset.mul_prod_erase S (fun i => ((power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p (v i) z - c i) ^ μ)
      hi₀).symm
  rw [hsplit, norm_mul, norm_pow]
  calc ‖f z‖ ^ μ * ‖h_to_c_map z‖ ≤ (max C₁ 0 * ε) ^ μ * (‖h_to_c_map z₀‖ + 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_witness_8 (norm_nonneg _)
          (pow_nonneg (mul_nonneg (le_max_right _ _) (moller_character_formula.trans hz)) _)
    _ = (max C₁ 0) ^ μ * (‖h_to_c_map z₀‖ + 1) * ε ^ μ := by rw [mul_pow]; ring

end valuation_height_bounds_4
