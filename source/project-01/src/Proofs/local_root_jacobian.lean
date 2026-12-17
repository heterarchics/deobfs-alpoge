import Proofs.covering_structure_spectral
import Proofs.covering_map_lift

set_option autoImplicit false
open Filter Topology
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace descent_approximation_framework
variable {n a : ℕ} {Z Y : compact_riemannian_manifold_data n} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} {c : refined_local_solution_data n Z.M}

theorem det_ne_zero_2 (pl : local_root_existence_and_uniqueness_spectral_sl2_analytic) (h : nonvanishing_det_condition a Z Γ) (hc : complex_differentiable_chart c) {x : Z.M} (m : x ∈ c.source) : (to_matrix (toP c (c x))).det ≠ 0 :=
  (pow_ne_zero_iff h.1.ne').1 (left_ne_zero_of_mul ((pl n a Z Γ h).1 c x hc m).2.1)

theorem matrix_content (pl : local_root_existence_and_uniqueness_spectral_sl2_analytic) (cl : dual_map_properties) (h : covering_structure a Z Γ Y π Ω) (hc : complex_differentiable_chart c) {y : Y.M} (m : π y ∈ c.source) :
    ContinuousAt (fun w => (to_matrix (toP c (c (π w)))).det * Ω w) y := by
  obtain ⟨-, -, k₁, k₂, -⟩ := cl n a Z Γ Y π Ω h
  obtain ⟨c', m', u⟩ := k₁ c y m
  obtain ⟨h', k, -⟩ := k₂ c' c u
  have e : ∀ d : refined_local_solution_data n Y.M, det_power_times_gamma 1 Ω d = pullback_scalar_scaled Ω d := fun d => funext fun z => by rw [det_power_times_gamma, pullback_scalar_scaled, pow_one]
  have p : nonvanishing_det_condition 1 Y Ω := ⟨one_pos, fun w => ⟨(pow_ne_zero_iff h.matrix_determinant_polynomial_ideal_saturation_main_theorems.1.ne').1 ((h.pow w).trans_ne (h.matrix_determinant_polynomial_ideal_saturation_main_theorems.2 _).1),
    (h.top w).imp fun d l => ⟨l.1, l.2.1, (e d).symm ▸ l.2.2⟩⟩⟩
  have q : DifferentiableAt ℂ (det_power_times_gamma 1 Ω c') (c' y) := Filter.Eventually.self_of_nhds ((pl n 1 Y Ω p).1 c' y (h' hc) m').1
  refine (q.continuousAt.comp (c'.continuousAt m')).congr ?_
  filter_upwards [c'.open_source.mem_nhds m'] with w l
  rw [Function.comp_apply, det_power_times_gamma, pow_one, c'.left_inv l, (k _ (c'.map_source l)).2.2.1, (u w l).2]
end descent_approximation_framework

theorem main_theorem_chain_spectral_sl2_analytic : extended_hypotheses_spectral_sl2_analytic_3 → local_root_existence_and_uniqueness_spectral_sl2_analytic → dual_map_properties → covering_uniqueness_existence := by
  intro _ pl cl n a Z Γ Y π Ω h Z₀ Γ₀ Y₀ π₀ Ω₀ Φ h₀ ⟨ρ, r⟩
  have k₀ := (cl n a Z₀ Γ₀ Y₀ π₀ Ω₀ h₀).1
  refine descent_approximation_framework.lift Φ k₀ (cl n a Z Γ Y π Ω h).1 h₀.pow h.pow h₀.bij h.bij (fun x => (r x).1)
    (fun x => (pow_ne_zero_iff h.matrix_determinant_polynomial_ideal_saturation_main_theorems.1.ne').1 (left_ne_zero_of_mul ((r x).1.trans_ne (h.matrix_determinant_polynomial_ideal_saturation_main_theorems.2 _).1))) fun y => ?_
  obtain ⟨c₀, c, a₀, a₁, m₀, m, k⟩ := (r (π₀ y)).2
  refine ⟨fun x => (to_matrix (toP c (c x))).det, descent_approximation_framework.det_ne_zero_2 pl h.matrix_determinant_polynomial_ideal_saturation_main_theorems a₁ m, fun w e => descent_approximation_framework.matrix_content pl cl h a₁ (e.symm ▸ m),
    ((k.comp k₀.continuousAt).mul (descent_approximation_framework.matrix_content pl cl h₀ a₀ m₀)).congr ?_⟩
  filter_upwards [k₀.continuousAt.preimage_mem_nhds (c₀.open_source.mem_nhds m₀)] with w l
  have d := descent_approximation_framework.det_ne_zero_2 pl h₀.matrix_determinant_polynomial_ideal_saturation_main_theorems a₀ l
  simp only [Function.comp_apply, Pi.mul_apply]
  field_simp

end ideal_saturation_main_theorems.spectral_sl2_analytic
