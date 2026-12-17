import Proofs.theta_function_lattice_4
import Proofs.standard_etale_chart
import Proofs.theta_nonzero_density

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ kz_exponential_property.tree_truncation_data B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}

theorem lattice_element_has_preimage {a : V (Fin g)} (h : a ∈ polarization_lattice g) : ∃ l, energy_vector l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, approximation_hypotheses_valuation_definitions.zero_eq_zero_theta_exponential_symmetry⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, approximation_hypotheses_valuation_definitions.embed_additive_theta_exponential_symmetry l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [energy_vector]⟩

theorem lattice_map_is_lattice (A : V (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    is_lattice ((polarization_lattice g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := lattice_element_has_preimage ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i => k _ (((norm_le_pi_norm (energy_vector l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i => k _ (((norm_le_pi_norm (energy_vector l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, pair_zero_eq_encode_decode_state, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := linear_form_vanishes_on_embedding (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact pair_zero_eq_encode_decode_state (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem theta_functional_equation_theta_function_analytic_lattice (h : symmetric_positive_definite_imaginary Ω) {l : V (Fin g)} (hl : l ∈ polarization_lattice g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, discrete_gaussian_lattice 4 Ω (z + affine_transform Ω l) = c z • discrete_gaussian_lattice 4 Ω z := by
  obtain ⟨l, rfl⟩ := lattice_element_has_preimage hl
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  refine ⟨fun z => (ex (((4 : ℕ) : ℂ) ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals (P.symm z + energy_vector l).1 ⬝ᵥ P (P.symm z + energy_vector l))))⁻¹ *
    (ex (((4 : ℕ) : ℂ) ^ 2 * sym (P.symm z) (energy_vector l)) *
      ex (((4 : ℕ) : ℂ) ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := complex_exp_differentiable_complex_exponential_fundamentals.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => complex_exp_ne_zero_complex_exponential_fundamentals _) ?_ <;>
      simp only [sym, embed_real_to_complex_complex_exponential_fundamentals, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.gaussian_even_power_shift (m := 4) (by decide) a l
    rw [h.gaussian_power_formula, h.gaussian_power_formula, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (complex_exp_ne_zero_complex_exponential_fundamentals _)]

theorem ring_aut_preserves_property {T J : Type} [AddCommGroup T] {x : T → J → ℂ} (h : weighted_homogeneous_polynomial_law_theta_function_analytic_lattice 2 x) (σ : RingAut ℂ) :
    weighted_homogeneous_polynomial_law_theta_function_analytic_lattice 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end group_action_lifting.T
