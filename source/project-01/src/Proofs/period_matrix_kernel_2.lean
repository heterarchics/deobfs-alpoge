import Proofs.theta_galois_modular_compatibility
import Proofs.lattice_congruence_quadratic
import Proofs.theta_two_modular

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : abelian_variety_data g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem abelian_variety_data.theta_span_condition_theta_galois_modular.theta_constant_factorization [Fintype ι] (h : X.theta_span_condition_theta_galois_modular ψ) {t : V (Fin g)}
    (ht : integer_symplectic_pairing X.map.ker ((16 : ℝ) • t)) : ∃ c : ι → ℂ, ∀ y, sqrt_eight_lambda_eta 1 t (relation_data_fast_growing_bounds_algebraic X.Ω) y = c ⬝ᵥ fun i => ψ i y := by
  have k₀ : 16 * k ≠ 0 := mul_ne_zero (by decide) X.ne_zero
  obtain ⟨l, hl⟩ := symplectic_integral_implies_lattice_element (x := ((16 * k : ℕ) : ℝ) • t) fun l => by
    obtain ⟨n, hn⟩ := ht _ (X.exponent l)
    rw [← Nat.cast_smul_eq_nsmul ℝ, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry] at hn
    exact ⟨-n, by rw [approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry]; push_cast; linarith⟩
  obtain ⟨b, l', e⟩ := (congruence_zero_iff_lattice.2 ⟨l, (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 k₀)).2 hl⟩).congruence_one_map_shift k₀
  obtain rfl : t = scaled_y0 b + lattice_span l' := by simpa [main_result_degree_four, sub_eq_iff_eq_add'] using e
  have hb : integer_symplectic_pairing X.map.ker ((16 : ℝ) • scaled_y0 b) := fun y hy => by
    obtain ⟨n, hn⟩ := ht y hy
    obtain ⟨m, rfl⟩ := X.integral y hy
    rw [approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula] at hn
    generalize l'.1 ⬝ᵥ m.2 - l'.2 ⬝ᵥ m.1 = z at hn
    exact ⟨n - 16 * z, by rw [approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry]; push_cast; linarith⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.finite_rank_spanning_set b)
  have e' := gaussian_shift_composition 1 (scaled_y0 b) (lattice_span l') (relation_data_fast_growing_bounds_algebraic X.Ω)
  rw [X.symm_implies.gaussian_shift_on_base, approximation_hypotheses_valuation_definitions.smul_compat_theta_exponential_symmetry, ← inv_smul_eq_iff₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), smul_smul] at e'
  rw [abelian_variety_data.sigma_eval_def, ite_eq_left hb] at hc
  exact ⟨(_ : ℂ) • c, fun y => by rw [← e', ← hc, smul_dotProduct, Pi.smul_apply, Finset.sum_apply]; rfl⟩

theorem abelian_variety_data.theta_span_condition_theta_galois_modular.period_matrix_implies_approximation [Fintype ι] (h : X.theta_span_condition_theta_galois_modular ψ) : ∃ f Λ, X.entropy_axioms_full ψ f Λ := by
  obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
  choose φ hφ val using fun i => (h.isTheta i).1
  have e (a : V (Fin g)) : (16 : ℝ) • a = 16 • a := by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  let f (z : Fin g → ℂ) (i : ι) := φ i (16 • z)
  let E (a : V (Fin g)) := ex ((1 : ℝ) * (cast_to_complex (16 • a).1 ⬝ᵥ affine_transform X.Ω (16 • a)))
  have value (a) : (fun i => ψ i (16 • a)) = E a • f (P a) := funext fun i =>
    (val i _).trans (congrArg (E a * φ i ·) (by rw [← hP, map_nsmul]))
  have value' (a) : f (P a) = (E a)⁻¹ • fun i => ψ i (16 • a) := by rw [value, inv_smul_smul₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _)]
  have diff : Differentiable ℂ f := differentiable_pi.2 fun i => (hφ i).comp (differentiable_id.const_smul 16)
  choose L hL using fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 => h.theta_constant_factorization (scaled_vector_integer_pairing (Λ := X.map.ker) X.integral b)
  have two (z) : discrete_gaussian_lattice 2 X.Ω ((8 : ℂ) • z) = (of L).mulVecLin.toContinuousLinearMap (f z) := by
    obtain ⟨a, rfl⟩ := P.surjective z
    have h₁ := X.symm_implies.gaussian_power_formula 2 ((8 : ℝ) • a)
    have h₂ : ex ((2 : ℕ) ^ 2 * (cast_to_complex ((8 : ℝ) • a).1 ⬝ᵥ affine_transform X.Ω ((8 : ℝ) • a))) = E a := by
      simp only [E, ← e, Prod.smul_fst, real_to_complex_smul, omega_form_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h₂, omega_form_smul, ← inv_smul_eq_iff₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), Complex.ofReal_ofNat] at h₁
    rw [value', ContinuousLinearMap.map_smul, hP, ← h₁]
    refine congrArg _ (funext fun b => ?_)
    rw [ring_automorphism_lifting.K.to_int_finsupp, hL, smul_smul, ← e]
    norm_num [mulVec, dotProduct]
  have mem (a) : P a ∈ X.map.ker.map (P : _ →+ _) ↔ X.map a = 0 := AddSubgroup.mem_map_iff_mem P.injective
  refine ⟨f, X.map.ker.map (P : _ →+ _), ⟨diff, fun z o => ?_, fun z t c o => ?_, fun z w => ?_,
    P '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩, hP ▸ mem,
    fun a => ⟨_, inv_ne_zero (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), hP ▸ value' a⟩⟩
  · exact (theta_two_modular_property X.symm_implies).ne_zero _ ((two z).trans (by rw [o, map_zero]))
  · have h₁ := (((theta_two_modular_property X.symm_implies).differentiable _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (8 : ℂ))).unique
        (((of L).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp z (diff z).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall two))
    have h₂ := DFunLike.congr_fun h₁ t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o, map_smul, ← two] at h₂
    simpa using (theta_two_modular_property X.symm_implies).fderiv_condition _ _ _ h₂
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [← map_sub, mem]
    refine ⟨fun ⟨c, hc⟩ => proportional_theta_difference_in_lattice (Λ := X.map.ker) (c := E a * c * (E a')⁻¹) X.symm_implies X.integral
      fun t ht => ?_, fun o => ⟨(E a)⁻¹ * (ex ((1 : ℝ) * sym (16 • (a - a')) (16 • a')))⁻¹ * E a', ?_⟩⟩
    · obtain ⟨u, hu⟩ := h.theta_constant_factorization ht
      rw [hu, hu, e, e, value, hc, value', smul_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    · rw [mul_smul, ← value, mul_smul, value']
      refine congrArg _ ((eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _)).2 (funext fun i => ?_))
      rw [← congrFun ((h.isTheta i).2 _ o) (16 • a'), sqrt_eight_lambda_eta, ← smul_add, add_sub_cancel]
      rfl
  · obtain ⟨a, rfl⟩ := P.surjective z
    have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    refine ⟨P (a - k • lattice_span (fun i => ⌊a.1 i / k⌋, fun i => ⌊a.2 i / k⌋)), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx (x : ℝ) : ‖x - k * ⌊x / k⌋‖ ≤ k := by
        rw [mul_comm, Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg x k₀)]
        exact (Int.sub_floor_div_mul_lt x k₀).le
      exact mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [lattice_span] using hx _)
        ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [lattice_span] using hx _))
    · rw [← map_sub, sub_sub_cancel, mem, X.exponent]

end matrix_quadratic_forms_2
