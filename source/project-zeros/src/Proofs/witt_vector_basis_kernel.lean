module
public import Proofs.conditional_independence_swap
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace field_norm_kernel_properties

theorem basis_coord_mod_kernel_preserved {O K : Type} [CommRing O] [CommRing K] {D : Type} [Fintype D] (b : Module.Basis D ℤ O)
    (ι : O →+* K) {q : ℕ} (hq : (q : O) ∈ RingHom.ker ι) {s t : O} (h : basis_repr_to_zmod b q s = basis_repr_to_zmod b q t) : ι s = ι t := by
  have h0 : basis_repr_to_zmod b q (s - t) = 0 := by
    rw [← encode_hom_coe_apply, map_sub, encode_hom_coe_apply, encode_hom_coe_apply, h, sub_self]
  rw [coeff_eq_zero_iff_dvd] at h0
  have hle : Ideal.span {(q : O)} ≤ RingHom.ker ι := (Ideal.span_singleton_le_iff_mem _).2 hq
  have h1 := hle h0
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at h1

theorem norm_dvd_natural {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {N : ℕ} (h : K.good_norm_condition N) :
    prime_ideal_degree p ∣ N := by
  obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := K.beta_T_bounds
  have hT : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ (by linarith [K.h_lower_bound_25])
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have beta_in_t : (100 : ℝ) ≤ g.β * r_val := by nlinarith [K.h_lower_bound_25]
  have lam_ge_hundred : (100 : ℝ) ^ 3 ≤ (g.β * r_val) ^ 3 := pow_le_pow_left₀ (by norm_num) beta_in_t 3
  obtain ⟨k, hk⟩ := K.h_gamma_pow
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    have := K.cubic_bound_8
    rw [hk, pow_zero, Nat.cast_one] at this
    linarith
  have h_mem_iff : prime_ideal_degree p ∣ K.Γ := hk ▸ dvd_pow_self _ transition_matrix_existence
  exact h_mem_iff.trans ((dvd_pow_self _ two_ne_zero).trans h.2.1)

theorem natural_in_kernel_of_ideal {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {N : ℕ} (h : K.good_norm_condition N) :
    ((N : ℕ) : 𝓞 L) ∈ RingHom.ker p.1.ι := by
  obtain ⟨m, hm⟩ := norm_dvd_natural K h
  rw [hm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (prime_in_ker p.1.ι)

end field_norm_kernel_properties

open field_norm_kernel_properties in
theorem independence_and_surjectivity_criterion {c cF : ℕ} {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (α₀ : κ) (N : κ → ℕ)
    [∀ α, NeZero (N α)] (depth_bound_hypothesis : ∀ α, K.good_norm_condition (N α)) (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α)) (n_ne_zero_2 : ℕ) [NeZero n_ne_zero_2]
    (X : product_finite_type → vec_mod_q w.D (N α₀)) (Y : product_finite_type → vec_mod_q w.D n_ne_zero_2) (ih_result : K.good_norm_condition n_ne_zero_2)
    (hU : uniform_random_variable (fun o => ((fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o), X o, Y o)))
    (u : 𝓞 L) (hu : p.1.ι u ≠ 0) (h_approx_cond_14 : AuxiliaryDataStructure α₀ = w.elementary_row_map 1 X (fun o => u * w.twisted_module_map 1 Y o)) :
    uniform_random_variable (fun o α => AuxiliaryDataStructure α o) ∧
      Indep (compose_projection_inclusion p (AuxiliaryDataStructure α₀)) (fun o => (X o, fun α : {α // α ≠ α₀} => AuxiliaryDataStructure α o)) := by
  set W : product_finite_type → ((α : {α // α ≠ α₀}) → vec_mod_q w.D (N α)) := fun o α => AuxiliaryDataStructure α o
  set b := w.basis_poly_term 1
  have hW := (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).1
  have h_proper_analytic_27 : uniform_random_variable (shifted_pair X (shifted_pair W Y)) := by
    have := independent_family_measure.indep_equiv_map hU
      { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  have h_proper_analytic_12 : uniform_random_variable (shifted_pair Y (shifted_pair X W)) := by
    have := independent_family_measure.indep_equiv_map hU
      { toFun := fun t => (t.2.2, t.2.1, t.1), invFun := fun t => (t.2.2, t.2.1, t.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact this
  obtain ⟨h_det_unit, -, h_not_in_ideal_3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_27
  obtain ⟨h_det_is_unit_2, -, h_diag_nonneg⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_12
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨h_lo, h_one_le_pow_13⟩ := Indep.rel_update h_det_unit h_not_in_ideal_3
      (fun z => Equiv.addRight (basis_repr_to_zmod b (N α₀) (u * lift_vec_to_O b z.2)))
    have l_pos : AuxiliaryDataStructure α₀ = fun ω => (Equiv.addRight (basis_repr_to_zmod b (N α₀) (u * lift_vec_to_O b (Y ω)))) (X ω) := by
      rw [h_approx_cond_14]; rfl
    rw [← l_pos] at h_lo h_one_le_pow_13
    have three_div_sqrt_t : Indep (AuxiliaryDataStructure α₀) W := Indep.mono h_one_le_pow_13 (independent_family_measure.indep_self _) (independent_family_measure.indep_left _ _)
    have hP : uniform_random_variable (shifted_pair (AuxiliaryDataStructure α₀) W) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_lo, hW, three_div_sqrt_t⟩
    have := independent_family_measure.indep_equiv_map hP (Equiv.piSplitAt α₀ (fun α => vec_mod_q w.D (N α))).symm
    convert this using 1
    funext o α
    simp only [Equiv.piSplitAt_symm_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  ·
    set 𝔭 : Ideal (𝓞 L) := RingHom.ker p.1.ι
    have p_mem_prime : (((p.1.P : ℕ) : ℕ) : 𝓞 L) ∈ 𝔭 := prime_in_ker p.1.ι
    have kernel_nonzero_2 : 𝔭 ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at p_mem_prime
      exact p.1.P.2.ne_zero p_mem_prime
    haveI hprime : 𝔭.IsPrime := RingHom.ker_isPrime _
    haveI hmax : 𝔭.IsMaximal := hprime.isMaximal kernel_nonzero_2
    haveI : Fintype (𝓞 L ⧸ 𝔭) := Fintype.ofFinite _
    let ρ : 𝓞 L →+* 𝓞 L ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
    have existence_of_differentiable_determinant_function : ∀ {q : ℕ}, ((q : ℕ) : 𝓞 L) ∈ 𝔭 → ((q : ℕ) : 𝓞 L) ∈ RingHom.ker ρ := by
      intro q hq; rw [Ideal.mk_ker]; exact hq
    have h_diff_det_3 := existence_of_differentiable_determinant_function (natural_in_kernel_of_ideal K ih_result)
    have h_is_unit_5 : ρ u ≠ 0 := by
      intro h
      exact hu ((RingHom.mem_ker).1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    have bound_add_diophantine_approximation_bounds_7 : ∀ y y' : vec_mod_q w.D n_ne_zero_2, ρ u * ρ (lift_vec_to_O b (y + y')) = ρ u * ρ (lift_vec_to_O b y) + ρ u * ρ (lift_vec_to_O b y') := by
      intro y y'
      rw [← mul_add, ← map_add]
      congr 1
      exact basis_coord_mod_kernel_preserved b ρ h_diff_det_3 (by rw [coeff_reduction_divisor, encode_additive, coeff_reduction_divisor, coeff_reduction_divisor])
    let f : vec_mod_q w.D n_ne_zero_2 →+ 𝓞 L ⧸ 𝔭 := AddMonoidHom.mk' (fun y => ρ u * ρ (lift_vec_to_O b y)) bound_add_diophantine_approximation_bounds_7
    have hf : Function.Surjective f := by
      intro r
      obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.1 (mul_right_injective₀ h_is_unit_5)) r
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s
      refine ⟨basis_repr_to_zmod b n_ne_zero_2 t, ?_⟩
      show ρ u * ρ (lift_vec_to_O b (basis_repr_to_zmod b n_ne_zero_2 t)) = r
      rw [← hs]
      show ρ u * ρ (lift_vec_to_O b (basis_repr_to_zmod b n_ne_zero_2 t)) = ρ u * ρ t
      rw [basis_coord_mod_kernel_preserved b ρ h_diff_det_3 (coeff_reduction_divisor b (basis_repr_to_zmod b n_ne_zero_2 t))]
    have trunc_error_bound : uniform_random_variable (fun o => f (Y o)) := uniform_random_variable.comp h_det_is_unit_2 (surjective_add_hom_is_measurable f hf)
    have h_eisenstein_data : Indep (fun o => f (Y o)) (shifted_pair X W) :=
      Indep.mono h_diag_nonneg (fun ω ω' h => by simp only [h]) (independent_family_measure.indep_self _)
    obtain ⟨-, h_char_eval⟩ := Indep.rel_update trunc_error_bound h_eisenstein_data (fun z => Equiv.addLeft (ρ (lift_vec_to_O b z.1)))
    let ῑ : 𝓞 L ⧸ 𝔭 →+* algebraic_closure_zmod p.1.P := Ideal.Quotient.lift 𝔭 p.1.ι (fun a ha => (RingHom.mem_ker).1 ha)
    have valuation_bound_submodule_2 := natural_in_kernel_of_ideal K (depth_bound_hypothesis α₀)
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ ω, compose_projection_inclusion p (AuxiliaryDataStructure α₀) ω = ῑ ((Equiv.addLeft (ρ (lift_vec_to_O b (X ω)))) (f (Y ω))) := by
      intro ω
      have h1 : compose_projection_inclusion p (AuxiliaryDataStructure α₀) ω = p.1.ι (lift_vec_to_O b (X ω + basis_repr_to_zmod b (N α₀) (u * lift_vec_to_O b (Y ω)))) := by
        simp only [compose_projection_inclusion, h_approx_cond_14]; rfl
      rw [h1, basis_coord_mod_kernel_preserved b p.1.ι valuation_bound_submodule_2 (s := lift_vec_to_O b (X ω + basis_repr_to_zmod b (N α₀) (u * lift_vec_to_O b (Y ω))))
        (t := lift_vec_to_O b (X ω) + u * lift_vec_to_O b (Y ω)) (by rw [coeff_reduction_divisor, encode_additive, coeff_reduction_divisor])]
      show _ = ῑ (ρ (lift_vec_to_O b (X ω)) + ρ u * ρ (lift_vec_to_O b (Y ω)))
      simp only [ῑ, ρ, map_add, map_mul, Ideal.Quotient.lift_mk]
    exact Indep.mono h_char_eval (fun ω ω' h => by rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ω, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ω', h]) (independent_family_measure.indep_self _)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting
