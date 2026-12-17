import Proofs.witt_polynomial_weight
import Proofs.weighted_homogeneity_preservation
import Proofs.homogeneous_poly_decomposition_2

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section Rename
variable {σ τ : Type}

theorem rename_preserves_weighted_homogeneity_root_height_bounds_3_2 {R M : Type} [CommRing R] [AddCommMonoid M] {w : τ → M} {f : σ → τ}
    {φ : MvPolynomial σ R} {m : M} (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra kernel_nonzero
  apply hd
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  by_contra hu0
  exact kernel_nonzero (by rw [← hu, weight_map_domain_eq]; exact h hu0)

end Rename

section Level
variable {K : Type} [Field K]

theorem fin_injection_embedding : Function.Injective fun j : Fin 3 => (j, (0 : Fin 2)) := fun _ _ e => congrArg Prod.fst e

theorem weighted_homogeneous_preserved_under_map {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (W_cubed_zero a j : ℤ)) e) :
    (rename_to_fin3_fin2_root_height_bounds_3 K h).IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) e :=
  rename_preserves_weighted_homogeneity_root_height_bounds_3_2 (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [extended_weight_root_height_bounds_3])

theorem pderiv_commutes_with_map_root_height_bounds_3 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (rename_to_fin3_fin2_root_height_bounds_3 K h) = rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv i h) :=
  MvPolynomial.pderiv_rename fin_injection_embedding i h

theorem pderiv_embedded_var_one_is_zero (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (rename_to_fin3_fin2_root_height_bounds_3 K h) = 0 := by
  refine MvPolynomial.induction_on (motive := fun h => MvPolynomial.pderiv (i, (1 : Fin 2)) (rename_to_fin3_fin2_root_height_bounds_3 K h) = 0) h
    ?_ ?_ ?_
  · intro c
    simp [rename_to_fin3_fin2_root_height_bounds_3]
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    simp [rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.pderiv_X]

theorem pderiv_of_pth_power_is_zero (p : ℕ) [CharP K p] (v : Fin 3 × Fin 2) (u : general_block_matrix K) :
    MvPolynomial.pderiv v (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem commutes_with_pderiv (p : ℕ) (h : MvPolynomial (Fin 3) K) : defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K h) = rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 h) := by
  rw [differential_operator_explicit_formula, pderiv_commutes_with_map_root_height_bounds_3, pderiv_embedded_var_one_is_zero, mul_zero, sub_zero]

theorem sum_identity_root_height_bounds_3 (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (h_bound_53 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1) -
      f ^ (p - 1) * MvPolynomial.pderiv j f) :
    defining_derivation p K (∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0) =
      -(rename_to_fin3_fin2_root_height_bounds_3 K f ^ (p - 1) * defining_derivation p K (rename_to_fin3_fin2_root_height_bounds_3 K f)) := by
  rw [commutes_with_pderiv, differential_operator_explicit_formula]
  simp only [map_add, Derivation.leibniz, pderiv_commutes_with_map_root_height_bounds_3, pderiv_embedded_var_one_is_zero, h_bound_53, map_pow,
    MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, pderiv_of_pth_power_is_zero]
  simp [rename_to_fin3_fin2_root_height_bounds_3]
  ring
end Level

section Point
variable {K : Type} [Field K]

theorem derivative_coeff_homogeneous_degree_root_height_bounds_3_3 {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have h := hG.hom (i + 1) hi
    have he : a * (N - (i + 1)) = a * (N - 1) - a * i := by
      rw [show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub]
    rw [he] at h
    have hc : ((i : symplectic_change_of_basis K) + 1) = MvPolynomial.C ((i : K) + 1) := by
      rw [map_add, map_one, map_natCast]
    rw [hc]
    simpa using h.mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_vanishes {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt, zero_mul]
  rw [hG.deg]
  by_contra h
  exact absurd hi (not_lt.2 (Nat.mul_le_mul_left a (by omega)))

theorem eval_homogeneous_factor_x0 {φ : MvPolynomial (Fin 2) K} {n : ℕ} (hφ : φ.IsHomogeneous n) {x0 : K}
    (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n := (finsupp_weight_fin_two d).symm.trans (hφ (MvPolynomial.mem_support_iff.1 hd))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

theorem eval2_homogeneous_factor_x0 {H : (symplectic_change_of_basis K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K} (hx : x0 ≠ 0)
    (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (Polynomial.mem_support_iff.1 hi)
  have hw : x0 ^ w = x0 ^ (w - a * i) * x0 ^ (a * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [eval_homogeneous_factor_x0 hh hx, hw, mul_pow, ← pow_mul]
  ring

theorem eval_ring_hom_comp_eq_eval (t0 : K) :
    (Polynomial.evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] := by
  refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
  fin_cases i <;> simp

theorem eval_eq_mv_eval (Δ : symplectic_change_of_basis K) (t0 : K) : (aeval_to_polynomial Δ).eval t0 = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (eval_ring_hom_comp_eq_eval t0) Δ

theorem eq_eval2 (H : (symplectic_change_of_basis K)[X]) (t0 s0 : K) :
    eval_polynomial_at_pair (eval_option_to_var H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [eval_polynomial_at_pair, eval_option_to_var, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
    eval_ring_hom_comp_eq_eval, Polynomial.coe_evalRingHom, Polynomial.eval_C]

theorem eval_embedded_poly_eq_eval2 (ξ : Fin 3 × Fin 2 → K) (H : (symplectic_change_of_basis K)[X]) :
    MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K (eval_substitute_x1 H)) = H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.eval_rename, eval_substitute_x1, Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.eval_rename]
    rw [show ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] from by
      funext i; fin_cases i <;> rfl]
  · simp

theorem pderiv_rename_var_zero_is_zero (c : symplectic_change_of_basis K) : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  refine MvPolynomial.induction_on (motive := fun c => MvPolynomial.pderiv (1 : Fin 3)
    (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0) c ?_ ?_ ?_
  · intro c
    simp
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem pderiv_embedded_eq_embedded_derivative (H : (symplectic_change_of_basis K)[X]) : MvPolynomial.pderiv (1 : Fin 3) (eval_substitute_x1 H) = eval_substitute_x1 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [eval_substitute_x1, Polynomial.eval₂_add, map_add, derivative_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [eval_substitute_x1, eval_substitute_x1, Polynomial.eval₂_monomial, derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_rename_var_zero_is_zero, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring
end Point

theorem N_eq_zero : weighted_homogenization_evaluation := by
  intro p _ K _ _ a N diophantine_approximation_condition_form_preservation_diophantine C0 b ξ h_inj_result hhom h_periodic_affine h_is_homogeneous_2
  obtain ⟨α, β, lam, hD⟩ := h_inj_result.data
  have hN : 1 ≤ N := by have := hD.N2; omega
  have logHeight_nat_bound := map_commutes_with_eval_x0 (quotient_is_reduced (p := p) (K := K)) diophantine_approximation_condition_form_preservation_diophantine
  have hf : (MvPolynomial.map quotient_is_reduced (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine)).IsWeightedHomogeneous (fun j => (W_cubed_zero a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (weighted_homogeneous_nat_cast_equiv _ _ _).2 fun d hd => hhom ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have h_coeff_eval2_eq_sum : coeff_of_eval2_result p K diophantine_approximation_condition_form_preservation_diophantine 1 = ∑ j, rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv j (MvPolynomial.map quotient_is_reduced (eval_substitute_x1 diophantine_approximation_condition_form_preservation_diophantine)) ^ p) *
      MvPolynomial.X (j, 1) + rename_to_fin3_fin2_root_height_bounds_3 K C0 := h_inj_result.w_of_EE_identity
  have h1 : (W_cubed_zero a 1 : ℤ) = a := by simp [W_cubed_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← logHeight_nat_bound, h_coeff_eval2_eq_sum]
    exact sum_identity_root_height_bounds_3 p _ C0 h_inj_result.discriminant_of_z
  · rw [← logHeight_nat_bound, commutes_with_pderiv, ← weighted_homogeneous_nat_cast_equiv]
    have h := weighted_homogeneous_preserved_under_map (p := p) (weighted_homogeneous_partial_derivative hf 1)
    convert h using 1
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN]
    ring
  · rw [← logHeight_nat_bound, ← weighted_homogeneous_nat_cast_equiv]
    exact weighted_homogeneous_preserved_under_map hf
  · rw [h_coeff_eval2_eq_sum, ← weighted_homogeneous_nat_cast_equiv]
    refine MvPolynomial.IsWeightedHomogeneous.add (weighted_homogeneous_finset_sum_root_height_bounds_3 _ _ fun j _ => ?_) ?_
    · have h := (weighted_homogeneous_preserved_under_map (p := p) ((weighted_homogeneous_partial_derivative hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) (j, 1))
      convert h using 1
      simp [extended_weight_root_height_bounds_3]
      ring
    · exact weighted_homogeneous_preserved_under_map ((weighted_homogeneous_nat_cast_equiv _ _ _).2 h_inj_result.hom)
  · intro h0 hx hΔ
    have hG := hD.form
    have hxa : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ hx
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have power_series_homogenized_eval : ∀ i, (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)).coeff i ≠ 0 →
        ((diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)).coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have epsilon_bound_v2 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      refine ⟨?_, Nat.mul_le_mul_left a epsilon_bound_v2⟩
      rw [← Nat.mul_sub]
      exact hG.hom i epsilon_bound_v2
    have h_entropy_bound_7 : ∀ i, (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))).coeff i ≠ 0 →
        ((derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧
          a * i ≤ a * (N - 1) :=
      fun i hi => ⟨derivative_coeff_homogeneous_degree_root_height_bounds_3_3 hG i, not_lt.1 fun h => hi (derivative_coeff_vanishes hG i h)⟩
    have hat : eval_polynomial_at_pair (eval_option_to_var (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [eval_embedded_poly_eq_eval2, hy, eval2_homogeneous_factor_x0 power_series_homogenized_eval hx] at h0
      rw [eq_eval2]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (aeval_to_polynomial (lift_zmod_equidistribution_approximation (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced)) (derivative (diophantine_approximation_condition_form_preservation_diophantine.map (MvPolynomial.map quotient_is_reduced))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [eval_eq_mv_eval]
      rw [eval_homogeneous_factor_x0 h_is_homogeneous_2 hx] at hΔ
      exact right_ne_zero_of_mul hΔ
    refine ⟨hat, hd, ?_⟩
    rw [commutes_with_pderiv, pderiv_embedded_eq_embedded_derivative, eval_embedded_poly_eq_eval2, hy, eval2_homogeneous_factor_x0 h_entropy_bound_7 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← eq_eval2, eval_option_to_var, ← Polynomial.derivative_map, ← eval_option_to_var]
    obtain ⟨q, hq⟩ := h_periodic_affine.hb
    have hE := congrArg (fun u : K[X][X] => eval_polynomial_at_pair u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [eval_polynomial_at_pair, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end bounded_height_framework.D
