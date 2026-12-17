import Proofs.theta_series_quadratic_forms_5
import Proofs.theta_evaluation_bounds

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations Module MvPolynomial IntermediateField

open private prime_ideal_quotient_field_exists_matrix_quadratic_forms from Proofs.transcendence_degree_bound

variable {g M : ℕ}

theorem holds_for_divisible_M (hM : 0 < M) (h₄ : 4 ∣ M) : algebraic_independence_rank_property g M hM (tower_bound_explicit_matrix_quadratic_forms g M) := by
  intro Ω sym_implies L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a top free
  obtain ⟨t, ht⟩ : ∃ t, t = ((g + 1) * M ^ 2) ^ g := ⟨_, rfl⟩
  have hk : (g + 1) * t ≠ 0 := by rw [ht]; positivity
  obtain ⟨L', _, _, _, z, rfl, rfl, d⟩ := field_extension_degree_bound_matrix_quadratic_forms hM.ne' h₄ hk Ω sym_implies L i y hy
  have := ideal_is_prime_matrix_quadratic_forms (M := M) z.i sym_implies
  obtain ⟨K', _, _, π, ker⟩ := prime_ideal_quotient_field_exists_matrix_quadratic_forms (L := L') (extended_vanishing_ideal L' z.i z.Ω M)
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := .of_algebraMap_eq' rfl
  let o : derivation_rank_kernel_structure g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨φ, hφ⟩ := adjoin_ratio_extension ρ ((π.restrictScalars L).comp (mapAlgHom (Algebra.ofId L L')))
    (hρ.trans (Ideal.ext fun G => by
      rw [RingHom.mem_ker (f := AlgHom.comp _ _), AlgHom.comp_apply, AlgHom.restrictScalars_apply, ker,
        extended_vanishing_ideal, extended_vanishing_ideal, RingHom.mem_ker, RingHom.mem_ker, coe_eval₂Hom, coe_eval₂Hom,
        mapAlgHom_apply, eval₂_map]
      rfl)) o
  have ρ₀ : ρ (X o) ≠ 0 := fun e => variable_not_in_ideal_matrix_quadratic_forms _ sym_implies o (hρ.le e)
  have π₀ : π (X o) ≠ 0 := mt (ker _).1 (variable_not_in_ideal_matrix_quadratic_forms _ sym_implies o)
  let _ : Algebra (intermediate_field_from_ratio hM ρ) K' := φ.toAlgebra
  have : IsScalarTower L (intermediate_field_from_ratio hM ρ) K' := .of_algebraMap_eq fun c => (φ.commutes c).symm
  refine (finite_dimensional_adjoin_bound (L := L) (L' := L') (K' := K') (t := t) (o := o)
    (x := fun c => (⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediate_field_from_ratio hM ρ)) ?_ (Subtype.ext (div_self ρ₀)) ?_
    L'' K'' (u := fun j => sum_over_coefficient_times_generator hM ρ (a j)) (fun _ => rfl) top free).imp_right fun h => h.trans ?_
  · refine lift_injective _ ?_
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  · obtain ⟨κ, s, hs, span, ind⟩ := exists_linearIndependent' L' fun f : Fin ((g + 1) * t) → derivation_rank_kernel_structure g M =>
      ∏ j, algebraMap (intermediate_field_from_ratio hM ρ) K' ⟨_, subset_adjoin _ _ ⟨f j, rfl⟩⟩
    let _ := Fintype.ofInjective s hs
    rw [← span, finrank_span_eq_card ind]
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (Nat.pow_lt_pow_left t.lt_succ_self g.succ_ne_zero)
    obtain ⟨c, c₀, hc⟩ := homogeneous_mv_poly_dependency z hM.ne' (even_iff_two_dvd.2 (.trans (by decide) h₄)) hk
      (G := fun b => ∏ j, X (s b j)) (fun b => by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X L' (s b j))
      (h.trans_eq' (by rw [mul_right_comm, mul_pow, ← ht, pow_succ']))
    refine c₀ (funext (Fintype.linearIndependent_iff.1 ind c ?_))
    have e := congrArg (· / π (X o) ^ ((g + 1) * t)) ((ker _).2 hc)
    simp only [map_sum, map_smul, map_prod, zero_div, Finset.sum_div, smul_div_assoc] at e
    refine .trans (Finset.sum_congr rfl fun b _ => congrArg _ ?_) e
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => (hφ _).trans (by simp)
  · rw [tower_bound_explicit_matrix_quadratic_forms, ← ht, show Fintype.card (derivation_rank_kernel_structure g M) = M ^ (2 * g) by simp [two_mul, pow_add]]
    exact Nat.mul_le_mul_right _ d

theorem computable_matrix_quadratic_forms_3 : Computable₂ tower_bound_explicit_matrix_quadratic_forms := by
  have level : Computable fun x : ℕ × ℕ => aux_bound_sq x.1 x.2 := by
    unfold aux_bound_sq
    fun_prop
  have base : Computable fun x : ℕ × ℕ => ((x.1 + 1) * x.2 ^ 2) ^ x.1 := by fun_prop
  have card : Computable fun x : ℕ × ℕ => x.2 ^ (2 * x.1) := by fun_prop
  have index := Computable.fst.pair (number_field_discriminant_height_bounds.computable_function_closure_3.mul Computable.snd (number_field_discriminant_height_bounds.computable_function_closure_3.mul (number_field_discriminant_height_bounds.computable_function_closure_3.computable_succ_computable_function_closure_5 Computable.fst) base))
  have power := number_field_discriminant_height_bounds.computable_function_closure_3.pow base card
  have product := number_field_discriminant_height_bounds.computable_function_closure_3.mul (number_field_discriminant_height_bounds.computable_function_closure_3.comp level index) power
  exact product

end matrix_quadratic_forms
