import Proofs.intermediate_field_bound
import Proofs.bounded_degree_extension
import Proofs.gaussian_theta_ideal_prime

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations NumberField Module MvPolynomial IntermediateField

variable {g M : ℕ}

private theorem prime_ideal_quotient_field_exists_matrix_quadratic_forms {L R : Type} [Field L] [CommRing R] [Algebra L R] (I : Ideal R) [I.IsPrime] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra L K) (π : R →ₐ[L] K), ∀ G, π G = 0 ↔ G ∈ I :=
  ⟨FractionRing (R ⧸ I), inferInstance, inferInstance, (IsScalarTower.toAlgHom L (R ⧸ I) _).comp (Ideal.Quotient.mkₐ L I),
    fun _ => (FaithfulSMul.algebraMap_eq_zero_iff (R ⧸ I) _).trans Ideal.Quotient.eq_zero_iff_mem⟩

theorem transcendence_degree_bound_matrix_quadratic_forms_3 (hM : 0 < M) (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) : ∃ δ : ℕ,
    ∀ Ω : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag Ω → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
      (y : derivation_rank_kernel_structure g M → L), proportional_to_embedding i (theta_series_zero_linear_term M Ω) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), kernel_equals_evaluation_ideal L i Ω M F ρ →
      ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
        [Algebra (intermediate_field_from_ratio hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
        [IsScalarTower L (intermediate_field_from_ratio hM ρ) K''] (a : Fin (g + 1) → derivation_rank_kernel_structure g M → L'')
        (u : Fin (g + 1) → K''), (∀ j, u j = ∑ c, algebraMap L'' K'' (a j c) *
          algebraMap (intermediate_field_from_ratio hM ρ) K'' ⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩) →
        adjoin L'' (Set.range (algebraMap (intermediate_field_from_ratio hM ρ) K'')) = ⊤ →
        AlgebraicIndependent L'' (fun j : Fin g => u j.succ / u 0) →
        FiniteDimensional (adjoin L'' (Set.range fun j : Fin g => u j.succ / u 0)) K'' ∧
          finrank (adjoin L'' (Set.range fun j : Fin g => u j.succ / u 0)) K'' ≤ δ := by
  obtain ⟨t, ht⟩ : ∃ t, t = ((g + 1) * M ^ 2) ^ g := ⟨_, rfl⟩
  have hk : (g + 1) * t ≠ 0 := by rw [ht]; positivity
  obtain ⟨m, hm⟩ := bounded_degree_extension_exists hL h₄ hk
  refine ⟨m * t ^ Fintype.card (derivation_rank_kernel_structure g M),
    fun Ω sym_implies L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a u hu top free => ?_⟩
  obtain ⟨L', _, _, _, z, rfl, rfl, d⟩ := hm Ω sym_implies L i y hy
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
    L'' K'' hu top free).imp_right fun h => h.trans (Nat.mul_le_mul_right _ d)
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

end matrix_quadratic_forms
