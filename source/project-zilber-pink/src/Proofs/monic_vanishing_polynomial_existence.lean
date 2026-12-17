module
public import Proofs.algebraic_relation_fiber
public import Proofs.poly_line_interpolation
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework.ring_localization_derivation

private def eval_at_derivation (x : invertible_matrix_opens g) : localized_ring_gaussian_theta_transformations g →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : invertible_matrix_opens g => ℂ) x).comp (localized_ring_gaussian_theta_transformations g).val

private theorem ring_hom_comp_equals_mv_eval {M : ℕ} (N : integral_frame_structure g M) (x : invertible_matrix_opens g) :
    (eval_at_derivation x).toRingHom.comp (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom =
      MvPolynomial.eval fun i => (N.four_point_cayley_matrix i).1 x := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp [eval_at_derivation]

private theorem polynomial_eval2_equals_mapped_eval {M : ℕ} (N : integral_frame_structure g M) (x : invertible_matrix_opens g) (y : localized_ring_gaussian_theta_transformations g)
    (ν : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ)) :
    (Polynomial.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom y ν).1 x =
      (ν.map (MvPolynomial.eval fun i => (N.four_point_cayley_matrix i).1 x)).eval (y.1 x) := by
  have := Polynomial.hom_eval₂ ν (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom (eval_at_derivation x).toRingHom y
  rw [ring_hom_comp_equals_mv_eval] at this
  rw [Polynomial.eval_map]
  exact this

theorem integral_frame_structure.existence_of_monic_vanishing_polynomial {M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∀ (N : integral_frame_structure g M) (y : localized_ring_gaussian_theta_transformations g), y ∈ adjoin_theta_series_subalgebra g M →
      ∃ (ν : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ)) (δ : MvPolynomial (extended_domain_as_option g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : invertible_matrix_opens g, (∀ i, (N.four_point_cayley_matrix i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  classical
  intro N y hy
  obtain ⟨δ, K, hδ, hcard, hdiff, hbound⟩ := integral_frame_structure.fiber_card_and_growth_bound hL N y hy
  have hex : ∀ j, ∃ q : MvPolynomial (extended_domain_as_option g) ℂ, ∀ w, MvPolynomial.eval w δ ≠ 0 →
      N.fiber_elementary_symmetric y j w = MvPolynomial.eval w q := fun j => by
    obtain ⟨C, D, hb⟩ := hbound j
    exact differentiable_function_on_nonzero_locus_is_polynomial hδ (hdiff j) hb
  choose p hp using hex
  let q : ℕ → MvPolynomial (extended_domain_as_option g) ℂ := fun j => if j = 0 then 1 else p j
  have hq : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ (hf : (N.fiber_of_map_gaussian_theta_transformations y w).Finite) (j : ℕ),
      MvPolynomial.eval w (q j) = hf.toFinset.val.esymm j := by
    intro w hw hf j
    by_cases hj : j = 0
    · subst hj; simp [q, Multiset.esymm]
    · simp [q, hj, ← hp j w hw, integral_frame_structure.fiber_elementary_symmetric, hf]
  let ν : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ) :=
    ∑ j ∈ Finset.range (K + 1), Polynomial.C ((-1) ^ j * q j) * Polynomial.X ^ (K - j)
  have hν : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ hf : (N.fiber_of_map_gaussian_theta_transformations y w).Finite, hf.toFinset.card = K →
      ν.map (MvPolynomial.eval w) = (hf.toFinset.val.map fun t => Polynomial.X - Polynomial.C t).prod := by
    intro w hw hf hK
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Finset.card_val, hK]
    simp only [ν, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hq w hw hf j, mul_assoc]
  refine ⟨ν, δ, ?_, hδ, ?_, ?_⟩
  · have h0 : Polynomial.C ((-1 : MvPolynomial (extended_domain_as_option g) ℂ) ^ 0 * q 0) * Polynomial.X ^ (K - 0) =
        Polynomial.X ^ K := by simp [q]
    simp only [ν]
    rw [Finset.sum_range_succ', h0, add_comm]
    refine (Polynomial.monic_X_pow K).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe K)).2 fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 (by omega))
  ·
    have hD : MvPolynomial.aeval N.four_point_cayley_matrix δ ≠ 0 := fun h0 =>
      hδ (algebraicIndependent_iff_injective_aeval.1 N.pi_z_algebraically_independent (h0.trans (map_zero _).symm))
    have hmul : Polynomial.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom y ν * MvPolynomial.aeval N.four_point_cayley_matrix δ = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      show (Polynomial.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom y ν).1 x * (MvPolynomial.aeval N.four_point_cayley_matrix δ).1 x = 0
      have rep_zero_witness := RingHom.congr_fun (ring_hom_comp_equals_mv_eval N x) δ
      change (MvPolynomial.aeval N.four_point_cayley_matrix δ).1 x = _ at rep_zero_witness
      rw [rep_zero_witness, polynomial_eval2_equals_mapped_eval]
      by_cases hw : MvPolynomial.eval (fun i => (N.four_point_cayley_matrix i).1 x) δ = 0
      · rw [hw, mul_zero]
      obtain ⟨hf, hK⟩ := hcard _ hw
      rw [hν _ hw hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero, zero_mul]
      rw [Multiset.map_map, Multiset.mem_map]
      exact ⟨y.1 x, hf.mem_toFinset.2 ⟨x, fun i => rfl, rfl⟩, by simp⟩
    exact (mul_eq_zero.1 hmul).resolve_right hD
  · intro w₀ hw₀ y₀ hy₀
    obtain ⟨hf, hK⟩ := hcard w₀ hw₀
    rw [hν w₀ hw₀ hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
      Multiset.mem_map] at hy₀
    obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := hy₀
    have hyv : y₀ = v := by simpa [sub_eq_zero] using cons_le_sum_pairs
    obtain ⟨x, hx, hxv⟩ := hf.mem_toFinset.1 (Finset.mem_def.2 boolean_component_weight)
    exact ⟨x, hx, hxv.trans hyv.symm⟩

theorem integral_frame_structure.uniform_monic_polynomial_existence (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    0 < M → 4 ∣ M → ∀ (N : integral_frame_structure g M) (y : localized_ring_gaussian_theta_transformations g), y ∈ adjoin_theta_series_subalgebra g M →
      ∃ (ν : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ)) (δ : MvPolynomial (extended_domain_as_option g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : invertible_matrix_opens g, (∀ i, (N.four_point_cayley_matrix i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  obtain ⟨c, M₀, h_continuous_bound⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM omega1_relation h_matroid_closure_2 => integral_frame_structure.existence_of_monic_vanishing_polynomial (h_continuous_bound M hM omega1_relation h_matroid_closure_2)⟩

end bounded_height_framework.gaussian_theta_transformations
