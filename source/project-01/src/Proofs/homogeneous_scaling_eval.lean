import Proofs.homogeneous_power_series_eval
import Proofs.dihedral_perturbation_bounds_2
import Proofs.complexity_bound_genus
import Proofs.theta_function_lattice_2
import Proofs.empty_module

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

open multivariable_power_series_bounds

section
variable {ι : Type} {w : ι → ℕ × ℕ} {G : MvPolynomial ι ℂ} {j l : ℕ} (h : G.IsWeightedHomogeneous w (j, l))
include h

theorem eval_homogeneous_scaling_matrix_quadratic_forms_2 (s t : ℂ) (x : ι → ℂ) :
    eval (fun i => s ^ (w i).1 * t ^ (w i).2 * x i) G = s ^ j * t ^ l * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at e
  simp only [mul_pow, ← pow_mul', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show j = _ from e.1.symm, show l = _ from e.2.symm, mul_left_comm]
  rfl

theorem eval_is_homogeneous (one : ∀ i, (w i).1 + (w i).2 = 1) : G.IsHomogeneous (j + l) := fun d hd => by
  have e := h hd
  rw [Finsupp.weight_apply, Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at e
  rw [show j = _ from e.1.symm, show l = _ from e.2.symm, ← Finset.sum_add_distrib, Finsupp.weight_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [← mul_add, one]

end

theorem exists_even_bound_with_embedding (g M : ℕ) : ∃ N, 2 * def_factorial_power_bound g ≤ N ∧ Even N ∧ N ≠ 0 ∧
    ∃ ρ : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g N, ∀ τ z c, theta_series_with_shift_gaussian_theta_transformations_3 N τ z (ρ c) = theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
  have pos : 0 < 2 * def_factorial_power_bound g := by
    unfold def_factorial_power_bound
    positivity
  generalize hk : 2 * def_factorial_power_bound g = k at pos
  have lt (i : Fin M) : i * k < max M 1 * k := Nat.mul_lt_mul_of_pos_right (lt_max_of_lt_left i.2) pos
  have e (i : Fin M) : ((i * k : ℕ) : ℂ) / (max M 1 * k : ℕ) = (i : ℕ) / M := by
    rw [max_eq_left i.pos, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 pos.ne')]
  exact ⟨max M 1 * k, Nat.le_mul_of_pos_left _ (by omega), (hk ▸ even_two_mul _ : Even k).mul_left _, by positivity,
    fun c => (fun i => ⟨_, lt (c.1 i)⟩, fun i => ⟨_, lt (c.2 i)⟩), fun τ z c => by simp only [theta_series_with_shift_gaussian_theta_transformations_3, e]⟩

theorem weighted_homogeneous_linear_independence_bound_instance : weighted_homogeneous_linear_independence_bound := by
  intro g M
  obtain ⟨N, hN, even, N₀, ρ, hρ⟩ := exists_even_bound_with_embedding g M
  obtain ⟨S, _, X, -, -, size, -, -, -, s₀, _, mvpoly_eq_sum_monomials_from_support⟩ := existence_system_sym2_direct_sum hN even
  obtain ⟨Y, dom, -, val⟩ := X.constructs_abelian_scheme_from_data (χ := Empty.elim) (e := 0) (n := 0) size (by simp)
  generalize exponential_bound_multivariable_power_series_bounds _ _ _ _ = B at Y dom val
  have ne {τ} (h : symmetric_positive_definite_imaginary τ) (z) : ∃ b, theta_series_with_shift_gaussian_theta_transformations_3 (g := g) N τ z b ≠ 0 := by
    obtain ⟨P, hP⟩ := h.lift_equiv_from_images
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨d, d₀, hd⟩ := theta_function_proportional_to_lattice_sum (M := N) h a
    exact (Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients h even N₀ a)).imp fun b o => by
      rw [hP, hd]
      exact mul_ne_zero (mul_ne_zero d₀ (complex_exp_ne_zero_complex_exponential_fundamentals _)) o
  refine ⟨(Fintype.card ((extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) × S) * (B ^ 2) ^ (g * (g + 1) / 2 + g) : ℕ), fun j l s hs hi => ?_⟩
  let r (u : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) := rename (R := ℂ) (Sum.elim (fun c => (.inl false, ρ c, u.2))
    fun c => ((.inl false, u.1, ρ c) : (Bool ⊕ (Option (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N)) × _))
  have li : LinearIndependent ℂ fun (G : s) (x : (_ × S) × (Sym2 (Fin g) ⊕ Fin g → Fin (B ^ 2 * (j + l) + 1))) =>
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (aeval (Y.system_power_series x.1.2) (r x.1.1 G)) := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun p => ?_)
    have bi : (∑ G : s, c G • G.1).IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l) :=
      (weightedHomogeneousSubmodule ℂ _ _).sum_mem fun G _ => Submodule.smul_mem _ _ (hs G G.2)
    obtain ⟨ξ, hξ, base, fibre, -⟩ := mvpoly_eq_sum_monomials_from_support (p.1.1, p.2) p.1.2
    obtain ⟨a, ha⟩ := ne p.1.2 0
    obtain ⟨b, hb⟩ := ne p.1.2 p.2
    have E₀ : multivariable_exponential_character X.denominator ξ ≠ 0 := Complex.exp_ne_zero _
    have zero := Y.eval_zero_iff_homogeneous (P := r (a, b) _)
      (eval_is_homogeneous bi (by rintro (_ | _) <;> rfl)).rename_isHomogeneous (fun t d hd => by
        simpa [map_sum] using congrFun hc (((a, b), t), fun i => ⟨d i, Nat.lt_succ_of_le ((d.le_degree i).trans hd)⟩))
      _ ⟨s₀, ξ, dom ▸ hξ, 1, one_ne_zero, rfl⟩
    rw [eval_rename, show _ ∘ _ = fun i => (multivariable_exponential_character X.denominator ξ * theta_series_with_shift_gaussian_theta_transformations_3 N p.1.1 p.2 b) ^
        (weight_homogeneous_pair g M i).1 * (multivariable_exponential_character X.denominator ξ * theta_series_with_shift_gaussian_theta_transformations_3 N p.1.1 0 a) ^ (weight_homogeneous_pair g M i).2 *
          evaluation_map_gaussian_theta_transformations_2 M p.1.1 p.2 i from funext (by
        rintro (i | i) <;>
          simp [val, analytic_family_structure_multivariable_power_series_bounds.dual_span_set, base, fibre, weight_homogeneous_pair, evaluation_map_gaussian_theta_transformations_2, eval_tau_at_c, theta_series_zero_linear_term, hρ] <;>
            ring), eval_homogeneous_scaling_matrix_quadratic_forms_2 bi, mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero _ (mul_ne_zero E₀ hb))
      (pow_ne_zero _ (mul_ne_zero E₀ ha)))] at zero
    simpa [map_sum, aeval_eq_eval] using zero
  have := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Sym2.card,
    Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (g + 1)]
    at this
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_assoc, ← mul_pow]
  exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.one_le_pow _ _ Y.pos) _) _))

end matrix_quadratic_forms_2
