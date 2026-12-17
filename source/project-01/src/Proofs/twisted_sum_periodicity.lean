import Proofs.complex_exp_symmetry_2

namespace vanishing_ideal_cone_geometry

open Complex ring_automorphism_lifting ring_automorphism_lifting.K
namespace twisted_sum_lattice

open approximation_hypotheses_valuation_definitions Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

noncomputable def Q (m : ℕ) (β : V n) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : extended_index_type_sieve_bilinear_intersection_axioms n m, ex (-2 * sym β (lattice_span (up c))) • S (up c) F

theorem affine_transform (hm : Even m) (hl : ∀ l, sqrt_eight_lambda_eta 1 ((m : ℝ) • lattice_span l) F = F) {β : V n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = lattice_span u) (c c' : (n → ℤ) × (n → ℤ)) :
    ex (-2 * sym β (lattice_span (c + (m : ℤ) • c'))) • S (c + (m : ℤ) • c') F =
      ex (-2 * sym β (lattice_span c)) • S c F := by
  rw [theta_periodic_mod_even_m hm hl]
  congr 1
  refine ex_periodic_mod_two (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [isogeny_addition_formula, embed_int_smul, sym_add_right_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, ← sym_smul_left_theta_exponential_symmetry, Int.cast_natCast, hu,
    sym_of_embed_pair_formula]
  push_cast
  ring

theorem twisted_sum_proportional [NeZero m] (h : symmetric_positive_definite_imaginary Ω) (hm : Even m) (hF : structure_differentiable_at_zero Ω 1 F)
    (hl : ∀ l, sqrt_eight_lambda_eta 1 ((m : ℝ) • lattice_span l) F = F) {β : V n} {u : (n → ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = lattice_span u) : ∃ c : ℂ, Q m β F = c • sqrt_eight_lambda_eta 1 β (relation_data_fast_growing_bounds_algebraic Ω) := by
  have h₁ : structure_differentiable_at_zero Ω 1 (Q m β F) := Finset.sum_induction _ _ (fun _ _ => structure_differentiable_at_zero.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.sqrt_eight_lambda_eta h _).smul _).smul _
  have h₂ : ∀ l, sqrt_eight_lambda_eta 1 (lattice_span l) (Q m β F) =
      ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym β (lattice_span l)) • Q m β F := by
    intro l
    rw [Q, sum_compat, ← sum_shift_invariance_theta_exponential_symmetry (fun c => ex (-2 * sym β (lattice_span c)) • S c F) (affine_transform hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_compat_theta_exponential_symmetry, theta_shift_lattice_action, smul_comm, smul_smul (ex (2 * _)), ← ex_additive_law, isogeny_addition_formula, sym_add_right_theta_exponential_symmetry]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.unique_2 (h₁.sqrt_eight_lambda_eta h (-β)) fun l => by
    have e := congrArg (sqrt_eight_lambda_eta 1 (-β)) (h₂ l)
    rw [gaussian_shift_composition, smul_compat_theta_exponential_symmetry, smul_compat_theta_exponential_symmetry, exp_int_one, smul_comm, ← inv_smul_eq_iff₀ (exp_complex_nonzero _)] at e
    rw [← e, gaussian_shift_composition, add_comm, smul_smul, sym_antisymmetric_theta_exponential_symmetry (lattice_span l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (exp_complex_nonzero _), ← ex_additive_law]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← smul_compat_theta_exponential_symmetry, ← hc, gaussian_shift_composition, sym_neg_left, sym_self_zero_theta_exponential_symmetry, add_neg_cancel, one_zero_id]
  simp [ex_zero]

omit [Fintype n] [DecidableEq n] in
theorem injective_of_lift_map : Function.Injective (lattice_span (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem cancel_integer_shift {c c' : extended_index_type_sieve_bilinear_intersection_axioms n m} {l : (n → ℤ) × (n → ℤ)} (e : up c = up c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end twisted_sum_lattice

variable {κ N : ℕ} {σ : RingAut ℂ} {τ : ℂ}
end vanishing_ideal_cone_geometry
