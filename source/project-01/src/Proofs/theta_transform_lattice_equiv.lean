import Proofs.twisted_sum_periodicity
import Proofs.pair_component_lift
import Proofs.computable_function_closure
import Proofs.additive_spec_hom

namespace vanishing_ideal_cone_geometry.triple_constraint_set

open Complex ComplexConjugate NumberField galois_stabilizer_arithmetic axiom_bundle ring_automorphism_lifting ring_automorphism_lifting.K
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}

open approximation_hypotheses_valuation_definitions twisted_sum_lattice Matrix in
theorem index_type_constructor {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : V n → ℂ} (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω') (hm : Even m) (hF : structure_differentiable_at_zero Ω 1 F) (hF' : structure_differentiable_at_zero Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, sqrt_eight_lambda_eta 1 ((m : ℝ) • lattice_span l) F = F) (hl' : ∀ l, sqrt_eight_lambda_eta 1 ((m : ℝ) • lattice_span l) F' = F')
    (T : V n →ₗ[ℝ] V n) (Λ : AddSubgroup (V n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (lattice_span l) = lattice_span (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (lattice_span l) = (m : ℝ) • lattice_span l' → ∃ l'', lattice_span l = (m : ℝ) • lattice_span l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (T a) (T b)))
    (h₅ : ∀ l, lattice_span l ∈ Λ) (h₆ : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms n m, scaled_y0 b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (relation_data_fast_growing_bounds_algebraic Ω a) = d * relation_data_fast_growing_bounds_algebraic Ω' (T a) := by
  have k : (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((theta_projection_sum_identity (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := theta_projection_eigenvalue h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := m_smul_in_image b
  have hu' : (m : ℝ) • T (scaled_y0 b) = lattice_span (u + (2 : ℤ) • U u) := by rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := twisted_sum_proportional h' hm hF' hl' hu'
  choose r hr using fun c : extended_index_type_sieve_bilinear_intersection_axioms n m => subgroup_map (m := m) (up c + (2 : ℤ) • U (up c))
  choose w hw using fun c => hr c 0
  simp only [show up (0 : extended_index_type_sieve_bilinear_intersection_axioms n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (up c + (-1 : ℤ) • up c') (w c + (-1 : ℤ) • w c') (by
      rw [isogeny_addition_formula, embed_int_smul, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [isogeny_addition_formula, embed_int_smul]
      push_cast
      module)
    rw [← Int.cast_natCast, ← embed_int_smul] at hl
    exact cancel_integer_shift (l := l) (by rw [← injective_of_lift_map hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (relation_data_fast_growing_bounds_algebraic Ω a) = c * c₁ * relation_data_fast_growing_bounds_algebraic Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - scaled_y0 b))
    have e' := congrFun hc' (T (a - scaled_y0 b))
    rw [twisted_sum_lattice.Q, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => ex (-2 * sym (T (scaled_y0 b)) (lattice_span (up c))) • S (up c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ => (twisted_sum_lattice.affine_transform hm hl' hu' (up (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [P, S, sqrt_eight_lambda_eta, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (exp_complex_nonzero (sym (T (scaled_y0 b)) (T (a - scaled_y0 b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (up l))
    rw [map_neg, map_add, sym_neg_left, sym_neg_left, sym_add_left_theta_exponential_symmetry, sym_add_left_theta_exponential_symmetry, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), exp_int_one, map_zpow₀, map_neg,
      map_one, ← exp_int_one, ex_periodic_mod_two (s := ((up l + (2 : ℤ) • U (up l)).1 ⬝ᵥ
        (up l + (2 : ℤ) • U (up l)).2 : ℤ)) (t := ((up l).1 ⬝ᵥ (up l).2 : ℤ))
        ((up l).1 ⬝ᵥ (U (up l)).2 + (U (up l)).1 ⬝ᵥ (up l).2 + 2 * ((U (up l)).1 ⬝ᵥ (U (up l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end vanishing_ideal_cone_geometry.triple_constraint_set
