import Proofs.quadratic_form_annihilator
import Proofs.kernel_lattice_approximation
import Proofs.polynomial_vanishing_bound

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K

section
open ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix

variable {g M q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

private theorem periodic_eigenform_structure.negation_predicate_preservation (h : periodic_eigenform_structure M Ω q F) : periodic_eigenform_structure M Ω q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.c_prime_is_valid
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [f₂, omega_form_neg, Prod.fst_neg, real_to_complex_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  · rw [← congrFun (h.period (-l)) _, show (M : ℝ) • lattice_span (-l) = -((M : ℝ) • lattice_span l) by ext <;> simp [lattice_span]]
    simp only [sqrt_eight_lambda_eta, neg_add, sym_neg_left, sym_antisymmetric_theta_exponential_symmetry _ (-a), ← sym_antisymmetric_theta_exponential_symmetry]

private theorem periodic_eigenform_structure.integer_multiples_vanish (sym_implies : symmetric_positive_definite_imaginary Ω) (hM : Even M) (M₀ : M ≠ 0) (h : periodic_eigenform_structure M Ω q F) (q₀ : q ≠ 0)
    {a : V (Fin g)} (zero : ∀ n : ℕ, F (n • a) = 0) (n : ℤ) : F (n • a) = 0 := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using zero n
  let J := ((q + q + (q + q)) * M ^ 2) ^ g
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients sym_implies hM M₀ ((J + n) • -a - J • a))
  have k := (h.shifted_product_valuation_bound sym_implies (mul_one q ▸ (theta_weighted_homogeneous sym_implies hM b).pow q) (J • a)).vanishing_extension_from_finite_range sym_implies hM M₀
    (by omega) (a := -a) (fun i hi => by
      rw [smul_neg, neg_add_eq_sub, ← sub_nsmul a hi.le |>.trans (sub_eq_add_neg _ _).symm, zero, zero_mul]) (J + n)
  have e : (J + n) • -a + J • a = -(n : ℤ) • a := by
    rw [add_smul, neg_smul, natCast_zsmul, smul_neg, smul_neg]
    abel
  exact e ▸ (mul_eq_zero.1 k).resolve_right (pow_ne_zero q hb)

private theorem existence_of_projection_and_period (sym_implies : symmetric_positive_definite_imaginary Ω) (hM : Even M) (M₀ : M ≠ 0) (q₀ : q ≠ 0) {H : AddSubgroup (V (Fin g))}
    (cut : ∀ y, (∀ F x, periodic_eigenform_structure M Ω q F → (∀ h ∈ H, F (x + h) = 0) → F (x + y) = 0) → y ∈ H) :
    ∃ (p : _) (δ : ℕ), spectral_projection_structure Ω p ∧ δ ≠ 0 ∧ (∀ x, p x ∈ H) ∧
      ∀ x ∈ H, ∃ l, δ • (x - p x) = (M : ℝ) • lattice_span l := by
  have q₁ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₀ := mul_ne_zero q₀ M₀
  let H' := H.comap (DistribSMul.toAddMonoidHom _ ((q : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * q : ℝ) • a ∈ H' ↔ a ∈ H := by
    change ((q : ℝ)⁻¹ * 2⁻¹) • (2 * q : ℝ) • a ∈ H ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero q₁)]
  obtain ⟨p, hp, range, index⟩ := main_approximation_statement_as_theorem g (2 * (q * M)) Ω H' {G | periodic_eigenform_structure _ Ω 1 G ∧ ∀ x ∈ H', G x = 0}
    sym_implies (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy => cut _ fun F x hF z => by
        obtain ⟨u, u₀, hu⟩ := (periodic_eigenform_structure.loc_scale (r := q) (sq q ▸ hF.pow q) q₀).existence_delta_D_K sym_implies (hM.mul_left q) N₀
          ((q : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ q₁, smul_smul (q : ℝ)⁻¹ 2⁻¹, Pi.pow_apply] at hu
        exact pow_eq_zero_iff q₀ |>.1 (eq_zero_of_ne_zero_of_mul_right_eq_zero u₀
          (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left ((pow_eq_zero_iff q₀).2 (z _ ha)) _⟩))⟩
  refine ⟨p, _, hp, (tower_exponent_bound_matrix_quadratic_forms g (2 * (q * M)) ^ 2).factorial_ne_zero, fun x => ?_, fun x hx => ?_⟩
  · rw [← mem, ← map_smul]
    exact range _
  · refine (index _ ((mem x).2 hx)).imp fun l hl => smul_right_injective _ (mul_ne_zero two_ne_zero q₁) ?_
    rw [map_smul, ← smul_sub, smul_comm, Nat.cast_mul, Nat.cast_mul, ← mul_assoc _ (q : ℝ),
      mul_smul _ (M : ℝ)] at hl
    exact hl

end

private def scaled_lattice_subgroup {C : Type} [AddCommGroup C] (Z : Set C) (b : C) : AddSubgroup C where
  carrier := {y | ∀ c, (∀ n : ℤ, c + n • b ∈ Z) → c + y ∈ Z ∧ c - y ∈ Z}
  zero_mem' c h := by simpa using h 0
  neg_mem' {y} hy c h := by simpa [sub_eq_add_neg] using (hy c h).symm
  add_mem' {y y'} hy hy' c h := by
    have k (n : ℤ) := hy (c + n • b) fun m => by simpa only [add_assoc, ← add_smul] using h (n + m)
    rw [← add_assoc, ← sub_sub]
    exact ⟨(hy' _ fun n => add_right_comm c _ y ▸ (k n).1).1, (hy' _ fun n => add_sub_right_comm c _ y ▸ (k n).2).2⟩

theorem main_existence_with_symmetry {g M q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : symmetric_positive_definite_imaginary Ω) (hM : Even M) (M₀ : M ≠ 0)
    {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, periodic_eigenform_structure M Ω q F) (q₀ : q ≠ 0) (ne : ∃ F ∈ S, F ≠ 0) {a : V (Fin g)}
    (zero : ∀ F ∈ S, ∀ n : ℕ, F (n • a) = 0) {C : Type} [AddCommGroup C] {j : V (Fin g) →+ C}
    (mvpoly_eq_sum_monomials_from_support : Function.Surjective j) (period : ∀ l, j ((M : ℝ) • lattice_span l) = 0) {Z : Set C}
    (morphism_evaluation_at_points : ∀ x, j x ∈ Z ↔ ∀ F ∈ S, F x = 0) : ∃ (p : _) (δ : ℕ), spectral_projection_structure Ω p ∧ p ≠ LinearMap.id ∧ δ ≠ 0 ∧
      (∀ l, ∃ l', δ • p (lattice_span l) = lattice_span l') ∧ (∃ x, δ • j a = j (p x)) ∧
      ∀ u : C ≃+ C, u (j a) = j a → (∀ y, u y ∈ Z ↔ y ∈ Z) → ∀ x, ∃ x', u (j (p x)) = j (p x') := by
  obtain ⟨p, δ, hp, δ₀, range, index⟩ := existence_of_projection_and_period sym_implies hM M₀ q₀ (H := (scaled_lattice_subgroup Z (j a)).comap j)
    fun y hy c hc => by
      obtain ⟨x, rfl⟩ := mvpoly_eq_sum_monomials_from_support c
      rw [← map_add, ← map_sub, morphism_evaluation_at_points, morphism_evaluation_at_points]
      refine ⟨fun F hF => hy F x (hS F hF) fun h hh => (morphism_evaluation_at_points _).1 (map_add j x h ▸ (hh _ hc).1) F hF, fun F hF => ?_⟩
      have k := hy _ (-x) (hS F hF).negation_predicate_preservation fun h hh => by
        rw [neg_add, neg_neg, ← sub_eq_add_neg]
        exact (morphism_evaluation_at_points _).1 (map_sub j x h ▸ (hh _ hc).2) F hF
      rwa [neg_add, neg_neg, ← sub_eq_add_neg] at k
  have delta_smul_eq {y} (hy : j y ∈ scaled_lattice_subgroup Z (j a)) : δ • j y = j (p (δ • y)) := by
    obtain ⟨l, hl⟩ := index y hy
    rw [← sub_eq_zero, map_nsmul, map_nsmul, ← smul_sub, ← map_sub, ← map_nsmul, hl, period]
  refine ⟨p, δ, hp, ?_, δ₀, fun l => ?_, ⟨_, delta_smul_eq fun c h => ?_⟩, fun u twisted_action_on_triple twisted_action x => ?_⟩
  · rintro rfl
    obtain ⟨F, hF, F₀⟩ := ne
    refine F₀ (funext fun x => (morphism_evaluation_at_points x).1 ?_ F hF)
    refine zero_add (j x) ▸ (range x 0 fun n => ?_).1
    rw [zero_add, ← map_zsmul, morphism_evaluation_at_points]
    exact fun G hG => (hS G hG).integer_multiples_vanish sym_implies hM M₀ q₀ (zero G hG) n
  · obtain ⟨l', hl⟩ := index ((M : ℝ) • lattice_span l) (by rw [AddSubgroup.mem_comap, period]; exact zero_mem _)
    rw [map_smul, ← smul_sub, smul_comm] at hl
    refine ⟨(δ : ℤ) • l + (-1 : ℤ) • l', ?_⟩
    rw [approximation_hypotheses_valuation_definitions.isogeny_addition_formula, approximation_hypotheses_valuation_definitions.embed_int_smul, approximation_hypotheses_valuation_definitions.embed_int_smul, ← smul_right_injective _ (Nat.cast_ne_zero.2 M₀) hl]
    simp [smul_sub, Nat.cast_smul_eq_nsmul]
  · simpa [sub_eq_add_neg] using And.intro (h 1) (h (-1))
  · obtain ⟨y, hy⟩ := mvpoly_eq_sum_monomials_from_support (u (j (p ((δ : ℝ)⁻¹ • x))))
    refine ⟨δ • y, .trans ?_ (delta_smul_eq fun c h => ?_)⟩
    · rw [hy, ← map_nsmul, ← map_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_inv_smul₀ (Nat.cast_ne_zero.2 δ₀)]
    · obtain ⟨c, rfl⟩ := u.surjective c
      rw [hy, ← map_add, ← map_sub, twisted_action, twisted_action]
      exact range _ c fun n => (twisted_action _).1 (by rw [map_add, map_zsmul, twisted_action_on_triple]; exact h n)

end matrix_quadratic_forms_2
