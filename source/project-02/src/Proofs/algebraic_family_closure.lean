import Proofs.poly_height_degree_bounds
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.polynomial_height_and_algebraicity
open bounded_height_framework.algebraic_independence_bounding MvPolynomial
open scoped Classical

variable (schanuel_style_algebraicity : V.algebraic_independence_bounding.polynomial_l1_norm_height) (D : forcing_relation_axioms) {Γ : reduction_problem_data}
include schanuel_style_algebraicity D

theorem theorem_on_weighted_sum {m : Γ.P → ℤ} (hm : admissible_growth m) : is_section_transcendence_main_implications Γ fun π _ => (m π : ℂ) := constant_bounded_coefficient_sum schanuel_style_algebraicity D hm

theorem nat_cast_family_is_algebraic {n : Γ.P → ℕ} (hn : admissible_growth n) : is_section_transcendence_main_implications Γ fun π _ => (n π : ℂ) :=
  (constant_bounded_coefficient_sum schanuel_style_algebraicity D (m := fun π => (n π : ℤ)) hn.nat_coe_int).congr fun _ _ => (Int.cast_natCast _).symm

theorem zero_family_is_algebraic : is_section_transcendence_main_implications Γ fun _ _ => (0 : ℂ) :=
  (constant_bounded_coefficient_sum schanuel_style_algebraicity D (m := fun _ => (0 : ℤ)) (.const _)).congr fun _ _ => Int.cast_zero.symm

theorem one_family_is_algebraic : is_section_transcendence_main_implications Γ fun _ _ => (1 : ℂ) :=
  (constant_bounded_coefficient_sum schanuel_style_algebraicity D (m := fun _ => (1 : ℤ)) (.const _)).congr fun _ _ => Int.cast_one.symm

theorem aeval_sum_elim_is_algebraic {φ ψ : ∀ π, Γ.X π → ℂ} (h : is_section_transcendence_main_implications Γ φ) (h' : is_section_transcendence_main_implications Γ ψ) (f : MvPolynomial (Unit ⊕ Unit) ℤ) :
    is_section_transcendence_main_implications Γ fun π x => aeval (Sum.elim (fun _ => φ π x) fun _ => ψ π x) f :=
  aeval_preserves_bounded_coefficient_sum schanuel_style_algebraicity D (W := fun _ => Unit ⊕ Unit) (fun _ => f) (.const _) (bounded_sum_direct_sum (bounded_weakening_trivial h) (bounded_weakening_trivial h'))

theorem add_is_algebraic {φ ψ : ∀ π, Γ.X π → ℂ} (h : is_section_transcendence_main_implications Γ φ) (h' : is_section_transcendence_main_implications Γ ψ) : is_section_transcendence_main_implications Γ fun π x => φ π x + ψ π x :=
  (aeval_sum_elim_is_algebraic schanuel_style_algebraicity D h h' (X (.inl ()) + X (.inr ()))).congr fun _ _ => by simp

theorem sub_is_algebraic {φ ψ : ∀ π, Γ.X π → ℂ} (h : is_section_transcendence_main_implications Γ φ) (h' : is_section_transcendence_main_implications Γ ψ) : is_section_transcendence_main_implications Γ fun π x => φ π x - ψ π x :=
  (aeval_sum_elim_is_algebraic schanuel_style_algebraicity D h h' (X (.inl ()) - X (.inr ()))).congr fun _ _ => by simp

theorem mul_is_algebraic {φ ψ : ∀ π, Γ.X π → ℂ} (h : is_section_transcendence_main_implications Γ φ) (h' : is_section_transcendence_main_implications Γ ψ) : is_section_transcendence_main_implications Γ fun π x => φ π x * ψ π x :=
  (aeval_sum_elim_is_algebraic schanuel_style_algebraicity D h h' (X (.inl ()) * X (.inr ()))).congr fun _ _ => by simp

theorem neg_is_algebraic {φ : ∀ π, Γ.X π → ℂ} (h : is_section_transcendence_main_implications Γ φ) : is_section_transcendence_main_implications Γ fun π x => -φ π x :=
  (aeval_sum_elim_is_algebraic schanuel_style_algebraicity D h h (-X (.inl ()))).congr fun _ _ => by simp

theorem pow_is_algebraic {φ : ∀ π, Γ.X π → ℂ} {n : Γ.P → ℕ} (h : is_section_transcendence_main_implications Γ φ) (hn : admissible_growth n) : is_section_transcendence_main_implications Γ fun π x => φ π x ^ n π :=
  (aeval_preserves_bounded_coefficient_sum schanuel_style_algebraicity D (W := fun _ => Unit) (fun π => X () ^ n π)
    (degree_function_is_well_founded (g := fun π => n π * 1) (hn.mul (.const 1)) fun π => height_of_pow schanuel_style_algebraicity (X_is_unit schanuel_style_algebraicity _) _) (bounded_weakening_trivial h)).congr
    fun _ _ => by simp

omit schanuel_style_algebraicity D in
theorem eq_inv_iff_mul_eq_one_or_zero (a φ : ℂ) : a = φ⁻¹ ↔ a * φ = 1 ∨ (φ = 0 ∧ a = 0) := by
  rcases eq_or_ne φ 0 with h | h
  · simp [h]
  · rw [mul_eq_one_iff_eq_inv₀ h]
    simp [h]

theorem inv_is_algebraic {φ : ∀ π, Γ.X π → ℂ} (h : is_section_transcendence_main_implications Γ φ) : is_section_transcendence_main_implications Γ fun π x => (φ π x)⁻¹ :=
  bounded_naturality_characterization D fun _ ρ _ ha => (D.or (bounded_extensionality D (mul_is_algebraic schanuel_style_algebraicity D ha (h.pull ρ)) (one_family_is_algebraic schanuel_style_algebraicity D))
    (D.and (bounded_extensionality D (h.pull ρ) (zero_family_is_algebraic schanuel_style_algebraicity D)) (bounded_extensionality D ha (zero_family_is_algebraic schanuel_style_algebraicity D)))).congr fun _ _ => eq_inv_iff_mul_eq_one_or_zero _ _

theorem div_is_algebraic {φ ψ : ∀ π, Γ.X π → ℂ} (h : is_section_transcendence_main_implications Γ φ) (h' : is_section_transcendence_main_implications Γ ψ) : is_section_transcendence_main_implications Γ fun π x => φ π x / ψ π x :=
  (mul_is_algebraic schanuel_style_algebraicity D h (inv_is_algebraic schanuel_style_algebraicity D h')).congr fun _ _ => div_eq_mul_inv _ _

omit schanuel_style_algebraicity in
theorem ite_is_algebraic {R : ∀ π, Γ.X π → Prop} {φ ψ : ∀ π, Γ.X π → ℂ} [∀ π x, Decidable (R π x)] (hR : norm_decomposition Γ R)
    (h : is_section_transcendence_main_implications Γ φ) (h' : is_section_transcendence_main_implications Γ ψ) : is_section_transcendence_main_implications Γ fun π x => if R π x then φ π x else ψ π x :=
  bounded_naturality_characterization D fun _ ρ _ ha => (D.or (D.and (hR.pull ρ) (bounded_extensionality D ha (h.pull ρ)))
    (D.and (D.not (hR.pull ρ)) (bounded_extensionality D ha (h'.pull ρ)))).congr fun π x => by
      by_cases hc : R (ρ.par π) (ρ.pt x) <;> simp [hc]

end bounded_height_framework.algebraic_independence_bounding.polynomial_height_and_algebraicity
