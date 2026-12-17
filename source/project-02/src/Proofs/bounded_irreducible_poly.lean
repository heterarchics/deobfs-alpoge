import Proofs.extended_scheme_height_props
import Proofs.computable_height_bound_2
import Proofs.bounded_height_approximation

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open Module NumberField IsDedekindDomain smooth_proper_integral_curve scheme_height_bounds scheme_height_bounds.extended_scheme_height_properties

def bounded_irreducible_polynomial_property (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) S (a : ℝ), 2 ≤ C.genus_2 →
  C.good_outside_finset S → finrank ℚ F * A (C.genus_2 + finrank ℚ F) ≤ a → ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
    Irreducible G ∧ quadratic_extension_data (8 * C.genus_2 - 8) z G ∧ sum_log_height_coefficients G ≤ bound S a a a

theorem bounded_irreducible_polynomial_property.mono {A : ℕ → ℕ} (c : Computable A) (h : bounded_irreducible_polynomial_property A) :
    ∃ B, Computable B ∧ Monotone B ∧ bounded_irreducible_polynomial_property B := by
  obtain ⟨B, tower_height_base, power_bound_formula, le⟩ := admissible_growth.computable_nat_implies c
  refine ⟨B, tower_height_base, power_bound_formula, fun F _ _ C S a two good ha => h F C S a two good (le_trans ?_ ha)⟩
  have : A (C.genus_2 + finrank ℚ F) ≤ B (C.genus_2 + finrank ℚ F) := le _
  gcongr

theorem bounded_irreducible_polynomial_property.bounded_poly_implies_bivariate_factorization {A : ℕ → ℕ} (c : Computable A) (h : bounded_irreducible_polynomial_property A) : bounded_degree_bivariate_factorization := by
  obtain ⟨B, tower_height_base, power_bound_formula, h⟩ := h.mono c
  have auxiliary_expr_a23 := admissible_growth.computable_nat_implies tower_height_base
  refine ⟨fun p => 8 * p.1 - 8, fun p => p.2 * B (p.1 + p.2), by fun_prop, by fun_prop, fun g d two =>
    ⟨_, _, rfl, rfl, fun F _ _ C S deg gen good => ?_⟩⟩
  subst gen
  obtain ⟨z, G, -, h1, h2⟩ := h F C S (d * B (C.genus_2 + d)) two good (by
    have := power_bound_formula (Nat.add_le_add_left deg C.genus_2)
    gcongr)
  exact ⟨z, G, h1, h2⟩

variable {F : Type} [Field F] [NumberField F]

theorem log_discriminant_nonneg_transcendence_main_implications : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem finsum_monotone {ι : Type} {P : ι → Prop} (h : {l | P l}.Finite) {f g : ι → ℝ} (le : ∀ l, f l ≤ g l) :
    ∑ᶠ (l) (_ : P l), f l ≤ ∑ᶠ (l) (_ : P l), g l :=
  ((finsum_mem_eq_finite_toFinset_sum f h).trans_le (Finset.sum_le_sum fun l _ => le l)).trans_eq
    (finsum_mem_eq_finite_toFinset_sum g h).symm

theorem height_bound_monotone_in_epsilon {g d : ℕ} {ε ε' A : ℝ} (le : ε ≤ ε') (h : height_bound_property_extended_scheme_height_properties g d ε A) : height_bound_property_extended_scheme_height_properties g d ε' A := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  obtain ⟨fin, h₁, h₂, h₃, h₄⟩ := h F E C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  have D : 0 ≤ Δ := e₃ ▸ log_discriminant_nonneg_transcendence_main_implications
  have n (l) : 0 ≤ N l := e₄ l ▸ Real.log_natCast_nonneg _
  have a : 0 ≤ ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * scale_selection C l)).toNat * N l :=
    finsum_nonneg fun l => mul_nonneg (Nat.cast_nonneg _) (n l)
  have b : 0 ≤ ∑ᶠ (l) (_ : scale_selection C l ≠ 0), N l := finsum_nonneg fun l => finsum_nonneg fun _ => n l
  refine ⟨fin, h₁.trans (by gcongr), h₂.trans (by gcongr), h₃.trans ?_, h₄.trans ?_⟩ <;>
    exact add_le_add (add_le_add (by gcongr) (finsum_monotone fin fun l => by have := n l; gcongr)) le_rfl

theorem computable_bound_existence_from_height_property (s : bound_implies_height_implication) (f : finiteness_and_characterization_property) (h : reduction_axioms) : computable_function_arithmetic := by
  obtain ⟨A, c, h⟩ := h
  refine ⟨A, c, fun g d n ε two le => height_bound_monotone_in_epsilon le (s f g d _ _ two fun F _ _ C Δ N deg gen e e' => ?_)⟩
  obtain rfl : N = _ := funext e'
  subst e
  have := h g d n F C two deg gen
  exact ⟨this.nodal, this.scaled_genus_bound_result, this.perturbed_point, this.discriminant_prime_sum_genus_bound⟩

theorem computable_function_property_implies_number_field_bound (e : height_one_spectrum_properties) (f : finiteness_and_characterization_property) (h : computable_prime_sum_bound_exists) {A : ℕ → ℕ} (c : Computable A)
    (p : bounded_irreducible_polynomial_property A) : computable_number_field_bound_exists_extended_scheme_height_properties_3 := by
  obtain ⟨B, tower_height_base, power_bound_formula, p⟩ := p.mono c
  obtain ⟨A, c, h⟩ := h
  refine ⟨fun q => (q.2 * B (q.1 + q.2) + 1) * (A q + 1), Primrec.nat_mul.to_comp.comp (Computable.succ.comp
    (Primrec.nat_mul.to_comp.comp Computable.snd (tower_height_base.comp (Primrec.nat_add.to_comp.comp Computable.fst
      Computable.snd)))) (Computable.succ.comp c), fun g d m F _ _ C two deg gen hm coefficient_true_branch => ?_⟩
  have e1 : scale_selection C = count_in_N C := funext fun l => (e F C l).1.symm
  rw [e1] at coefficient_true_branch ⊢
  have fin := (f F C).1
  have h := h g d m F C two deg gen hm fun l hl => ((e F C l).2.2.1 m).2 (coefficient_true_branch l hl)
  have D := log_discriminant_nonneg_transcendence_main_implications (F := F)
  have a0 : (0 : ℝ) ≤ A (g, d) := Nat.cast_nonneg _
  have index_three : (0 : ℝ) ≤ d * B (g + d) := by positivity
  subst gen
  obtain ⟨z, G, h0, h1, h2⟩ := p F C fin.toFinset (d * B (C.genus_2 + d)) two
    (fun l hl => ((f F C).2 l).1 (by_contra fun hb => hl (fin.mem_toFinset.2 hb))) (by
      have := power_bound_formula (Nat.add_le_add_left deg C.genus_2)
      gcongr)
  refine ⟨fin, h.trans ?_, z, G, h0, h1, h2.trans ?_⟩
  · push_cast
    gcongr
    nlinarith [mul_nonneg a0 index_three]
  · have := mul_le_mul_of_nonneg_left ((finsum_mem_eq_finite_toFinset_sum _ fin).symm.trans_le h) index_three
    unfold bound
    push_cast
    nlinarith [mul_nonneg a0 D]

end bounded_height_framework.algebraic_independence_bounding
