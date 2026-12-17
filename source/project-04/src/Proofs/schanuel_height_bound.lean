import Proofs.transcendence_parametrization
import Proofs.height_bound_lift_transfer

namespace bounded_height_framework.transcendence_schanuel

open MvPolynomial NumberField Height Module V.algebraic_independence_bounding transcendence_height_bounds transcendence_height_bounds_2 valuation_transcendence

variable {G G₁ G' : ℕ → ℕ}

def schanuel_height_bound_condition (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (X : transcendence_data_transcendence_height_bounds_2 M), bounded_degree_polynomial_system g B e ![] → X.size_bound_class g → (∃ j, aeval X.x (B j) ≠ 0) → (0 < X.n → admits_good_parametrization X B) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y → bounded_algebraic_dependence (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * fiber_card B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem bound_monotone_in_Lambda {M r a a' b b' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} {F : Type} [Field F]
    [NumberField F] {y : Fin (M + 1) → F} (ha : a ≤ a') (hb : b ≤ b') :
    a * fiber_card B e y + b * (1 + Real.log |(discr F : ℝ)|) ≤ a' * fiber_card B e y + b' * (1 + Real.log |(discr F : ℝ)|) :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ha)
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (log_discriminant_bound_valuation_transcendence F)))

theorem valuation_bound_monotone_transcendence_schanuel {M r g s : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} (hd : bounded_degree_polynomial_system g B e ![])
    (h : g ≤ s) : bounded_degree_polynomial_system s B e ![] :=
  ⟨hd.1.trans h, fun j => ⟨(hd.2.1 j).1, poly_degree_monotone_algebraic_independence_bounding h (hd.2.1 j).2⟩, (·.elim0)⟩

theorem lift_preserves_growth_property_transcendence_schanuel {m₀ : ℕ → ℕ} (levels : step_finite_decomposition m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : algebraic_independence_derivations.height_bound_with_polynomials_algebraic_independence_derivations_3 G) : schanuel_height_bound_condition G' := by
  intro g M r B e X hd hX ne gen F _ _ y hy
  have hM := hd.1
  have hG := hL.1
  have hn := X.pair_size_bound
  have two : g + 2 ≤ G^[1] g := hG.grows_at_least_b_plus_two g
  have exists_equiv_pair_condition : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.bounded_degree_polynomial_family B m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.regulated_empty_breakpoints_implies_top n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M r X B e n₀ (fun j => (hd.2.1 j).1) ne (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.iterate_bound_apply_g (show X.n ≤ G^[1] g by omega)), reg, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.iterate_bound_apply_g (hG.c_plus_8_le_C
    (hG.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_self 2 _)))) (by norm_num)
  have ha : G (G^[2] g) ≤ G' g := hL.le (hG.iterate_bound_apply_g le_rfl) (by norm_num)
  exact (level (G^[2] g) M r m B e X f (valuation_bound_monotone_transcendence_schanuel hd (by omega)) (hX.mono (by omega)) m₁ m₂ ne sec ind F y hy).imp
    (eval_vanishes_monotone ha) fun h => h.trans (bound_monotone_in_Lambda ha hb)

theorem lift_height_bound_transfer (hG : good_function_structure_probabilistic_independence_bounds G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (f_is_additive : size_bound_class.entropy_admissibility G) (reduce_to_single_pivot : dual_extension_main_theorem G G₁)
    (field : schanuel_height_bound_condition G) : field_nonvanishing_polynomial G' := by
  intro g M r B e hd F _ _ y hy ne
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := reduce_to_single_pivot (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have nine : G^[9] s ≤ G₁^[2] g := b.trans (h₁.iterate_bound_apply_g (h₁.grows_at_least_b_plus_two g))
  have top : s ≤ G₁^[2] g := (hG.le_iterate_self 9 s).trans nine
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → admits_good_parametrization X B
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.iterate_bound_apply_g (h₁.c_plus_8_le_C (top.trans
      (h₁.lift_iterate_monotone le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.le_iterate_self 2 _))))) (by norm_num)
    exact .inl (((field s M r B e X (valuation_bound_monotone_transcendence_schanuel hd (by omega)) hX (ne.imp fun j => mt (sp _)) gen F y sp).resolve_left
      fun h => free (eval_vanishes_monotone one h)).trans (bound_monotone_in_Lambda (hL.le (one.trans nine) (by norm_num)) hb))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := f_is_additive.2.2.2.2.2.2.2.2.1 X.cone_mk s _ X.x X.T ρ rfl hX (poly_degree_monotone_algebraic_independence_bounding (by omega) hρ) h
  exact free ⟨H, H₀, poly_degree_monotone_algebraic_independence_bounding one H₁, H₂ F y sp zero⟩

end bounded_height_framework.transcendence_schanuel
