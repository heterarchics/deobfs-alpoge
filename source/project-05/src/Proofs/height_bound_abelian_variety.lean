import Proofs.ackermann_height_bound_2
import Proofs.separating_polynomial_transfer

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial valuation_height_bounds_4.derivation_height_main

def proper_integral_group_scheme.chart_data_matrix_quadratic_forms.has_good_polynomial_family {F : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme F} {r : ℕ} (c : A.chart_data_matrix_quadratic_forms (r + 1)) (e : ℕ)
    (S : Set (A.pointed_stalk_hom (algebraMap F integral_log_derivative))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) integral_log_derivative), aeval_scaling_coefficients τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → integral_log_derivative, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.unit_ratio_condition b y)

def main_height_bound_property_abelian_variety_computability (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : intermediate_field_Q_abelian_variety_classification) [NumberField F] (A : proper_integral_group_scheme F) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), aeval_scaling_coefficients σ →
    (∀ y : Fin (r + 1) → integral_log_derivative, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.unit_ratio_condition P y ∧ Set.range P.left ⊆ X)) → c.cone_law_condition X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.pointed_stalk_hom (algebraMap F integral_log_derivative)) (z : Fin (r + 1) → F), c.unit_ratio_condition P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.pointed_stalk_hom (algebraMap F integral_log_derivative)), Infinite H ∧ c.has_good_polynomial_family (e g) H ∧
        c.has_good_polynomial_family (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, polynomial_log_height (σ i) + ∑ j, ∑ l, polynomial_log_height (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem nonzero_evaluation_exists_abelian_variety_computability {k κ L : Type} [Field k] [Field L] [Algebra k L] {r : ℕ}
    {ρ : κ → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ) (all : ∀ j, T.chart_covering_bijection j) :
    bounded_height_framework.polynomial_separation_degree.valuation_structure_polynomial_separation_degree fun (P : T.tree_truncation_data L) x => T.compatibility_condition_extension_data_boundedness P x where
  ne_zero := fun ⟨j, hj, _⟩ h => hj (congrFun h j)
  smul := fun {P x t} ⟨j, hj, h⟩ ht => ⟨j, mul_ne_zero ht hj, by
    rwa [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht, _root_.one_mul]⟩
  shift_le_eq_smul := fun {P x y} ⟨j, _, h⟩ ⟨i, hi, h'⟩ => ⟨y i * (((y i)⁻¹ • y) j * (x j)⁻¹), by
    rw [mul_smul, mul_smul, ← T.shift_le_eq_smul h' h, smul_smul, mul_inv_cancel₀ hi, one_smul]⟩
  ext := fun {P Q x} ⟨j, hj, h⟩ ⟨i, hi, h'⟩ => by
    have := T.smul (u := (x j)⁻¹ * x i) (all j) h' (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
    rw [smul_smul, mul_inv_cancel_right₀ hi] at this
    exact T.ext h this
  cover := fun P => by
    obtain ⟨j, x, h⟩ := T.cover P
    have one := (T.valuation_condition_equiv_invariance h).1
    exact ⟨x, j, by rw [one]; exact one_ne_zero, by rwa [one, inv_one, one_smul]⟩

theorem height_bound_with_explicit_exponent (model_bounded_2 : power_annihilation) {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (h : height_bound_statement_abelian_variety_computability a B) :
    main_height_bound_property_abelian_variety_computability a B fun g => (g + 2) ^ (2 * (g + 2) ^ 2) := by
  intro g F _ A r c V m n σ law hσ cut analyticity_hyp size h_size_2 h_cut_bound P z hz hP
  refine (h g F A r c V m n σ law hσ cut analyticity_hyp size h_size_2 h_cut_bound P z hz hP).imp_left fun ⟨H, inf, hH⟩ => ?_
  obtain ⟨n₀, ρ, T, e, -, all, map_4⟩ := model_bounded_2 F A r c
  have t := nonzero_evaluation_exists_abelian_variety_computability (L := integral_log_derivative) T all
  have co : bounded_height_framework.polynomial_separation_degree.valuation_structure_polynomial_separation_degree fun Q y => c.unit_ratio_condition Q y :=
    { ne_zero := fun h => t.ne_zero ((map_4 _ _).2 h)
      smul := fun h ht => (map_4 _ _).1 (t.smul ((map_4 _ _).2 h) ht)
      shift_le_eq_smul := fun h h' => t.shift_le_eq_smul ((map_4 _ _).2 h) ((map_4 _ _).2 h')
      ext := fun h h' => Additive.ofMul.injective (e.injective (t.ext ((map_4 _ _).2 h) ((map_4 _ _).2 h')))
      cover := fun Q => (t.cover _).imp fun _ h => (map_4 Q _).1 h }
  have comm (Q R : A.pointed_stalk_hom (algebraMap F integral_log_derivative)) : Q * R = R * Q :=
    Additive.ofMul.injective (e.injective (by rw [ofMul_mul, ofMul_mul, map_add, map_add, add_comm]))
  have one {τ : Type} (p : MvPolynomial τ F) (hp : p.totalDegree ≤ g) (f : τ → MvPolynomial (Fin (r + 1)) integral_log_derivative)
      (hf : ∀ i, (f i).totalDegree ≤ 1) : (aeval f p).totalDegree ≤ g :=
    (bounded_height_framework.polynomial_separation_degree.aeval_preserves_total_degree p f hf).trans (by omega)
  obtain ⟨H', le, sub, sep, stabilizer_implies_membership_in_A⟩ := @bounded_height_framework.polynomial_separation_degree.separating_polynomial_subgroup_extension integral_log_derivative (Fin (r + 1))
    (A.pointed_stalk_hom (algebraMap F integral_log_derivative)) _ _ (Fin m) (Fin n) {Q | Set.range Q.left ⊆ V}
    (fun i => aeval X (σ i)) g _ _ _ _ _ _
    { (inferInstance : Group (A.pointed_stalk_hom (algebraMap F integral_log_derivative))) with mul_comm := comm } co
    (fun i => one _ (h_size_2 i) _ fun l => (totalDegree_X l).le)
    (fun y hy => by
      simp only [bounded_height_framework.polynomial_separation_degree.eval_aeval_commute_matrix_quadratic_forms, eval_X]
      exact (cut y hy).trans (exists_congr fun Q => and_comm))
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim X fun i => C (x i)) (law j l), fun j l => one _ (h_cut_bound j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim X (fun i => C (x i)) i)) = Sum.elim y x := by
          funext i
          rcases i with i | i <;> simp
        simp only [bounded_height_framework.polynomial_separation_degree.eval_aeval_commute_matrix_quadratic_forms, this]
        exact analyticity_hyp Q w y x hQ hw hy hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim (fun i => C (x i)) X) (law j l), fun j l => one _ (h_cut_bound j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim (fun i => C (x i)) X i)) = Sum.elim x y := by
          funext i
          rcases i with i | i <;> simp
        simp only [bounded_height_framework.polynomial_separation_degree.eval_aeval_commute_matrix_quadratic_forms, this]
        exact analyticity_hyp w Q x y hw hQ hx hy)
    P H hH
  have bound := bounded_height_framework.polynomial_separation_degree.degree_bound_upper_estimate (show r ≤ g by omega)
  rw [Fintype.card_fin] at sep stabilizer_implies_membership_in_A
  exact ⟨H', Infinite.of_injective _ (Subgroup.inclusion_injective le),
    sep.triple_from_pair co ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound),
    stabilizer_implies_membership_in_A.triple_from_pair co ((Nat.mul_le_mul_left _ (Nat.le_add_right g 2)).trans bound), sub⟩

theorem height_bound_with_ackermann : main_height_bound_property_abelian_variety_computability (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2) :=
  height_bound_with_explicit_exponent blowup_cover_main ackermann17_additive_height_bound

end abelian_variety_computability
