module
public import Proofs.geometric_height_statements
public import Proofs.degree_ratio_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds

variable {G : ℕ → ℕ}

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG.lower_tail_sup _).le

def pair_to_algebraic_independent_tuple (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    alg_indep_data_algebraic_independence_bounding :=
  ⟨P.K, Fin P.n, P.x ∘ T, h⟩

theorem pair_size_bound {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  obtain ⟨j₀, -⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
  have := Fintype.card_le_of_injective T hinj
  simp only [Fintype.card_fin] at this
  exact ⟨by omega, hM⟩

theorem ratio_of_growing_elements (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) (E : alg_indep_data_algebraic_independence_bounding) {g : ℕ} {a b : E.K}
    (ha : bounded_dependence_with_constant g E.y a) (hb : bounded_dependence_with_constant g E.y b) : bounded_dependence_with_constant (G (G g)) E.y (a / b) := by
  have hb' := (f_is_additive.1 E g b b hb hb).2.2.2.1
  have ha' := derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone ha (hG.lower_tail_sup g).le
  rw [div_eq_mul_inv]
  exact (f_is_additive.1 E (G g) a b⁻¹ ha' hb').2.1

theorem inverse_of_grown_element (f_is_additive : size_bound_class.entropy_admissibility G) (E : alg_indep_data_algebraic_independence_bounding) {g : ℕ} {a : E.K} (ha : bounded_dependence_with_constant g E.y a) :
    bounded_dependence_with_constant (G g) E.y a⁻¹ :=
  (f_is_additive.1 E g a a ha ha).2.2.2.1

theorem coordinate_growth_and_inverse (f_is_additive : size_bound_class.entropy_admissibility G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : pair_good_condition g P T) (c : Fin P.n) :
    bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x (T c)) ∧ bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := by
  set E := pair_to_algebraic_independent_tuple P T hP.2.1
  have h : bounded_dependence_with_constant (G g) E.y (P.x (T c)) :=
    (f_is_additive.1 E g (P.x 0) (P.x 0) (hP.2.2.1 0) (hP.2.2.1 0)).2.2.2.2.1 c
  exact ⟨h, inverse_of_grown_element f_is_additive E h⟩

theorem triple_composition_pair_product_bound (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) {e : ℕ} (he : e ≤ g) {a : P.K}
    (ha : bounded_dependence_with_constant g (P.x ∘ T) a) :
    bounded_dependence_with_constant (G (G (G g))) (P.x ∘ T) (a * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  set E := pair_to_algebraic_independent_tuple P T hP.2.1
  let d : Option (Fin P.n × Fin e) → P.K := fun o => o.elim a fun p => (P.x (T p.1))⁻¹
  have det_bound_divisibility : (Matrix.diagonal d).det = a * (∏ c, (P.x (T c))⁻¹) ^ e := by
    rw [Matrix.det_diagonal, Fintype.prod_option, Fintype.prod_prod_type, ← Finset.prod_pow]
    simp [d]
  have hg₁ : g ≤ G g := (hG.lower_tail_sup g).le
  have ha₁ : bounded_dependence_with_constant (G g) E.y a := derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone ha hg₁
  have ha₂ : bounded_dependence_with_constant (G (G g)) E.y a := derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone ha₁ (hG.lower_tail_sup _).le
  have house_zero_eq_zero_house_function_and_theta_polynomials : bounded_dependence_with_constant (G (G g)) E.y 0 := by
    simpa using (f_is_additive.1 E (G g) a a ha₁ ha₁).2.2.2.2.2 0 (by simp)
  have hentry : ∀ i j, bounded_dependence_with_constant (G (G g)) E.y (Matrix.diagonal d i j) := by
    intro i j
    show bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (Matrix.diagonal d i j)
    rw [Matrix.diagonal_apply]
    split_ifs
    · rcases i with _ | p
      · exact ha₂
      · exact (coordinate_growth_and_inverse f_is_additive hP p.1).2
    · exact house_zero_eq_zero_house_function_and_theta_polynomials
  have hcard : Fintype.card (Option (Fin P.n × Fin e)) ≤ G (G g) := by
    have hn := (pair_size_bound hP).1
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h₁ : P.n * e + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h₂ : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h₁.trans (h₂.trans ((hG.2 g).trans (hG.lower_tail_sup _).le))
  rw [← det_bound_divisibility]
  exact (f_is_additive.2.1 E (G (G g)) _).2 (Matrix.diagonal d) hcard hentry

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds
