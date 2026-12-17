module
public import Proofs.witt_vector_sheaf_gluing
public import Proofs.computable_height_framework

@[expose] public section

namespace bounded_height_framework
open height_bound_monomial_system

def auxiliary_bound_computation (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) (d t : ℕ) : ℕ := threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_cast_eq s d t) (coeff_lift_surjective (lam_cast_eq s d t)) (kf (lam_cast_eq s d t))
def composite_bound_function_bounded_height_framework (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  linear_factor_bound_expression_positivity cF d t (B (combined_degree_bound_bounded_height_framework (auxiliary_bound_computation s coeff_lift_surjective kf d t))) ((B (combined_degree_bound_bounded_height_framework (auxiliary_bound_computation s coeff_lift_surjective kf d t)) + 1) * combined_degree_bound_bounded_height_framework (auxiliary_bound_computation s coeff_lift_surjective kf d t))
def quadratic_bound_transform (B tower_height : ℕ → ℕ) (k : ℕ) : ℕ := (B (tower_height k) + B (tower_height k) + 1) * tower_height k
def exponential_bound_bounded_height_framework (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n

def diagonal_bound_property (B : ℕ → ℕ) : Prop := ∀ T : problem_data, T.problem_valid → T.representable (B T.k) (B T.k)
def finite_type_bound_property (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → witt_vector_submodule_bounds ι κ φ n s k (B k) (B k)
def uniform_bound_holds_bounded_height_framework (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ) : Prop := ∀ l, existence_property_height_bound_monomial_system s l (coeff_lift_surjective l) (kf l)

theorem witt_vector_submodule_bounds.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : witt_vector_submodule_bounds ι κ φ n s k J₀ Q) (left_kernel_of_one_minus_eps : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : witt_vector_submodule_bounds ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  have from_good : ∀ {f : MvPolynomial ι ℤ}, height_bound_algebraic_independence k Q₁ J f → height_bound_algebraic_independence k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (valuation_nonneg_witt_vector_weight_filtration _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 left_kernel_of_one_minus_eps).trans h1) h2 (fun i => ⟨from_good (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨from_good ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 reduction_coordinate_height_dichotomy

theorem quadratic_bound_satisfies_finite_type_property {B tower_height : ℕ → ℕ} (power_bound_formula : Monotone B) (hM : diagonal_bound_property B) (hC : cover_property_bounded_height_framework tower_height) :
    finite_type_bound_property (quadratic_bound_transform B tower_height) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (power_bound_formula (hT T hT').2) (power_bound_formula (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))

theorem composite_bound_main_result {B combined_degree_bound_bounded_height_framework coeff_lift_surjective kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : finite_type_bound_property B) (hO : oracle_property combined_degree_bound_bounded_height_framework)
    (hF : height_bound_property_height_bound_monomial_system cF) (hA : main_theorem_statement_height_bound_monomial_system_2) (hc : uniform_bound_holds_bounded_height_framework s coeff_lift_surjective kf) (d t : ℕ) :
    diophantine_approximation_height_bounds.extended_graph_type d (1 / (t + 1)) (composite_bound_function_bounded_height_framework B combined_degree_bound_bounded_height_framework cF s coeff_lift_surjective kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact indicator_prop_linear_zero _ _
  refine piSum_of_families cF hF hA s _ _ d t _ _ hd (hc (lam_cast_eq s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := lower_bounds_bounded_height_framework s (lam_cast_eq s d t) (coeff_lift_surjective (lam_cast_eq s d t)) (kf (lam_cast_eq s d t)) hd (at_least_two_bounded_height_framework d t)
  rw [auxiliary_bound_computation]
  generalize threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_cast_eq s d t) (coeff_lift_surjective (lam_cast_eq s d t)) (kf (lam_cast_eq s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have degree_le_x : k ≤ combined_degree_bound_bounded_height_framework k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans degree_le_x) (h3.trans degree_le_x))

theorem quadratic_bound_computable {B tower_height : ℕ → ℕ} (tower_height_base : Computable B) (geometric_decay_term_power_sum_bounds : Computable tower_height) : Computable (quadratic_bound_transform B tower_height) :=
  computable_mul_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (tower_height_base.comp geometric_decay_term_power_sum_bounds) (tower_height_base.comp geometric_decay_term_power_sum_bounds)) (computable_const_bound_expression_positivity 1)) geometric_decay_term_power_sum_bounds

theorem composite_bound_computable {B combined_degree_bound_bounded_height_framework coeff_lift_surjective kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (tower_height_base : Computable B) (c_in_o : Computable combined_degree_bound_bounded_height_framework)
    (cc : Computable₂ cF) (cm : Computable coeff_lift_surjective) (pair_eliminate : Computable kf) : Computable₂ (composite_bound_function_bounded_height_framework B combined_degree_bound_bounded_height_framework cF s coeff_lift_surjective kf) := by
  have cl := computable_composition_with_binary_fn s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => auxiliary_bound_computation s coeff_lift_surjective kf a.1 a.2 :=
    computable_composition_with_six_args s Computable.fst (computable_bounded_height_framework Computable.fst Computable.snd) cl (cm.comp cl) (pair_eliminate.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => combined_degree_bound_bounded_height_framework (auxiliary_bound_computation s coeff_lift_surjective kf a.1 a.2) := c_in_o.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (combined_degree_bound_bounded_height_framework (auxiliary_bound_computation s coeff_lift_surjective kf a.1 a.2)) := tower_height_base.comp h1
  exact computable_composition_with_binary_and_unary cc Computable.fst Computable.snd h2 (computable_mul_bounded_height_framework (computable_add_bounded_height_framework h2 (computable_const_bound_expression_positivity 1)) h1)

theorem exponential_bound_computable {A : ℕ → ℕ → ℕ} (combined_param : Computable₂ A) : Computable (exponential_bound_bounded_height_framework A) :=
  computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 3) (combined_param.comp (computable_const_bound_expression_positivity 1) Computable.id)

end bounded_height_framework
