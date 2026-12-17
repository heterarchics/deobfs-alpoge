import Proofs.kaehler_rank_formula

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open bounded_height_framework.derivation_valuation_complex

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def full_covering_structure.approximation_conditions_one_point_action_gl_transform : Prop := ∀ i, ∃ η Φ, minimal_polynomial_condition_valuation_derivation_framework (A.z i) (A.c i) η Φ ∧ (A.H i).tovaluation_family_structure.tendsto_cubic_bound η ∧ valuation_algebraic_dependence_2 (A.z i) (A.c i) η
def full_covering_structure.dense_subspace_structure (s : A.I × K) (w : Valuation F Γ) : Prop := (stabilized_up_to_n (A.c s.1) s.2 ∨ s.2 = 0) ∧
  Odd (valuation_int_part (w (A.z s.1 - ι s.2))) ∧
  ∀ g h, (∀ ρ, good_sequence_properties (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ g ≤ (A.H s.1).v s.2 ρ h) → w g ≤ w h
def full_covering_structure.drop (s : A.I × K) (w : Valuation F Γ) : ℤ := valuation_int_part (w (A.z s.1 - ι s.2)) - valuation_int_part (w (D (A.z s.1)))
def full_covering_structure.is_valuation_derivation_framework_2 (base : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := ∃ P : Set K,
  (∀ b ∈ P, stabilized_up_to_n (A.c s.1) b ∧ ∀ g ∈ base, valuation_int_part ((A.H s.1).u b g) = 0) ∧
  ∀ g, (∀ b ∈ P, (A.H s.1).u b g ≤ 1) → 0 ≤ valuation_int_part (w g)
def full_covering_structure.valuation_admissibility_condition (T : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := stabilized_up_to_n (A.c s.1) s.2 ∧ ∀ g ∈ T,
  valuation_int_part (w g) = valuation_int_part ((A.H s.1).u s.2 g) ∧ (w g ≤ 1 → (A.H s.1).u s.2 g ≤ 1) ∧
  ∀ t : K, t ≠ 0 → (A.H s.1).u s.2 (g - ι t) < 1 → w g = w (ι t)

structure embedding_data_embedding_scheme_construction (base : Set F) (T : A.I × K → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → complex_structure_derivation_valuation_complex p K F D
  src : (Σ x, (S x).Dir) → A.I × K
  upper_set : ∀ e, A.dense_subspace_structure (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ e, (∃ e', Edge e e') ∨ A.is_valuation_derivation_framework_2 base (src e) ((S e.1).w e.2) ∨
    A.valuation_admissibility_condition (T (src e)) (src e) ((S e.1).w e.2)
  edge : ∀ e e', Edge e e' → src e = src e' ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T (src e), valuation_int_part ((S e'.1).w e'.2 g) = -valuation_int_part ((S e.1).w e.2 g) ∧
      log_cubed_bound ((S e'.1).w e'.2 g) = log_cubed_bound ((S e.1).w e.2 g) - len * valuation_int_part ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  core : V → Prop
  up : ∀ x, (S x).Dir
  good_tuple_drop : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ approximation_data_structure_inner_product_convergence (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = good_tuple_drop e.1 b)
  sum_val_inf : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ i a, stabilized_up_to_n (A.c i) a → (∃ g ∈ base, valuation_int_part ((A.H i).u a g) ≠ 0) →
    ∃ e, src e = (i, a) ∧ A.valuation_admissibility_condition (T (i, a)) (i, a) ((S e.1).w e.2)
end

def existence_of_tree : Prop := Over fun _ _ _ _ _ D => ∀ l (A : full_covering_structure l D), derivation_kernel_condition D → ∀ base T, base.Finite →
  (∀ s, (T s).Finite) → Nonempty (embedding_data_embedding_scheme_construction A base T)
def norm_le_one_case : Prop := Over fun p _ _ _ _ D => ∀ l α x y, log_approximation_properties p l → elliptic_curve_data_valuation_derivation_framework D α x y → ‖α‖ ≤ 1 →
  ‖α ^ 3 - 27‖ = 1 → ∃ A : full_covering_structure l D, A.approximation_conditions_one_point_action_gl_transform
def norm_gt_one_case : Prop := Over fun p _ _ _ _ D => ∀ l α x y, log_approximation_properties p l → elliptic_curve_data_valuation_derivation_framework D α x y → 1 < ‖α‖ →
  ∃ A : full_covering_structure l D, A.approximation_conditions_one_point_action_gl_transform
def main_theorem_small_norm : Prop := height_bound_specialization → germ_existence_with_valuation_bounds_valuation_derivation_framework_2 → derivation_approximation_error_bound → cubic_discriminant_nonzero_implies_property → norm_le_one_case
def main_theorem_large_norm_valuation_derivation_framework_2 : Prop := height_bound_specialization → germ_existence_with_valuation_bounds_valuation_derivation_framework_2 → derivation_approximation_error_bound → cubic_discriminant_nonzero_implies_property → norm_gt_one_case
def tree_implies : Prop := existence_of_tree → arg_directional_derivative_foundation

theorem small_norm_conclusion (h : main_theorem_small_norm) : derivation_factorization_implies_bound_property := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c d =>
  (h h1 h2 h3 h4 p F D l α x y a b c d).nonempty

theorem large_norm_conclusion (h : main_theorem_large_norm_valuation_derivation_framework_2) : derivation_factorization_implies_large_alpha_structure := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c =>
  (h h1 h2 h3 h4 p F D l α x y a b c).nonempty

end bounded_height_framework.valuation_derivation_framework
