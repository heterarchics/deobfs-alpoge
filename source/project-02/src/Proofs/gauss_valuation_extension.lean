import Proofs.galois_frame_involution
import Proofs.valuation_height_axioms
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open Module Polynomial
open scoped NNReal Classical

structure rank_one_valuation_extension (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0) : Prop where
  char : CharZero L
  l_alg_closed : IsAlgClosed L
  closed : IsAlgClosed Ω
  const : ∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1
  residue : ∀ a, b a ≤ 1 → ∃ c : L, b (a - algebraMap L Ω c) < 1
  small : ∃ c, c ≠ 0 ∧ b c < 1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def gauss_valuation_poly (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) : ℝ≥0 := p.support.sup fun k => b (p.coeff k)

def reduction_data_structure_perturbed_var_map_bounds (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) (p' : Polynomial L) : Prop :=
  ∀ k, b (p.coeff k - algebraMap L Ω (p'.coeff k)) < 1

variable (L) in
structure gauss_valuation_axioms (b : Valuation Ω ℝ≥0) : Prop where
  coeff : ∀ p k, b (p.coeff k) ≤ gauss_valuation_poly b p
  is_match_at : ∀ p, ∃ k, gauss_valuation_poly b p = b (p.coeff k)
  zero : ∀ p, gauss_valuation_poly b p = 0 ↔ p = 0
  add : ∀ p q, gauss_valuation_poly b (p + q) ≤ max (gauss_valuation_poly b p) (gauss_valuation_poly b q)
  mul : ∀ p q, gauss_valuation_poly b (p * q) = gauss_valuation_poly b p * gauss_valuation_poly b q
  const : ∀ c, gauss_valuation_poly b (C c) = b c
  lin : ∀ c, gauss_valuation_poly b (X - C c) = max 1 (b c)
  eval : ∀ p c, b c ≤ 1 → b (p.eval c) ≤ gauss_valuation_poly b p
  red : ∀ p, gauss_valuation_poly b p ≤ 1 → ∃ p' : Polynomial L, reduction_data_structure_perturbed_var_map_bounds b p p'
  uniq : ∀ p (p' p'' : Polynomial L), reduction_data_structure_perturbed_var_map_bounds b p p' → reduction_data_structure_perturbed_var_map_bounds b p p'' → p' = p''
  size : ∀ p (p' : Polynomial L), reduction_data_structure_perturbed_var_map_bounds b p p' → gauss_valuation_poly b p ≤ 1 ∧ (p' = 0 ↔ gauss_valuation_poly b p < 1)
  lift : ∀ p' : Polynomial L, reduction_data_structure_perturbed_var_map_bounds b (p'.map (algebraMap L Ω)) p'
  cast_zmod_add : ∀ p q (p' q' : Polynomial L), reduction_data_structure_perturbed_var_map_bounds b p p' → reduction_data_structure_perturbed_var_map_bounds b q q' → reduction_data_structure_perturbed_var_map_bounds b (p + q) (p' + q')
  cast_zmod_mul : ∀ p q (p' q' : Polynomial L), reduction_data_structure_perturbed_var_map_bounds b p p' → reduction_data_structure_perturbed_var_map_bounds b q q' → reduction_data_structure_perturbed_var_map_bounds b (p * q) (p' * q')
  reduction_mod_N_preserves_det : ∀ (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω)) (m' : Matrix (Fin d) (Fin d) (Polynomial L)),
    (∀ i j, reduction_data_structure_perturbed_var_map_bounds b (m i j) (m' i j)) → reduction_data_structure_perturbed_var_map_bounds b m.det m'.det
  between : ∀ c c' : Ω, b c < b c' → ∃ e, b c < b e ∧ b e < b c'
  exists_val_special_element : ∀ s : ℝ≥0, 0 < s → ∃ c, c ≠ 0 ∧ b c < s

def solution_completeness (b : Valuation Ω ℝ≥0) {ι : Type} (v : ι → Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ w, valuation_subring_condition_Frame b w z ↔ ∃ i, v i = w

def sup_valuation_family {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) : ℝ≥0 := Finset.univ.sup fun i => v i a

def derivation_extension_property_derivation_valuation_extension (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) : Prop :=
  (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, ∃ c, w f = b c

variable (Ω) in
abbrev card_le_pow_self (c : L) : F := algebraMap Ω F (algebraMap L Ω c)

def affine_ratio_map (x : F) (a a' : Ω) : F := (x - algebraMap Ω F a) / algebraMap Ω F (a' - a)

structure separating_polynomial_condition (b : Valuation Ω ℝ≥0) (B : Finset Ω) (p : Ω × Ω → Ω) : Prop where
  valuation_pair_lex_order : ∀ π ∈ B.offDiag, b (p π - π.1) = b (π.2 - π.1)
  off : ∀ π ∈ B.offDiag, ∀ a ∈ B, b (π.2 - π.1) ≤ b (p π - a)
  tail_span : ∀ π ∈ B.offDiag, ∀ π' ∈ B.offDiag, π ≠ π' → b (π.2 - π.1) ≤ b (p π - p π')

def cross_ratio_term (x : F) (p : Ω × Ω → Ω) (π : Ω × Ω) : F := algebraMap Ω F (π.2 - π.1) / (x - algebraMap Ω F (p π))

def galois_frame_structure.index_degree (S : galois_frame_structure L) (β : S.dependent_pair_type) : ℤ := (S.X β.1).K β.2

namespace valuation_reduction_data_reduced_basis_valuation
variable {S : galois_frame_structure L} (V : valuation_reduction_data_reduced_basis_valuation F S) (b : Valuation Ω ℝ≥0)

variable (Ω) in
def A (f : F) : Set F := {a | (∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 f → x.upper_tail_sup 0 a) ∧ ∀ i, V.v i a ≤ 1}

def ev (β : S.dependent_pair_type) (a : F) : L := β.2.val (V.red β.1 a)

def is_wth_power_form (f : F) (β : S.dependent_pair_type) : Prop := β.2.upper_tail_sup 0 (V.red β.1 f)

def divisibility_at_point (β : S.dependent_pair_type) (a : F) : Prop := V.v β.1 a ≤ 1 ∧ β.2.upper_tail_sup 1 (V.red β.1 a)

variable (Ω) in
def affine_line_cover_data (f : F) (β β' : S.dependent_pair_type) : Prop := V.is_wth_power_form f β ∧ V.is_wth_power_form f β' ∧ ∀ a ∈ V.A Ω f, V.ev β a = V.ev β' a

def height_function_structure_valuation_module_main_theorems (f : F) (β : S.dependent_pair_type) (x : valuation_subring_data_reduced_basis_valuation Ω F) : Prop :=
  V.is_wth_power_form f β ∧ x.upper_tail_sup 0 f ∧ ∀ a ∈ V.A Ω f, b (x.val a - algebraMap L Ω (V.ev β a)) < 1

variable (Ω) in
def lift_to_pair_construction (β : S.dependent_pair_type) (a : F) : ℤ := β.2.to_fin_conversion (V.red β.1 ((Classical.epsilon fun c : Ω => V.v β.1 (c • a) = 1) • a))

def Loc (β : S.dependent_pair_type) (C : valuation_subring_data_reduced_basis_valuation Ω F → Prop) : Set F :=
  {a | (∀ x, C x → x.upper_tail_sup 0 a) ∧ V.v β.1 a ≤ 1 ∧ V.v (S.H_dominates_image β).1 a ≤ 1}

structure main_prop_structure : Prop where
  h_derivation_prop : ∀ i, derivation_extension_property_derivation_valuation_extension b (V.v i)
  smul : ∀ i (c : Ω) a, V.v i (c • a) = b c * V.v i a
  scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1
  zero : ∀ i, V.red i 0 = 0
  one : ∀ i, V.red i 1 = 1
  neg : ∀ i a, V.v i a ≤ 1 → V.red i (-a) = -V.red i a
  sub : ∀ i a a', V.v i a ≤ 1 → V.v i a' ≤ 1 → V.red i (a - a') = V.red i a - V.red i a'
  pow : ∀ i a (n : ℕ), V.v i a ≤ 1 → V.red i (a ^ n) = V.red i a ^ n
  inv : ∀ i a, V.v i a = 1 → V.red i a⁻¹ = (V.red i a)⁻¹
  sum : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∑ j ∈ s, a j) = ∑ j ∈ s, V.red i (a j)
  prod : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∏ j ∈ s, a j) = ∏ j ∈ s, V.red i (a j)
  const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l
  valuation_smul_module : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a
  poly : ∀ i f (p : Polynomial Ω) (p' : Polynomial L), V.v i f ≤ 1 → reduction_data_structure_perturbed_var_map_bounds b p p' →
    V.red i (aeval f p) = aeval (V.red i f) p'
  val_ev_dominated_by_const : ∀ i f, valuation_subring_condition_Frame b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l
  valuation_subring_condition : ∀ i, valuation_subring_condition_Frame b (V.v i) (V.z i)
  eq_adjoined_ideal_of_homogeneous_agreement : ∀ (β : S.dependent_pair_type) a (c : Ω), V.v β.1 (c • a) = 1 → V.lift_to_pair_construction Ω β a = β.2.to_fin_conversion (V.red β.1 (c • a))
  matrix_mul_2x2_entry : ∀ β a a', a ≠ 0 → a' ≠ 0 → V.lift_to_pair_construction Ω β (a * a') = V.lift_to_pair_construction Ω β a + V.lift_to_pair_construction Ω β a'
  has_valuation_shift_embedding : ∀ β (c : Ω), c ≠ 0 → V.lift_to_pair_construction Ω β (algebraMap Ω F c) = 0

structure good_element_axioms (f : F) : Prop where
  val_ev_dominated_by_const : ∀ i, valuation_subring_condition_Frame b (V.v i) f
  frame_element_membership : ∀ c : Ω, f ≠ algebraMap Ω F c
  ring : ∃ R : Subring F, (R : Set F) = V.A Ω f
  self : f ∈ V.A Ω f
  const : ∀ c : Ω, b c ≤ 1 → algebraMap Ω F c ∈ V.A Ω f
  reg : ∀ a ∈ V.A Ω f, ∀ β, V.is_wth_power_form f β → V.is_wth_power_form a β
  point : ∀ a ∈ V.A Ω f, ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1
  val : ∀ a ∈ V.A Ω f, ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - card_le_pow_self Ω l) < 1 → ∃ l' : L, w (a - card_le_pow_self Ω l') < 1
  ev_add_tree_pullback_submodule : ∀ β, V.is_wth_power_form f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a + a') = V.ev β a + V.ev β a'
  val_X_multiplicative : ∀ β, V.is_wth_power_form f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a * a') = V.ev β a * V.ev β a'
  ev_algebraMap_eq_id : ∀ β (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.ev β (algebraMap Ω F c) = l
  fibre : ∀ l : L, {β : S.dependent_pair_type | V.is_wth_power_form f β ∧ V.ev β f = l}.Finite ∧
    ∀ i, ∃ P : valuation_subring_data_reduced_basis_valuation L (S.K i), V.is_wth_power_form f ⟨i, P⟩ ∧ V.ev ⟨i, P⟩ f = l
  fin : ∀ β, {β' | V.affine_line_cover_data Ω f β β'}.Finite
  transition_invariant_iff : ∀ β β' x, V.height_function_structure_valuation_module_main_theorems b f β x → (V.height_function_structure_valuation_module_main_theorems b f β' x ↔ V.affine_line_cover_data Ω f β β')
  clear : ∀ a : F, ∃ p : Polynomial Ω, gauss_valuation_poly b p = 1 ∧ (∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 f → x.upper_tail_sup 0 (aeval f p * a)) ∧
    ∀ c, p.IsRoot c → ∃ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 f ∧ x.val f = c ∧ ¬x.upper_tail_sup 0 a

structure counting_bound_axioms (f : F) : Prop where
  full : solution_completeness b V.v f
  glue : ∀ β ∈ S.count_in_N, V.affine_line_cover_data Ω f β (S.H_dominates_image β)
  count : 2 * (genus_2 Ω F + S.n) ≤ 2 * ∑ i, genus_2 L (S.K i) + S.count_in_N.card + 2

structure Germ (β : S.dependent_pair_type) (C : valuation_subring_data_reduced_basis_valuation Ω F → Prop) : Prop where
  is_match_at : ∃ x, C x
  value : ∀ a ∈ V.Loc β C, V.is_wth_power_form a β ∧ ∀ x, C x → b (x.val a - algebraMap L Ω (V.ev β a)) < 1
  lift : ∀ y, β.2.upper_tail_sup 0 y → ∃ a ∈ V.Loc β C, V.red β.1 a = y ∧
    (β ∈ S.count_in_N → V.red (S.H_dominates_image β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : C x), x.to_fin_conversion a = V.lift_to_pair_construction Ω β a + if β ∈ S.count_in_N then V.lift_to_pair_construction Ω (S.H_dominates_image β) a else 0

def section_data (β β' : S.dependent_pair_type) (C : valuation_subring_data_reduced_basis_valuation Ω F → Prop) (t : F) : Prop := (∀ x, C x → x.to_fin_conversion t = 0) ∧ V.v β.1 t ≠ V.v β'.1 t

structure tree_data_witt_verschiebung_filtration_2 (X : Frame Ω F) (B : Finset Ω) (f : F) : Prop where
  full : solution_completeness b V.v f
  restricted_degree : ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.upper_tail_sup 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B
  vert : ∀ i, ∃ π ∈ B.offDiag, V.z i = affine_ratio_map X.x π.1 π.2
  pole : ∃ p, separating_polynomial_condition b B p ∧ ∀ π ∈ B.offDiag, cross_ratio_term X.x p π ∈ V.A Ω f
  of_target : ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, (y.upper_tail_sup 0 X.x → y.val X.x ∈ B) → y.upper_tail_sup 0 f ∧ b (y.val f) ≤ 1
  inf : ∀ β : S.dependent_pair_type, ¬β.2.upper_tail_sup 0 (S.X β.1).x → V.is_wth_power_form f β

variable (Ω) in
def count_in_set (f : F) (β : S.dependent_pair_type) : ℕ := {β' | V.affine_line_cover_data Ω f β β'}.ncard

def up (X : Frame Ω F) (f : F) (β : S.dependent_pair_type) : ℤ := ∑ᶠ (x) (_ : V.height_function_structure_valuation_module_main_theorems b f β x), X.K x

variable (Ω) in
def val_tendsto_inf (f : F) (β : S.dependent_pair_type) : ℤ := ∑ᶠ (β') (_ : V.affine_line_cover_data Ω f β β'), S.index_degree β'

def admissible_growth (X : Frame Ω F) (f : F) (β : S.dependent_pair_type) : Prop := (∀ β', V.affine_line_cover_data Ω f β β' → β' = β) ∨
  ∃ β', β' ≠ β ∧ (∀ γ, V.affine_line_cover_data Ω f β γ ↔ γ = β ∨ γ = β') ∧ (S.index_degree β ≠ 0 ∨ S.index_degree β' ≠ 0) ∧
    ∃ a : Ω, V.section_data β β' (V.height_function_structure_valuation_module_main_theorems b f β) (X.x - algebraMap Ω F a)

variable (Ω) in
def eventually_proj_converges (f : F) (R : Finset S.dependent_pair_type) : Prop :=
  (∀ β ∈ R, V.is_wth_power_form f β) ∧ ∀ β ∈ R, ∀ β' ∈ R, V.affine_line_cover_data Ω f β β' → β = β'

end valuation_reduction_data_reduced_basis_valuation

def unconditional_valuation_property_lift (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F],
    Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (b : Valuation Ω ℝ≥0),
    rank_one_valuation_extension L b → p L Ω F b

def unconditional_valuation_extension_property (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : galois_frame_structure L), valuation_reduction_data_reduced_basis_valuation F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (b : Valuation Ω ℝ≥0)
    (S : galois_frame_structure L) (V : valuation_reduction_data_reduced_basis_valuation F S), rank_one_valuation_extension L b → compatible_valuation_axioms b V → p L Ω F b S V

def unconditional_element_property_lift (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F], Ω → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω),
    transcendental_extension_setup L t → p L Ω F t

end bounded_height_framework.reduced_basis_valuation
