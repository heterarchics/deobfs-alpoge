module
public import Proofs.divisor_valuation_covering_data
public import Proofs.projective_function_field

@[expose] public section

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
def iterated_triple_composition_b : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[3] V.height_bound_framework_2.iterated_ackermann_composition
def iterated_triple_composition_a : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[3] V.height_bound_framework_2.iterated_triple_composition_a
end bounded_height_framework.distance_completeness.geometric_height_bound_statements

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open AlgebraicGeometry NumberField Module IsLocalRing TopologicalSpace bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

section Defs
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} (Y : V.X.IdealSheafData)

def stalk_ideal_membership (x : V.X) : Set V.K :=
  {f | ∃ (U : V.X.affineOpens) (hx : x ∈ U.1), ∃ a ∈ Y.ideal U, algebraMap _ V.K (V.X.presheaf.germ U.1 x hx a) = f}

def generates_ideal_on_affine_open (U : V.X.affineOpens) {n : ℕ} (h : Fin n → V.K) : Prop :=
  ∀ x ∈ U.1, ∀ f, f ∈ stalk_ideal_membership Y x ↔ ∃ c : Fin n → V.K, (∀ i, formally_rational_at_point x (c i)) ∧ f = ∑ i, c i * h i

def bounded_height_function (l : V.real_valued_invariant) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧
    generates_ideal_on_affine_open Y U h ∧ valuation_structure_polynomial_separation_degree U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
      (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ i, w.norm (P.gen_element_of_index_schanuel_main_existence (h i)))| ≤ Real.log (w.bound N')

def manin_condition_with_exponent (c : ℚ≥0) (W : V.X.IdealSheafData) : Prop := Y ≠ ⊥ ∧ W ≠ ⊥ ∧
  ∀ (x : V.X) (O : ValuationSubring V.K), is_special_valuation_subring k V.dim O → (∀ f, formally_rational_at_point x f → f ∈ O) →
  (∀ a ∈ maximalIdeal (V.X.presheaf.stalk x), O.valuation (algebraMap _ V.K a) < 1) →
  ∀ η, has_exterior_form x η → ∀ j ∈ stalk_ideal_membership W x, ∃ (u : Fin V.dim → V.K) (g : V.K), ∃ h ∈ stalk_ideal_membership Y x, h ≠ 0 ∧
    η = (g / ∏ i, u i) • max_minors_matrix u ∧ (j * g) ^ c.den / h ^ c.num ∈ O

def manin_condition_top (c : ℚ≥0) : Prop := manin_condition_with_exponent Y c ⊤
end Defs

def manin_height_bound_main_geometric_height_bound_statements_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K A : V.divisor_data) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.exists_good_kahler_form → A.polynomial_growth_condition_kahler_form_growth_conditions → (∀ i, manin_condition_with_exponent (Y i) (c i) (W i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (def_index_map lambda_slope : V.real_valued_invariant) (box_nat lift_p_exists : Fin p → V.real_valued_invariant), K.bounded_height_function def_index_map →
    A.bounded_height_function lambda_slope → (∀ i, bounded_height_function (Y i) (box_nat i)) → (∀ i, bounded_height_function (W i) (lift_p_exists i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    ∀ (T : Finset (theory_with_continuous_lub F)) (j : T → Fin p),
      def_index_map.normalized_sum_all_places P + (∑ w : T, ((c (j w) : ℝ) * box_nat (j w) F P w - lift_p_exists (j w) F P w - w.1.place_weight_place_norm_weight_bound)) / finrank k F ≤
        discriminant_ratio_log k F + ε * lambda_slope.normalized_sum_all_places P + C

def manin_mumford_condition_with_log_discriminant_geometric_height_bound_statements_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K A : V.divisor_data) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.exists_good_kahler_form → A.polynomial_growth_condition_kahler_form_growth_conditions → (∀ i, manin_condition_with_exponent (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (def_index_map lambda_slope : V.real_valued_invariant) (box_nat lift_p_exists : Fin p → V.real_valued_invariant), K.bounded_height_function def_index_map →
    A.bounded_height_function lambda_slope → (∀ i, bounded_height_function (Y i) (box_nat i)) → (∀ i, bounded_height_function (W i) (lift_p_exists i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    ∀ (T : Finset (theory_with_continuous_lub F)) (j : T → Fin p),
      def_index_map.normalized_sum_all_places P + (∑ w : T, ((c (j w) : ℝ) * box_nat (j w) F P w - lift_p_exists (j w) F P w - w.1.place_weight_place_norm_weight_bound)) / finrank k F ≤
        ε * lambda_slope.normalized_sum_all_places P + C * (1 + Real.log |(discr F : ℝ)|)

def manin_mumford_condition_bounded_degree_geometric_height_bound_statements_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K A : V.divisor_data) (p : ℕ) (Y : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.exists_good_kahler_form → A.polynomial_growth_condition_kahler_form_growth_conditions → (∀ i, manin_condition_top (Y i) (c i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (def_index_map lambda_slope : V.real_valued_invariant) (box_nat : Fin p → V.real_valued_invariant),
    K.bounded_height_function def_index_map → A.bounded_height_function lambda_slope → (∀ i, bounded_height_function (Y i) (box_nat i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    ∀ (T : Finset (theory_with_continuous_lub F)) (j : T → Fin p),
      def_index_map.normalized_sum_all_places P + (∑ w : T, ((c (j w) : ℝ) * box_nat (j w) F P w - w.1.place_weight_place_norm_weight_bound)) / finrank k F ≤
        discriminant_ratio_log k F + ε * lambda_slope.normalized_sum_all_places P + C

def generalized_height_inequality_with_error (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (K A : V.divisor_data)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.size_bound_class g →
    K.good_kahler_form (φ • max_minors_matrix 𝒜.τ) → bounded_dependence_with_constant g 𝒜.τ φ → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g K i (κ i)) →
    A.auxiliary_sequence_condition m σ → m ≤ g → (∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l)) → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    bounded_algebraic_dependence (e g (finrank ℚ F)) (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ) ∨
    ∀ (b : theory_with_continuous_lub F → Fin (q + 1)) (T : Finset (theory_with_continuous_lub F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.norm_dominance P w (b w)) → (∀ w, manin_condition_with_exponent (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ generates_ideal_on_affine_open (Y w) (𝒜.U (b w)) (h w) ∧ generates_ideal_on_affine_open (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, bounded_dependence_with_constant g 𝒜.τ (h w i) ∧ bounded_dependence_with_constant g 𝒜.τ (j w i)) →
      (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.gen_element_of_index_schanuel_main_existence (h w i))) +
            Real.log (⨆ i, w.1.norm (P.gen_element_of_index_schanuel_main_existence (j w i))) - w.1.place_weight_place_norm_weight_bound) ≤
        1 / (g + 1) * (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (a (b w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def height_inequality_with_specific_error : Prop := generalized_height_inequality_with_error (shifted_bound_function_algebraic_independence_bounding G) fun g d L => L + G (g + d)
def height_inequality_with_multiplicative_error : Prop := generalized_height_inequality_with_error (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def equal_sums_powers_main : Prop := (Computable iterated_triple_composition_b ∧ height_inequality_with_specific_error iterated_triple_composition_b) ∧
  Computable iterated_triple_composition_a ∧ height_inequality_with_multiplicative_error iterated_triple_composition_a

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
