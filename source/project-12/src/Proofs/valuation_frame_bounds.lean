import Proofs.diophantine_valuation_bounds
import Proofs.valuation_dichotomy_lift

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

def valuation_respects_norm (w : Valuation F Γ) : Prop := ∀ c c' : K, w (ι c) ≤ w (ι c') ↔ ‖c‖ ≤ ‖c'‖
def height_bound_system (t : F) : Set (Valuation F Γ) :=
  {w | valuation_respects_norm K w ∧ ∀ P : K[X], w (aeval t P) = P.support.sup fun n => w (ι (P.coeff n))}
def bounded_by_power_set (t : F) (k : ℕ) : Set F := {g | ∀ u, theory_with_continuous_lub K u → u g ≤ max 1 (u t) ^ k}
def Le (t g : F) (r : ℝ) : Prop := ∀ w ∈ height_bound_system K t, ∀ c : K, r ≤ ‖c‖ → w g ≤ w (ι c)
def Lt_relation (t g : F) (r : ℝ) : Prop := ∃ r' < r, Le K t g r'
def pair_lift_map (q : ℝ) : ℝ := (2 : ℝ) ^ (-q)

variable {K}
def integral_section_main (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (closure_set : (F → F) → Set F), base.Finite → (∀ δ, (closure_set δ).Finite) →
    ∃ C : Complex 2 K F D base closure_set, Nonempty (Core C) ∧ (∀ x, valuation_dichotomy_main.set_derivative_valuation_condition (C.S x) ∅ ∧ valuation_respects_norm K (C.S x).base_valuation) ∧
      (∀ g ∈ base, ∀ h ∈ base, ∀ w ∈ height_bound_system K (g / h), ∃ x, (C.S x).base_valuation.IsEquiv w) ∧
      ∀ e e', C.Edge e e' → ∀ g ∈ closure_set ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
        (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1

structure Frame (D : Derivation K F F) (t : F) where
  V : Type
  finite : Finite V
  root : V
  S : V → complex_structure_derivation_valuation_complex 2 K F D
  iterated_derivation_evaluation : ∀ x, (S x).base_valuation ∈ height_bound_system K t
  surjective_cover : ∀ w ∈ height_bound_system K t, ∃ x, (S x).base_valuation.IsEquiv w
  set_deriv_val_cond : ∀ x, valuation_dichotomy_main.set_derivative_valuation_condition (S x) ∅
  Adj : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Adj ⟨y, d⟩ ⟨z, d'⟩) root x

variable {D : Derivation K F F} {t : F}
def Frame.valuation_structure_valuation_core_properties (Φ : Frame D t) (k : ℕ) (y : Φ.V → F) : Prop :=
  (∀ x d, (Φ.S x).w d (y x) ≤ max 1 ((Φ.S x).w d t) ^ k) ∧
  ∀ e e', Φ.Adj e e' → ∀ m ∈ ({1, t} : Set F), (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t) →
    (Φ.S e'.1).w e'.2 m = max 1 ((Φ.S e'.1).w e'.2 t) ∧ ∃ c : K,
      (Φ.S e.1).w e.2 (y e.1 / m ^ k - ι c) < 1 ∧ (Φ.S e'.1).w e'.2 (y e'.1 / m ^ k - ι c) < 1
def Frame.tendsto_cubic_bound (Φ : Frame D t) (G : Set (ℕ × F)) : Prop :=
  ∀ s ∈ G, s.2 ∈ bounded_by_power_set K t s.1 → Le K t s.2 1 → Φ.valuation_structure_valuation_core_properties s.1 fun _ => s.2

variable (K t)
structure Spec : Prop where
  val : ∀ k g r u (b c : K), g ∈ bounded_by_power_set K t k → 0 ≤ r → Le K t g r → theory_with_continuous_lub K u → u (t - ι b) < 1 → ‖b‖ ≤ 1 →
    u (g - ι c) < 1 → ‖c‖ ≤ r
  field_is : ∀ k g, g ∈ bounded_by_power_set K t k → ¬ Lt_relation K t g 1 → ∃ (u : Valuation F Γ) (b c : K), theory_with_continuous_lub K u ∧ u (t - ι b) < 1 ∧
    ‖b‖ ≤ 1 ∧ u (g - ι c) < 1 ∧ 1 ≤ ‖c‖
  opt : ∀ k n (f : Fin n → F) g, g ∈ bounded_by_power_set K t k → (∀ i, f i ∈ bounded_by_power_set K t k ∧ Le K t (f i) 1) →
    (∀ c : Fin n → K, Lt_relation K t (∑ i, ι (c i) * f i) 1 → ∀ i, ‖c i‖ < 1) →
    ∃ c : Fin n → K, ∀ (π : K) (c' : Fin n → K),
      Lt_relation K t ((g - ∑ i, ι (c i) * f i) / ι π - ∑ i, ι (c' i) * f i) 1 → ∀ i, ‖c' i‖ < 1

variable {K} (D) (a : Fin 4 → F) (la : K)
def element_a2_minus_one : F := a 2 - 1
def element_a0_minus_a1 : F := a 0 - a 1
def matrix_entry_ratio (i j : Fin 4) : F := pairwise_wronskian D a j i / ι la
def quartic_expression : F := a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4
structure mirror_pair_structure : Prop where
  flow : derivation_kernel_condition D
  to_multilinear_map : transcendental_degree_one_with_rational_algebraic K F
  constrained_kernel_image_submodule : valuation_family_main_theorem.sub_equiv_inductive D a
  def_ultrafilter_limit_independence : valuation_family_main_theorem.max_valuation_uniform K a
  one : a 3 = 1
  ne : la ≠ 0
  le : ∀ i j, Le K (a 1) (a i) 1 ∧ Le K (a 1) (matrix_entry_ratio D a la i j) 1
  speed : Lt_relation K (a 1) (matrix_entry_ratio D a la 0 2 - a 0 * a 2) 1
def algebraic_cocycle_data : Prop := ∀ (G : Set (ℕ × F)) (μ : ℝ) (κ π : K) (residual_vector parameter_y_at_least_one : F), G.Finite → pair_lift_map (1 / 4) ≤ μ → μ ≤ 1 →
  Le K (a 1) (element_a2_minus_one a) μ → Le K (a 1) (element_a0_minus_a1 a) μ → ‖2 * κ‖ * μ ^ 2 < ‖π‖ → residual_vector ∈ bounded_by_power_set K (a 1) 3 → parameter_y_at_least_one ∈ bounded_by_power_set K (a 1) 3 →
  Le K (a 1) (ι κ * quartic_expression a ^ 2 * matrix_entry_ratio D a la 0 2 / 2 - a 1 ^ 7 * residual_vector - parameter_y_at_least_one) ‖π‖ →
  ∃ Φ : Frame D (a 1), Φ.tendsto_cubic_bound G ∧ ∃ y y', Φ.valuation_structure_valuation_core_properties 3 y ∧ Φ.valuation_structure_valuation_core_properties 3 y' ∧ ∀ x, (Φ.S x).base_valuation
    ((ι κ * quartic_expression a ^ 2 * matrix_entry_ratio D a la 0 2 / 2 - a 1 ^ 7 * residual_vector - parameter_y_at_least_one) / ι π - a 1 ^ 7 * y x - y' x) < 1
def valuation_compatibility_state_machine_expansion : Prop := mirror_pair_structure D a la ∧ Spec K (a 1) ∧ algebraic_cocycle_data D a la

variable (K)
def structure_equivalence_section_bundle_quotient (v : K) : Prop :=
  Lt_relation K (a 1) (element_a2_minus_one a - ι v * (1 + a 1)) ‖v‖ ∧ Lt_relation K (a 1) (element_a0_minus_a1 a - ι v * (1 + a 1)) ‖v‖
def good_hypothesis : Prop := ∃ v : K, ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧ structure_equivalence_section_bundle_quotient K a v
def circuit_complexity_encoding : Prop := Lt_relation K (a 1) (element_a2_minus_one a) 1 ∧ Lt_relation K (a 1) (element_a0_minus_a1 a) 1
def support_function_maximizer_membership : Prop := ∃ (u : Valuation F Γ) (c : K), theory_with_continuous_lub K u ∧ u (a 0) < 1 ∧ u (a 1 - ι c) < 1 ∧ pair_lift_map (1 / 4) ≤ ‖c‖ ∧ ‖c‖ ≤ 1
def le_bound_one_quarter : Prop := Le K (a 1) (element_a2_minus_one a) (pair_lift_map (1 / 4)) ∧ Le K (a 1) (element_a0_minus_a1 a) (pair_lift_map (1 / 4))
def congruence_subgroups_units : Prop := ∃ (α v₁ v₂ ρ : K) (s : F), α ^ 4 = 2 ∧ ‖α‖ < ‖v₁‖ ∧ ‖v₁‖ < 1 ∧ ‖v₁ - v₂‖ ≤ ‖ρ‖ ∧
  ρ ^ 2 = α * v₁ * (1 + v₂) ∧ element_a2_minus_one a = ι v₁ * a 1 + ι v₂ + ι ρ * s ∧ Lt_relation K (a 1) (s ^ 2 - a 1) 1 ∧
  Le K (a 1) (element_a0_minus_a1 a - element_a2_minus_one a) ‖ρ‖
def gowers_sphere_energy_bounds (t x y z : F) (r : ℝ) : Prop := ∃ k c : K, ‖k - 1‖ < 1 ∧ ‖c ^ 4 - 2‖ < 1 / 2 ∧
  Le K t (x ^ 2 + ι k * y ^ 2 - ι c * z) r
def witt_congruence_pair (r : ℝ) : Prop := gowers_sphere_energy_bounds K (a 1) (a 0) (a 1) (a 2) r ∧ gowers_sphere_energy_bounds K (a 1) (a 2) 1 (a 0 * a 1) r
variable {K}
def aeval_valuation_expansion : Prop := (∃ v : K, ‖v ^ 8 - 2‖ < 1 / 2 ∧ structure_equivalence_section_bundle_quotient K a v) ∧ (∃ s, Lt_relation K (a 1) (s ^ 2 - a 1) 1) ∧
  (∃ k k' : K, Le K (a 1) (a 2 ^ 8 - ι k * a 1 ^ 8 - ι k') (pair_lift_map (7 / 4))) ∧
  ∃ k : K, Le K (a 1) (matrix_entry_ratio D a la 0 2 - ι k * a 0 * a 2) (pair_lift_map (3 / 2))

def eighth_power_decomposition {R : Type} [Field R] (u : Fin 4 → R) : Prop := ∃ (σ : Equiv.Perm (Fin 4)) (α A B C E : R), α ^ 4 = 2 ∧
  A ^ 8 = u (σ 0) ∧ B ^ 8 = u (σ 1) ∧ C ^ 8 = -u (σ 2) ∧ E ^ 8 = -u (σ 3) ∧
  A ^ 2 + B ^ 2 = α * C * E ∧ C ^ 2 + E ^ 2 = α * A * B
def closure_set {R : Type} [Field R] (a : Fin 4 → R) : Fin 4 → R := ![a 0 ^ 8, -a 1 ^ 8, -a 2 ^ 8, a 3 ^ 8]

end bounded_height_framework.valuation_derivation_core
