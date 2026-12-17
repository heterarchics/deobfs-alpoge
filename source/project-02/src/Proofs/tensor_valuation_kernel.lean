import Proofs.frame_derivative_root
import Proofs.indexed_family_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

def box (U : Submodule k V) (U' : Submodule k V') : Submodule k (V ⊗[k] V') :=
  Submodule.map₂ (TensorProduct.mk k V V') U U'

variable (k) in
def tensor_add_subgroup_closure (A : Set V) (A' : Set V') : AddSubgroup (V ⊗[k] V') :=
  .closure (Set.image2 (fun v v' => v ⊗ₜ[k] v') A A')

def bounded_degree_set (ν : V → ℝ≥0) (W : Submodule k V) : Set V := {v | v ∈ W ∧ ν v ≤ 1}

def tensor_product_valuation (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0) (W : Submodule k V) (W' : Submodule k V') :
    V ⊗[k] V' → ℝ≥0 := norm_closure b (Set.image2 (fun v v' => v ⊗ₜ[k] v') (bounded_degree_set ν W) (bounded_degree_set ν' W'))

end Linear

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def iterated_derivation_tensor_map (D : Derivation k F F) (i : ℕ) : F ⊗[k] F →ₗ[k] F :=
  LinearMap.mul' k F ∘ₗ LinearMap.lTensor F ((D : F →ₗ[k] F) ^ i)

def kernel_intersection_below_degree (D : Derivation k F F) (i : ℕ) : Submodule k (F ⊗[k] F) := ⨅ j < i, LinearMap.ker (iterated_derivation_tensor_map D j)

def box_kernel_intersection (X : Frame k F) (a b : ℤ) (i : ℕ) : Submodule k (F ⊗[k] F) := box (X.R a 0) (X.R b 0) ⊓ kernel_intersection_below_degree X.D i

def center_subring (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) : Submodule k F := .span k {f | P.upper_tail_sup n f}

def modular_form_existence_property (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop :=
  ∀ e ∈ box ⊤ (X.R b 0) ⊓ kernel_intersection_below_degree X.D i, e ∈ Submodule.span F (box_kernel_intersection X a b i : Set (F ⊗[k] F))

def valuation_filter_convergence_property (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop := (box_kernel_intersection X a b i).map (iterated_derivation_tensor_map X.D i) = X.R (a + b + i) 0

def special_point_with_derivation_condition (y : valuation_subring_data_reduced_basis_valuation k F) (d : Derivation ℤ k k) (a : Derivation ℤ F F) : Prop :=
  good_element_condition_growth_sequence_moments d a ∧ y.to_fin_conversion (a y.frame_K_of_other_place) = -1 ∧ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P ≠ y → P.upper_tail_sup 0 (a P.frame_K_of_other_place)

def witt_congruence_pair (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0) (ξ : F) (ρ : ℝ≥0) (n : ℕ) : Set F :=
  {a | ∃ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) ∧ m (a - α.sum fun j e => e • ξ ^ j) ≤ ρ ^ n}

def valuation_box_kernel_set (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : Set (F ⊗[k] F) :=
  {s | s ∈ tensor_add_subgroup_closure k (bounded_degree_set (frame_sup_norm_reduced_basis_valuation X a b) (X.R a 0)) (bounded_degree_set (frame_sup_norm_reduced_basis_valuation X a' b) (X.R a' 0)) ∧ s ∈ kernel_intersection_below_degree X.D i}

def lift_scale_factor (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : ℝ := drop (frame_sup_norm_reduced_basis_valuation X (a + a' + i) b)
  (derivation_quotient_rule_derivation_quotient_extension (tensor_product_valuation b (frame_sup_norm_reduced_basis_valuation X a b) (frame_sup_norm_reduced_basis_valuation X a' b) (X.R a 0) (X.R a' 0)) (iterated_derivation_tensor_map X.D i) (box_kernel_intersection X a a' i)) (X.R (a + a' + i) 0)

structure good_basis_condition_lattice_reduction_valuation_main_results (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) {r : ℕ} (e : Fin r → F)
    (c : Fin r → k) : Prop where
  span : Submodule.span k (Set.range e) = X.R (a + a' + i) 0
  on : orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X (a + a' + i) b) e
  size : ∀ l, c l ≠ 0 ∧ b (c l) ≤ 1
  lead : ∀ l, ∃ s ∈ valuation_box_kernel_set X b a a' i, iterated_derivation_tensor_map X.D i s = c l • e l

structure extension_frame_data (X : Frame k F) where
  Φ : Type
  G : Type
  [h_field_4 : Field Φ]
  [inst_field_2 : Field G]
  [algebra_instance_16 : Algebra k Φ]
  [algebraic_dependence_g : Algebra k G]
  [alg : Algebra Φ G]
  [sub_fin_succ : IsScalarTower k Φ G]
  [def_X : alg_closed_char_zero_with_transcendental_ext Φ G]
  i : F →ₐ[k] Φ
  j : F →ₐ[k] G
  Y : Frame Φ G
  integral_over_F_implies_algebraic_over_O : ∀ c : Φ, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0
  v_rank_eq_g : genus_2 Φ G = genus_2 k F
  inj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Φ G) j)
  frame : Y.x = j X.x ∧ ∀ f, Y.D (j f) = j (X.D f)
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : ∀ P' : valuation_subring_data_reduced_basis_valuation Φ G, (∃ P : valuation_subring_data_reduced_basis_valuation k F, ∀ f, P'.to_fin_conversion (j f) = P.to_fin_conversion f) ∨ ∀ f, P'.upper_tail_sup 0 (j f)
  above : ∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃! P' : valuation_subring_data_reduced_basis_valuation Φ G, ∀ f, P'.to_fin_conversion (j f) = P.to_fin_conversion f
  shift_deriv : ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), good_element_condition_growth_sequence_moments d a →
    ∃ (a' : Derivation ℤ Φ Φ) (A : Derivation ℤ G G), good_element_condition_growth_sequence_moments a' A ∧ (∀ f, a' (i f) = i (a f)) ∧ ∀ f, A (j f) = j (a f)

attribute [instance] extension_frame_data.h_field_4 extension_frame_data.inst_field_2 extension_frame_data.algebra_instance_16 extension_frame_data.algebraic_dependence_g extension_frame_data.alg extension_frame_data.sub_fin_succ extension_frame_data.def_X

namespace extension_frame_data
variable {X : Frame k F} (Q : extension_frame_data X)

def ι : F ⊗[k] F →ₐ[k] Q.G := Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k Q.Φ Q.G).comp Q.i) Q.j

def weighted_homogeneous_support_condition (P' : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G) (P : valuation_subring_data_reduced_basis_valuation k F) : Prop := ∀ f, P'.to_fin_conversion (Q.j f) = P.to_fin_conversion f

def list_not_in_image (P' : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G) : Prop := ∀ f, P'.upper_tail_sup 0 (Q.j f)

def equivariance_condition_scaled_gamma_and_measure_construction (Δ : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G) : Prop := Q.list_not_in_image Δ ∧ ∀ f, Δ.val (Q.j f) = Q.i f

def common_orthogonal (a : Derivation ℤ F F) (a' : Derivation ℤ Q.Φ Q.Φ) (A : Derivation ℤ Q.G Q.G) : Prop :=
  good_element_condition_growth_sequence_moments a' A ∧ (∀ f, a' (Q.i f) = Q.i (a f)) ∧ ∀ f, A (Q.j f) = Q.j (a f)

def independent_pair_structure (Δ : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G) (a b : ℤ) (i : ℕ) : Prop := ∀ P' : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G, ∃ s ∈ box_kernel_intersection X a b i, s ≠ 0 ∧
  P'.to_fin_conversion (Q.ι s) + (b • Q.Y.K + -Finsupp.single Δ (i : ℤ) : divisor_data Q.Φ Q.G) P' = 0

end extension_frame_data

def universally_quantified_prop (p : ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], Prop) :
    Prop := ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], p k V V'

def valuation_transcendence_main (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F), p k F X

def universal_frame_property (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F), extension_frame_data X → Prop) :
    Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F), 2 ≤ genus_2 k F →
  ∀ Q : extension_frame_data X, p k F X Q

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
