module
public import Proofs.diophantine_approximation_witt
public import Proofs.witt_coefficient_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds Height
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open bounded_height_framework.height_bound_implications.subalgebra_extension_existence (jacobian_data_structure)

structure combinatorial_data_structure (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev tower_data_probabilistic_independence_bounds (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace combinatorial_data_structure
variable {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (κ : combinatorial_data_structure Φ B s)

def sub_fin_succ {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : tower_data_probabilistic_independence_bounds Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def power_param (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.lattice_elem_from_scalars κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def valid_params_structure (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))

def monic_homogeneous_degree_condition (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : tree_truncation_data p (Fin s) S) (Θ : WittVector p S) (v : tree_truncation_data p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    IsUnit (ring_hom_from_pq c' T 𝓜.dl) → poly_eval_via_split_hom c' T Θ 𝓜.W = 0 →
    (∀ f, ring_hom_from_pq c' T 𝓜.dl * v f = poly_eval_via_split_hom c' T Θ (𝓜.el f)) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T Q =
      (κ.power_param 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (κ.sub_fin_succ 𝓜 v u) R
end combinatorial_data_structure

def specialization_property_height_bound_assembly {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (c : γ → Λ)
    (M : jacobian_data_structure Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.jac_times_prod β = M.gen (𝓜.lattice_elem_from_scalars β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (ring_hom_from_pq (τ ∘ c) T 𝓜.dl) → poly_eval_via_split_hom (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, ring_hom_from_pq (τ ∘ c) T 𝓜.dl * v f = poly_eval_via_split_hom (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def existence_of_specializing_family_height_bound_assembly_2 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), implicit_function_property 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : jacobian_data_structure Λ 𝒜 s g ρ Φ B), specialization_property_height_bound_assembly 𝓜 c M

def Witt_vector_congruence_transfer : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  implicit_function_property 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜] (g ρ : ℕ)
    (M : jacobian_data_structure (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜 s g ρ Φ B), specialization_property_height_bound_assembly 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => m + 1) (κ : combinatorial_data_structure Φ B s),
    M.wit_polynomial_condition p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (D + k : ℕ) ∧ κ.monic_homogeneous_degree_condition 𝓜 l D p (m + 1) c Q R

def mv_polynomial_constructions : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → combinatorial_data_structure Φ B s)
  (l D : ℕ), ∃ 𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (Fin s ⊕ Bool) (tower_data_probabilistic_independence_bounds Φ s) φ,
    (∀ I, implicit_function_property 𝓜 I → 𝒜.unramified_condition I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ) Q R,
      (κ f).monic_homogeneous_degree_condition 𝓜 l D p n c Q R → 𝒜.monic_homogeneous_degree_condition p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      ring_hom_from_pq c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 → (∀ f, ring_hom_from_pq c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      ring_hom_from_pq c x 𝒜.D ≠ 0 ∧ poly_eval_via_split_hom c x ϑ 𝒜.W = 0 ∧
        (∀ f i, poly_eval_via_split_hom c x ϑ (𝒜.z f i) / ring_hom_from_pq c x 𝒜.D = (κ f).sub_fin_succ 𝓜 v u i) ∧
        ∀ f, poly_eval_via_split_hom c x ϑ (𝒜.β f) / ring_hom_from_pq c x 𝒜.D = (κ f).power_param 𝓜 l D v u

def finiteness_of_valid_configurations : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : combinatorial_data_structure Φ B s | κ.valid_params_structure l c W A}.Finite

def height_bound_by_places_height_bound_assembly_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def finite_place_valuation_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def prime_selection_and_log_bound : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def pi_transcendence_via_valuation : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def local_height_estimate : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : combinatorial_data_structure Φ B s, κ.valid_params_structure l c W A ∧
    (∀ i, w (κ.sub_fin_succ 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.power_param 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.lattice_elem_from_scalars β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : combinatorial_data_structure Φ B s, κ.valid_params_structure l c W A ∧ (∀ i, w (κ.sub_fin_succ 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.power_param 𝓜 l D v u)) = l * Real.log (w (v (𝓜.lattice_elem_from_scalars β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : combinatorial_data_structure Φ B s, κ.valid_params_structure l c W A ∧
    (∀ i, w (κ.sub_fin_succ 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.power_param 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.lattice_elem_from_scalars β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))

def height_of_integer_bound_height_bound_assembly_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def unit_group_approximation : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → combinatorial_data_structure Φ B s) (b' : FinitePlace F → combinatorial_data_structure Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).valid_params_structure l c W A ∧ ∀ i, w ((a' w).sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).valid_params_structure l c W A ∧ ∀ i, w ((b' w).sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      l * height_sum_diophantine_approximation_framework_2_2 (fun β => (v (𝓜.lattice_elem_from_scalars β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a' b'

def approximation_constant_bounds : Prop := prime_selection_and_log_bound → pi_transcendence_via_valuation

def main_chain_implication_witt_coefficient_bounds : Prop :=
  height_bound_by_places_height_bound_assembly_2 → finite_place_valuation_property → pi_transcendence_via_valuation → local_height_estimate → height_of_integer_bound_height_bound_assembly_2 → unit_group_approximation

end bounded_height_framework.V.height_bound_assembly
