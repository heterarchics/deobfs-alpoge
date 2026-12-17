import Proofs.diophantine_approximation_data
import Proofs.valuation_rigidity_diophantine

section

noncomputable section
namespace bounded_height_framework.V
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)

def eval_split_vars_hom {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def poly_eval_via_split_hom {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (eval_split_vars_hom c x) Θ

def ideal_vanishes_at_point_diophantine_approximation_framework_2_3 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop :=
  ∀ g ∈ I, aeval c g = 0

def height_bound_exists_diophantine_approximation_framework_2 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def log_absolute_value_diophantine_approximation_framework_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (β (b w))))

structure auxiliary_decomposition_data_height_bound_specialization (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace auxiliary_decomposition_data_height_bound_specialization
variable {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)

def nondegenerate_derivative_condition (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c → eval_split_vars_hom c x 𝒜.D ≠ 0 → poly_eval_via_split_hom c x Θ 𝒜.W = 0 →
      poly_eval_via_split_hom c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def witt_vector_height_bounds (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ)
    (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_lift_data p (σ ⊕ ν) S)
      (Θ β : WittVector p S)
    (Z : tree_lift_data p ζ S), let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    (eval_split_vars_hom c' x 𝒜.D).coeff 0 ≠ 0 → poly_eval_via_split_hom c' x Θ 𝒜.W = 0 →
    (∀ i, eval_split_vars_hom c' x 𝒜.D * Z i = poly_eval_via_split_hom c' x Θ (𝒜.z f i)) → eval_split_vars_hom c' x 𝒜.D * β =
        poly_eval_via_split_hom c' x Θ (𝒜.β f) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ =
        β.coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ Z R

def bounded_factorization_existence (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c →
    ∃ (m : ℕ) (Q A : Fin m → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
        (R : Fin m → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n)
      (h : MvPolynomial σ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ _ h = ∑ i,
          A i * Q i ∧
      ∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ 𝒜.witt_vector_height_bounds p n c f (Q i) (R i f)

end auxiliary_decomposition_data_height_bound_specialization

def root_inversion_property {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c →
    IsUnit (eval_split_vars_hom c T 𝓜.dl) → poly_eval_via_split_hom c T Θ 𝓜.W = 0 →
        (∀ f, eval_split_vars_hom c T 𝓜.dl * v f = poly_eval_via_split_hom c T Θ (𝓜.el f)) →
    IsUnit (poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.lattice_elem_from_scalars 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, eval_split_vars_hom c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * eval_split_vars_hom c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * eval_split_vars_hom c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.lattice_elem_from_scalars β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.lattice_elem_from_scalars (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def theta_difference_representation {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c →
    IsUnit (eval_split_vars_hom c T 𝓜.dl) → poly_eval_via_split_hom c T Θ 𝓜.W = 0 →
        (∀ f, eval_split_vars_hom c T 𝓜.dl * v f = poly_eval_via_split_hom c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * eval_split_vars_hom c T 𝓜.dl = 1 ∧
        v e * poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W) = 1

end bounded_height_framework.V
