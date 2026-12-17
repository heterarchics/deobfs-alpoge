import Proofs.witt_vector_approximation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module _root_.diophantine_approximation_height_bounds
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open Fintype (card)

structure computation_structure (Φ η ψ ζ : Type) where
  β : ψ → Φ × (η → ℤ)
  z : ψ → ζ → Option (Φ × (η → ℤ))

def monomial_evaluation_witt_vector_approximation_2 {Φ η S : Type} [Fintype η] [CommRing S] (v : Φ → S) (u : η → Sˣ)
    (μ : Φ × (η → ℤ)) : S :=
  v μ.1 * (∏ j, u j ^ μ.2 j : Sˣ)

namespace computation_structure
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : computation_structure Φ η ψ ζ)

def power_param {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) : S := monomial_evaluation_witt_vector_approximation_2 v u (𝒞.β f)

def indicator_map {S : Type} [CommRing S] (v : Φ → S) (u : η → Sˣ) (f : ψ) (i : ζ) : S :=
  (𝒞.z f i).elim 0 (monomial_evaluation_witt_vector_approximation_2 v u)

def size_parameter_class [Fintype ψ] [Fintype ζ] (g : ℕ) : Prop := card η + card ψ + card ζ ≤ g ∧
  ∀ f j, ((𝒞.β f).2 j).natAbs ≤ g ∧ ∀ i μ, 𝒞.z f i = some μ → (μ.2 j).natAbs ≤ g

def eval_powered_monomial_monomial_evaluation_computations {S : Type} [CommRing S] (b D : ℕ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) : S :=
  𝒞.power_param v u f.1 ^ b * v f.2 ^ D

def extended_monomial_eval {S : Type} [CommRing S] (inv : Φ → Φ) (v : Φ → S) (u : η → Sˣ) (f : ψ × Φ) :
    ζ ⊕ Option Φ → S :=
  Sum.elim (𝒞.indicator_map v u f.1) fun o => o.elim 1 v * v (inv f.2)
end computation_structure

section AtPrime
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit) (𝒞 : computation_structure Φ
    η ψ ζ) (p : ℕ)
  [Fact p.Prime]
  (n : ℕ) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))

def jacobi_tree_truncation {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : witt_vector_family p (Fin s) S) (Θ : WittVector p S)
    (v : witt_vector_family p Φ S) :
    Prop := hensel_lifting_filtration.is_solution_def 𝓜
        (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T Θ v

def bounded_degree_nonvanishing (k : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] T Θ (v : witt_vector_family p Φ Ω),
  jacobi_tree_truncation 𝓜 p c T Θ v → Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T) →
    ∃ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v Q ≠ 0 ∧ ∀ f,
      ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
          ∀ (Ω' : Type) [Field Ω'] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω'] [Algebra Ω Ω'] [IsScalarTower (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω Ω']
        (u : η → (WittVector p Ω')ˣ), algebraMap Ω Ω' (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v Q) =
          scaled_left_sum (𝒞.power_param (witt_vector_family.map (algebraMap Ω Ω') v) u f) R
              (𝒞.indicator_map (witt_vector_family.map (algebraMap Ω Ω') v) u f)

def weighted_homogeneous_algebra (b D k : ℕ) (P : number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ) : Prop :=
  ∀ f, ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ ⊕ Option Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
      ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ
    (v : witt_vector_family p Φ S) (u : η → (WittVector p S)ˣ), jacobi_tree_truncation 𝓜 p c T Θ v →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P = scaled_left_sum (𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f) R (𝒞.extended_monomial_eval 𝓜.inv v u f)

def nonvanishing_under_injectivity (P : number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] T Θ (v : witt_vector_family p Φ Ω),
  jacobi_tree_truncation 𝓜 p c T Θ v → Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T) →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P ≠ 0

def polynomial_evaluation_decomposition_witt_vector_approximation_2 (b D e : ℕ) : Prop :=
  ∃ (m : ℕ) (A : Fin m → number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s)) (P : Fin m →
      number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ)
    (h : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧ weighted_homogeneous_algebra 𝓜 𝒞 p n c b D e (P i)) ∧
    ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : witt_vector_family p Φ S), jacobi_tree_truncation 𝓜 p c T Θ v →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (map_stab p (fun _ : Fin s => n) _ h) = ∑ i,
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (A i) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (P i)
end AtPrime

def is_basis_x (g : ℕ) {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit)
    (I : Ideal (MvPolynomial γ ℤ)) :
    Prop := root_system_properties_multivariate_polynomial_homogeneous 𝓜 I ∧ existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I ∧ height_bound_main.height_bounded_system g 𝓜

variable (a : ℕ) (G : ℕ → ℕ)

def bounded_degree_evaluation_factorization : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 :
    number_field_height_closure.recursive_system_structure γ s Φ Unit) I
  (n g : ℕ), is_basis_x g 𝓜 I → 0 < n → n ≤ a → ∃ E ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      ∀ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 g, ∃ A : Fin 𝓜.W.natDegree →
              number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s),
          (∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (G g)) ∧
              ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : witt_vector_family p Φ S),
        jacobi_tree_truncation 𝓜 p c T Θ v →
        (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T 𝓜.dl).coeff
          0 ^ (E * p ^ (n - 1)) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P = ∑ j, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (A j) * Θ.coeff 0 ^ (j : ℕ)

def vanishing_transfer_across_rings : Prop := ∀ (γ Φ η : Type) [Fintype η] (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ
    Unit) I,
  root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Φ ⊕ η ⊕ η)), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → 0 < n → (∀ (Ω :
        Type) [Field Ω]
      [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] T Θ (v : witt_vector_family p Φ Ω) (u : η → (WittVector p Ω)ˣ), jacobi_tree_truncation 𝓜 p c T Θ v →
      Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T) → ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
      (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : witt_vector_family p Φ S) (u : η → (WittVector p S)ˣ),
      jacobi_tree_truncation 𝓜 p c T Θ v → ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
          (Sum.elim v (Sum.elim (fun j => u j) fun j => ((u j)⁻¹ : (WittVector p S)ˣ))) P = 0

def minimal_prime_specialization : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ
    s Φ Unit) I
  (n g : ℕ), is_basis_x g 𝓜 I → 0 < n → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → ∃ (m : ℕ) (Ω : Fin m → Type) (_ : ∀ i, Field (Ω i))
        (_ : ∀ i, Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Ω i)) (T : ∀ i, witt_vector_family p (Fin s) (Ω i))
      (Θ : ∀ i, WittVector p (Ω i)) (v : ∀ i, witt_vector_family p Φ (Ω i)) (Γ : Fin m → MvPolynomial Φ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      (∀ i, jacobi_tree_truncation 𝓜 p c (T i) (Θ i) (v i) ∧
        Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) (T i)) ∧ (Γ i).totalDegree ≤ 2 * g ∧ ∀ j,
        aeval (fun f => (v j f).coeff 0) (Γ i) ≠ 0 ↔ i = j) ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω'] T' tiling_type (v' : witt_vector_family p Φ Ω'),
        jacobi_tree_truncation 𝓜 p c T' tiling_type v' → Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T') →
        ∃ (i : Fin m) (χ : Ω i →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω'), ∀ f, ∀ j < n, χ ((v i f).coeff j) = (v' f).coeff j

def existence_special_polynomial : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] (s : ℕ)
    (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit) I
  (𝒞 : computation_structure Φ η ψ ζ) (n g k b : ℕ), is_basis_x g 𝓜 I → 0 < n →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      bounded_degree_nonvanishing 𝓜 𝒞 p n c k → ∃ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (b * k + 2 * g : ℕ),
          nonvanishing_under_injectivity 𝓜 p n c P ∧ weighted_homogeneous_algebra 𝓜 𝒞 p n c b (2 * g) (b * k + 2 * g) P

def product_factorization_property_witt_vector_approximation_2 : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ
    Unit) I
  (n g : ℕ), is_basis_x g 𝓜 I → 0 < n → n ≤ a → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → ∀ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 g, nonvanishing_under_injectivity 𝓜 p n c P →
      ∃ N ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (G g),
        ∃ P' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (G g), N ≠ 0 ∧
          ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : witt_vector_family p Φ S), jacobi_tree_truncation 𝓜 p c T Θ v →
              ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T N = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P'

def derivative_decomposition_property : Prop := ∀ (γ Φ : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure
    γ s Φ Unit) I
  (n t g : ℕ), is_basis_x g 𝓜 I → 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → ∃ Δ :
      (grid_index_type fun _ : Fin s => n) → number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ →
          number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ, ∀ J, field_extension_degree p 1 J ≤ t →
          (∀ (k : ℕ) P, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → Δ J P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k + D' : ℕ)) ∧
      (∀ (η ψ ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : computation_structure Φ η ψ ζ) (b E k : ℕ) P,
        weighted_homogeneous_algebra 𝓜 𝒞 p n c b E k P → weighted_homogeneous_algebra 𝓜 𝒞 p n c b (E + D') (k + D') (Δ J P)) ∧
      ∀ (N : number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s)) P P',
          (∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : witt_vector_family p Φ S), jacobi_tree_truncation 𝓜 p c T Θ v →
              ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T N = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P') →
        ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : witt_vector_family p Φ S), jacobi_tree_truncation 𝓜 p c T Θ v →
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (D p _ J N) =
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J,
                ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (Δ q.1 P) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (Δ q.2 P')

def uniform_decomposition_bound : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η]
    [Fintype ζ] (s : ℕ)
  (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit) I (𝒞 : computation_structure Φ η ψ ζ) (n g : ℕ), is_basis_x g 𝓜 I → 0 < n → n +
      s ≤ a → ∃ D ≤
    G g, ∀ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], G (g + b) < p → ∀ c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → bounded_degree_nonvanishing 𝓜 𝒞 p n c g → polynomial_evaluation_decomposition_witt_vector_approximation_2 𝓜 𝒞 p n c b D (G (g + b))

def algebraic_approximation_data_existence : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit) (𝒞 : computation_structure Φ η ψ ζ) (b D g : ℕ),
      height_bound_main.height_bounded_system g 𝓜 → 𝒞.size_parameter_class g →
      b + D ≤ g →
  ∃ 𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ), height_bound_main.is_good_structure
      (G g) 𝒜 ∧
    (∀ I, root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → 𝒜.separable_root_condition_separable_witt_p_adic_height I) ∧ (∀ (p : ℕ) [Fact p.Prime] (n e : ℕ)
      (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), polynomial_evaluation_decomposition_witt_vector_approximation_2 𝓜 𝒞 p n c b D e → approximation_property_def_witt_vector_approximation_2 𝒜 p n e e c) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : η → Fˣ),
      hensel_lifting_filtration.is_solution_def 𝓜 c t ϑ v → let x : Fin s ⊕ η → F := Sum.elim t fun j => u j
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D ≠ 0 ∧ polynomial_eval_via_hom c x ϑ 𝒜.W = 0 ∧
        (∀ f i, polynomial_eval_via_hom c x ϑ (𝒜.z f i) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D = 𝒞.extended_monomial_eval 𝓜.inv v u f
            i) ∧
        ∀ f, polynomial_eval_via_hom c x ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D = 𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f

def number_field_height_bound_witt_vector_approximation_2 : Prop := ∀ (γ Φ η ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype η] [Fintype ψ]
    [Fintype ζ] (s : ℕ)
  (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit) I (𝒞 : computation_structure Φ η ψ ζ) (n g Q : ℕ), is_basis_x g 𝓜 I → 𝒞.size_parameter_class g
      →
      0 < s → 0 < n →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → bounded_degree_nonvanishing 𝓜 𝒞 p n c g) →
  ∀ (F : Type) [Field F] [NumberField F], n + s + finrank ℚ F ≤ a →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (v : Φ → F) (u : η → Fˣ) (f₀ : InfinitePlace F → ψ) (f₁ : FinitePlace F → ψ),
    (Q + 2) ^ G g * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, (Q + 2) ^ G g * ht (c j) ≤ J) →
        ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
    hensel_lifting_filtration.is_solution_def 𝓜 c t ϑ v → (∀ f, ht (v f) ≤ g * J) → (∀ j, ht (u j : F) ≤ g *
        J) →
    (∀ (w : InfinitePlace F) i, w (𝒞.indicator_map v u (f₀ w) i) ≤ 1) →
    (∀ (w : FinitePlace F) i, w (𝒞.indicator_map v u (f₁ w) i) ≤ 1) →
    J ≤ g * multivariate_polynomial_homogeneous.logarithmic_height_sum_multivariate_polynomial_homogeneous (𝒞.power_param v u) f₀ f₁ → small_height_root_exists (G g) (J / (Q + 1)) t

def witt_vector_norm_frobenius : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → teichmuller_lift_property_def a G → bounded_degree_evaluation_factorization a G'
def implication_from_number_field_approximation_and_witt_vectors_3 : Prop := minimal_prime_specialization → vanishing_transfer_across_rings → existence_special_polynomial
def unit_ball_coefficient_bounds : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → bounded_degree_evaluation_factorization a G → product_factorization_property_witt_vector_approximation_2 a G'
def main_theorem_statement_witt_vector_approximation_2 : Prop := hensel_lifting_filtration.norm_extension_property → ∀ a G G', field_lifting_and_implicit_function a G G' →
    height_bound_main.perturbation_existence G →
    derivative_decomposition_property G'
def secondary_theorem_statement : Prop := existence_special_polynomial → ∀ a G G', field_lifting_and_implicit_function a G G' → bounded_degree_evaluation_factorization a G →
  product_factorization_property_witt_vector_approximation_2 a G → derivative_decomposition_property G → polynomial_divisibility_property_def a G → uniform_decomposition_bound a G'
def tertiary_theorem_statement_witt_vector_approximation_2_2 : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → uniform_decomposition_bound a G →
  algebraic_approximation_data_existence G → (main_inductive_hypothesis_def a G fun _ => True) → number_field_height_bound_witt_vector_approximation_2 a G'

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
