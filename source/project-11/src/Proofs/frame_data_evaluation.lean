import Proofs.jacobian_witt_relations
import Proofs.homogeneous_polynomial_vanishing

section

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module _root_.diophantine_approximation_height_bounds Height

structure frame_data_structure_height_bound_existence (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev tower_data_probabilistic_independence_bounds (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace frame_data_structure_height_bound_existence

variable {γ Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (κ : frame_data_structure_height_bound_existence Φ B s)

def sub_fin_succ {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : tower_data_probabilistic_independence_bounds Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def power_param (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.lattice_elem_from_scalars κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def valid_params_structure (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨
  (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨ (κ.ε = 1 ∧ κ.N = W))

def monic_homogeneous_degree_condition (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : tower_data_probabilistic_independence_bounds Φ s => n) :
    Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : witt_vector_family p (Fin s) S) (Θ : WittVector p S)
    (v : witt_vector_family p Φ S) (u : Bool → (WittVector p S)ˣ),
    let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' T 𝓜.dl) → polynomial_eval_via_hom c' T Θ 𝓜.W = 0 →
    (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' T 𝓜.dl * v f = polynomial_eval_via_hom c' T Θ (𝓜.el f)) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T Q =
      (κ.power_param 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (κ.sub_fin_succ 𝓜 v u) R

theorem constrained_frames_finite (Φ B : Type) [Finite Φ] [Finite B] (s l c W A : ℕ) :
    {κ : frame_data_structure_height_bound_existence Φ B s | κ.valid_params_structure l c W A}.Finite := by
  let g : frame_data_structure_height_bound_existence Φ B s → B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ :=
    fun κ => (κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N)
  have hg : Function.Injective g := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
    simp_all [g]
  refine Set.Finite.of_finite_image (f := g) ?_ hg.injOn
  refine (Set.finite_univ.prod <| Set.finite_univ.prod <| Set.finite_univ.prod <|
    (Set.Finite.pi' fun _ => Set.finite_Icc (-(A : ℤ)) A).prod <|
      (Set.finite_Iic 1).prod (Set.finite_Iic W)).subset ?_
  rintro _ ⟨κ, ⟨he, hk⟩, rfl⟩
  refine ⟨trivial, trivial, trivial, fun i => abs_le.mp ?_, ?_, ?_⟩
  · exact Int.abs_eq_natAbs (κ.e i) ▸ Int.ofNat_le.mpr (he i)
  · rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp [g, h]
  · rcases hk with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [g, h]

end frame_data_structure_height_bound_existence

def frame_compatibility_property {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜]
    (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (c : γ → Λ)
    (M : number_field_height_closure.jacobian_chain_structure Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.jacobian_times_product β = M.gen (𝓜.lattice_elem_from_scalars β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (τ ∘ c) T 𝓜.dl) → polynomial_eval_via_hom (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (τ ∘ c) T 𝓜.dl * v f = polynomial_eval_via_hom (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def witt_vector_approximation_condition {γ Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (𝒞 : Set (frame_data_structure_height_bound_existence Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
    ∃ Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ κ.monic_homogeneous_degree_condition 𝓜 l D p n c Q R

def witt_vector_main_property_height_bound_existence : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)), root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → ∀ (p : ℕ) [Fact p.Prime]
  (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜] (g ρ : ℕ)
    (M : number_field_height_closure.jacobian_chain_structure (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 𝒜 s g ρ Φ B), frame_compatibility_property 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => m + 1) (κ : frame_data_structure_height_bound_existence Φ B s),
    M.module_witt_vector_relation_prop p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e
      κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (D + k : ℕ) ∧ κ.monic_homogeneous_degree_condition 𝓜 l D p (m + 1) c Q R

def height_bound_existence : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (l D c W A : ℕ),
  0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
  (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → frame_data_structure_height_bound_existence Φ B s)
      (b' : FinitePlace F → frame_data_structure_height_bound_existence Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).valid_params_structure l c W A ∧ ∀ i, w ((a' w).sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).valid_params_structure l c W A ∧ ∀ i, w ((b' w).sub_fin_succ 𝓜 v u i) ≤ 1) ∧
      l * bounded_height_framework.V.weighted_log_height (fun β => (v (𝓜.lattice_elem_from_scalars β))⁻¹) (fun β i => v (𝓜.fr β i)) a b -
          (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        logarithmic_height_sum_multivariate_polynomial_homogeneous (fun κ : frame_data_structure_height_bound_existence Φ B s => κ.power_param 𝓜 l D v u) a' b'

end multivariate_polynomial_homogeneous.approximation_teichmuller
