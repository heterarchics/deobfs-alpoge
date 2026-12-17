import Proofs.height_bound_main
import Proofs.witt_vector_filtration_5
import Proofs.hensel_lifting_filtration

noncomputable section
namespace multivariate_polynomial_homogeneous.height_bound_main

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module _root_.diophantine_approximation_height_bounds
open Fintype (card)
open valuation_filtration_witt_vectors number_field_height_closure approximation_teichmuller hensel_lifting_filtration
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def teichmuller_lift_property_height_bound_main_2 : Prop :=
  ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S)
      (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
      g.natDegree ≤ N → (∀ k, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (g.coeff k)) → g.eval θ = 0 →
      u * ((derivative g).eval θ).coeff 0 = 1 →
      witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
      witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (WittVector.teichmuller p u) → witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c' θ

def polynomial_evaluation_membership : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : computable_with_exp_bound K fun _ : ζ => n)
      (y : Ω),
      (∀ i, (derivative_product_eval_times_element ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, derivative_product_eval_times_element ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ witt_vector_weight_submodule p K n x k'

def multivariate_polynomial_existence_at_bound : Prop :=
  ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (G (N + E)) τ ∧ power_sum_identity_valuation_filtration_witt_vectors E τ

def algebra_structure_transfer_with_polynomial : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (M g : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g →
    is_good_structure g 𝒜 → bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g τ →
    ∃ ℬ, is_good_structure (G g) ℬ ∧ witt_auxiliary_structure 𝒜 M τ ℬ

def ideal_membership_lift_height_bound_main_2 : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
    ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
      𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) →
      𝒜.separable_root_condition_separable_witt_p_adic_height I → power_sum_identity_valuation_filtration_witt_vectors E τ → witt_auxiliary_structure 𝒜 M τ ℬ →
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) f Q₀,
        ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
        witt_bounded_solution_property 𝒜 p n k c f Q₀ →
          ∃ R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k', ℬ.witte_vector_evaluation_identity p n c f Q₀ R'

def numerical_bound_transfer : Prop :=
  ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.separable_root_condition_separable_witt_p_adic_height I → power_sum_identity_valuation_filtration_witt_vectors E τ →
        witt_auxiliary_structure 𝒜 M τ ℬ →
    diophantine_approximation_property_height_bound_main_2 ℬ I d e δ C r ρ → diophantine_approximation_property_height_bound_main_2 𝒜 I d e δ C r ρ

end Covers

open MvPolynomial

def perturbation_existence : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : recursive_system_structure γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I →
    height_bounded_system g 𝓜 → ∃ N ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K),
      0 < n → ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      ∃ ρ : witt_vector_family p Φ (computable_with_exp_bound (witt_polynomial_ring K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * field_extension_degree p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : witt_vector_family p (Fin s) A) (Θ : WittVector p A)
        (v : witt_vector_family p Φ A),
        is_solution_def 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : grid_index_type fun _ : Fin s => n, t ≤ field_extension_degree p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (tiling_type : WittVector p A) (v' : witt_vector_family p Φ A),
          is_solution_def 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) tiling_type v' ∧
          ∀ f, witt_vector_prefix_eq n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def degree_increment_lift : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : recursive_system_structure γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I →
    height_bounded_system g 𝓜 → ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      ∀ (κ : frame_data_structure_height_bound_existence Φ B s) (l E k : ℕ) Q R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → κ.monic_homogeneous_degree_condition 𝓜 l E p n c Q R →
      ∀ J, field_extension_degree p 1 J ≤ t →
        ∃ R', R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k + D' : ℕ) ∧ κ.monic_homogeneous_degree_condition 𝓜 l (E + D') p n c (D p _ J Q) R'

def polynomial_decomposition_of_witt_vector : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : witt_polynomial_ring K n (Fin s)), Q ≠ 0 →
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → grid_index_type fun _ : Fin s => n) (A : Fin m → witt_polynomial_ring K n (Fin s))
      (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, field_extension_degree p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 e

def combined_decomposition_and_lift : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : recursive_system_structure γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I →
    height_bounded_system g 𝓜 → ∀ n : ℕ, 0 < n →
    ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      ∀ Q₀ : witt_polynomial_ring (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k →
      ∃ (m : ℕ) (Q A : Fin m → witt_polynomial_ring (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s))
        (h : MvPolynomial (Fin s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
        h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ _ h = ∑ i, A i * Q i ∧
        ∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧
          ∀ (κ : frame_data_structure_height_bound_existence Φ B s) (l E : ℕ) R₀, R₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → κ.monic_homogeneous_degree_condition 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧
              frame_data_structure_height_bound_existence.monic_homogeneous_degree_condition 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def algebra_extension_existence_for_height_bounded_system : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : recursive_system_structure γ s Φ B)
      (g₀ : ℕ),
    height_bounded_system g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧
    ∀ I : Ideal (MvPolynomial γ ℤ), root_system_properties_multivariate_polynomial_homogeneous 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : jacobian_chain_structure Λ 𝒜 s g ρ Φ B),
      frame_compatibility_property 𝓜 c M

def bounded_complexity_predicate_height_bound_main_2 (g : ℕ) {Φ B : Type} {s : ℕ} (κ : frame_data_structure_height_bound_existence Φ B s) : Prop :=
  (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def main_construction_existence_height_bound_main_2 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : recursive_system_structure γ s Φ B)
    (φ : Type) [Fintype φ] (κ : φ → frame_data_structure_height_bound_existence Φ B s) (l D g : ℕ), height_bounded_system g 𝓜 →
    l + D + card φ ≤ g → (∀ f, bounded_complexity_predicate_height_bound_main_2 g (κ f)) →
    ∃ 𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (Fin s ⊕ Bool) (tower_data_probabilistic_independence_bounds Φ s) φ, is_good_structure (G g) 𝒜 ∧
      (∀ I, root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → 𝒜.separable_root_condition_separable_witt_p_adic_height I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ) Q R,
        (κ f).monic_homogeneous_degree_condition 𝓜 l D p n c Q R → 𝒜.witte_vector_evaluation_identity p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl ≠ 0 → polynomial_eval_via_hom c t ϑ 𝓜.W = 0 →
        (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl * v f = polynomial_eval_via_hom c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D ≠ 0 ∧ polynomial_eval_via_hom c x ϑ 𝒜.W = 0 ∧
          (∀ f i, polynomial_eval_via_hom c x ϑ (𝒜.z f i) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D =
              (κ f).sub_fin_succ 𝓜 v u i) ∧
          ∀ f, polynomial_eval_via_hom c x ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D = (κ f).power_param 𝓜 l D v u

def bounded_maps_finite_count : Prop :=
  ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
    {κ : frame_data_structure_height_bound_existence Φ B s | bounded_complexity_predicate_height_bound_main_2 g κ}.Finite ∧
      {κ : frame_data_structure_height_bound_existence Φ B s | bounded_complexity_predicate_height_bound_main_2 g κ}.ncard ≤ G g

def ideal_covering_existence : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : recursive_system_structure γ s Φ B) (g : ℕ),
    0 < s → height_bounded_system g 𝓜 →
    ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
      ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), root_system_properties_multivariate_polynomial_homogeneous 𝓜 I →
        witt_vector_approximation_condition 𝓜 I {κ | κ.valid_params_structure l c W A} l D n k (max k A)

def main_diophantine_estimate : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : recursive_system_structure γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (n k g : ℕ) (C : ℝ), root_system_properties_multivariate_polynomial_homogeneous 𝓜 I →
    existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I → height_bounded_system g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (frame_data_structure_height_bound_existence Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ),
      g + l + D + p₀ + d ≤ g' → C' ≤ g' → 1 ≤ g' * r → (∀ κ ∈ 𝒞, bounded_complexity_predicate_height_bound_main_2 g' κ) →
      witt_vector_approximation_condition 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
        (a : InfinitePlace F → frame_data_structure_height_bound_existence Φ B s) (b : FinitePlace F → frame_data_structure_height_bound_existence Φ B s),
        1 + Real.log |(discr F : ℝ)| ≤ ρ * J → ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → (∀ g, ht (c g) ≤ ρ * J) →
        ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl ≠ 0 → polynomial_eval_via_hom c t ϑ 𝓜.W = 0 →
        (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl * v f = polynomial_eval_via_hom c t ϑ (𝓜.el f)) →
        (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).sub_fin_succ 𝓜 v u i) ≤ 1) →
        (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).sub_fin_succ 𝓜 v u i) ≤ 1) →
        d * J ≤ multivariate_polynomial_homogeneous.logarithmic_height_sum_multivariate_polynomial_homogeneous
            (fun κ : frame_data_structure_height_bound_existence Φ B s => κ.power_param 𝓜 l D v u) a b → multivariate_polynomial_homogeneous.small_height_root_exists e (r * J) t

def base_case_property_transfer_height_bound_main_2 : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G G' → teichmuller_lift_property_height_bound_main_2 G'

def lift_preserves_property_a_height_bound_main_2_2 : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → teichmuller_lift_property_height_bound_main_2 G → polynomial_evaluation_membership G'

def base_case_property_transfer_b : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G G' → multivariate_polynomial_existence_at_bound G'

def lift_preserves_property_b_height_bound_main_2 : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → algebra_structure_transfer_with_polynomial G'

def lift_preserves_property_c_height_bound_main_2_2 : Prop :=
  jacobian_valuation_substitution → ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → polynomial_evaluation_membership G → ideal_membership_lift_height_bound_main_2 G'

def lift_triviality_transfer : Prop :=
  numerical_bound_transfer → ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → multivariate_polynomial_existence_at_bound G → algebra_structure_transfer_with_polynomial G →
    ideal_membership_lift_height_bound_main_2 G → bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.existence_of_approximation_parameter G (· = 1) →
      bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.existence_of_approximation_parameter G' fun _ => True

def lift_preserves_property_d_height_bound_main_2 : Prop :=
  lifting_coefficient_bound → hensel_lemma_witt → ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → perturbation_existence G'

def lift_preserves_property_e_height_bound_main_2 : Prop :=
  norm_extension_property → ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → perturbation_existence G → degree_increment_lift G'

def base_case_preserves_property_f : Prop :=
  norm_extension_property → ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.level_relation 1 G G' → polynomial_decomposition_of_witt_vector G'

def lift_preserves_property_g_height_bound_main_2 : Prop :=
  ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → degree_increment_lift G → polynomial_decomposition_of_witt_vector G → combined_decomposition_and_lift G'

def lift_preserves_property_h_height_bound_main_2 : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → algebra_extension_existence_for_height_bounded_system G'

def lift_preserves_main_construction_height_bound_main_2 : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → main_construction_existence_height_bound_main_2 G'

def lift_preserves_property_a_height_bound_main_2_3 : Prop := ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → bounded_maps_finite_count G'

def conditional_lift_preserves_property_b_height_bound_main_2 : Prop :=
  witt_vector_main_property_height_bound_existence → (∀ (p : ℕ) [Fact p.Prime], main_existence_statement_number_field_height_closure_3 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) →
    ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → algebra_extension_existence_for_height_bounded_system G → ideal_covering_existence G'

def lift_preserves_property_c_height_bound_main_2_3 : Prop :=
  ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → combined_decomposition_and_lift G → main_construction_existence_height_bound_main_2 G → bounded_maps_finite_count G →
    (bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.existence_of_approximation_parameter G fun _ => True) → main_diophantine_estimate G'

def conditional_lift_preserves_property_d_height_bound_main_2 : Prop :=
  height_bound_existence → ∀ G G', bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → ideal_covering_existence G → main_diophantine_estimate G →
      bounded_height_framework.V.algebraic_independence_bounding.main_bounded_solution_theorem G'

end multivariate_polynomial_homogeneous.height_bound_main
