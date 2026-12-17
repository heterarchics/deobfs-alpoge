import Proofs.witt_poly_transfer
import Proofs.frame_data_evaluation

noncomputable section

namespace multivariate_polynomial_homogeneous.hensel_lifting_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def is_solution_def {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (c : γ →
    S)
    (T : Fin s → S) (Θ : S) (v : Φ → S) : Prop :=
  IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl) ∧ polynomial_eval_via_hom c T Θ 𝓜.W = 0 ∧
    ∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl * v f = polynomial_eval_via_hom c T Θ (𝓜.el f)

def lifting_coefficient_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
    (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
    (∀ i a, valuation_weight_filtration.coeff_in_filter_scaled Φ c m ((N i).coeff a)) →
    (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
      ∃ η : witt_vector_family p ν (computable_with_exp_bound S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
        (η i).coeff j ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
        (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (level_weight p J k : ℤ))) ∧
        (η i - eval₂ (WittVector.map C) (Sum.elim η (teichm_ller_lift p _ S)) (N i)).coeff j ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ S 1 t

def hensel_lemma_witt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
    (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → number_field_height_closure.witt_vector_prefix_eq n (g.eval θ) 0
        →
    IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ number_field_height_closure.witt_vector_prefix_eq n
        θ' θ

def norm_extension_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
    (R : number_field_height_closure.witt_polynomial_ring K n ζ), 0 < n → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → ∃ R' : number_field_height_closure.witt_polynomial_ring K
        n (Option ζ),
      R' ∈ weight_eq_submodule p _ K 1 (n * k : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : witt_vector_family p ζ S),
        ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def approximate_solution_extension : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type)
        [Field K]
      [CharP K p] (n t : ℕ) (c : γ → WittVector p K), 0 < n → ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      ∃ ρ : witt_vector_family p Φ (computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n Φ) fun _ : Fin s => n),
        (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
          ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * field_extension_degree p 1 J)) ∧
        ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : witt_vector_family p (Fin s) A) (Θ : WittVector p A)
          (v : witt_vector_family p Φ A),
          is_solution_def 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
          (∀ J : grid_index_type fun _ : Fin s => n, t ≤ field_extension_degree p 1 J → ev K _ ε (monomial J 1) = 0) →
          ∃ (tiling_type : WittVector p A) (v' : witt_vector_family p Φ A),
            is_solution_def 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) tiling_type v' ∧
            ∀ f, number_field_height_closure.witt_vector_prefix_eq n (v' f) (v f *
              (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2)
                (ρ f)))

def finite_family_existence_condition : Prop :=
  ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (I : Ideal (MvPolynomial γ
      ℤ)),
    root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      ∀ Q₀ : number_field_height_closure.witt_polynomial_ring (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k →
        ∃ (m : ℕ) (Q A : Fin m → number_field_height_closure.witt_polynomial_ring (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s))
          (h : MvPolynomial (Fin s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          map_stab p _ _ h = ∑ i, A i * Q i ∧
          ∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧ ∀ (κ : approximation_teichmuller.frame_data_structure_height_bound_existence Φ B s) (l E : ℕ) R₀, R₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k
              →
            κ.monic_homogeneous_degree_condition 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧
              approximation_teichmuller.frame_data_structure_height_bound_existence.monic_homogeneous_degree_condition 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

end multivariate_polynomial_homogeneous.hensel_lifting_filtration
