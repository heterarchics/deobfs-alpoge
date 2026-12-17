module
public import Proofs.specialization_congruence
public import Proofs.witt_vector_polynomials_5

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame witt_vector_truncation_agreement_core_diophantine_approximation)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial derivation_height_bounds)

def solution_triple_condition_graded_valuation_witt_vectors {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : auxiliary_structure_system_frame γ s Φ B) (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S) :
    Prop := IsUnit (ring_hom_from_pq c T 𝓜.dl) ∧ poly_eval_via_split_hom c T Θ 𝓜.W = 0 ∧ ∀ f, ring_hom_from_pq c T 𝓜.dl * v f = poly_eval_via_split_hom c T Θ (𝓜.el f)

def ode_fixed_point_lipschitz : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
  (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, valuation_weight_filtration.coeff_in_filter_scaled Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : tree_truncation_data p ν (computable_with_exp_bound S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (level_weight p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (teichm_ller_lift p _ S)) (N i)).coeff j ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ S 1 t

def root_existence_lift : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → witt_vector_truncation_agreement_core_diophantine_approximation n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ witt_vector_truncation_agreement_core_diophantine_approximation n θ' θ

def evaluation_extension_property_graded_valuation_witt_vectors : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
  (R : witt_mv_polynomial K n ζ), 0 < n → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → ∃ R' : witt_mv_polynomial K n (Option ζ), R' ∈ weight_eq_submodule p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : tree_truncation_data p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def perturbation_existence_property_graded_valuation_witt_vectors : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → ∃ ρ : tree_truncation_data p Φ (computable_with_exp_bound (witt_mv_polynomial K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * dual_vector_sum_formula p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : tree_truncation_data p (Fin s) A) (Θ : WittVector p A) (v : tree_truncation_data p Φ A),
        solution_triple_condition_graded_valuation_witt_vectors 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : grid_index_type fun _ : Fin s => n, t ≤ dual_vector_sum_formula p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (tiling_type : WittVector p A) (v' : tree_truncation_data p Φ A),
          solution_triple_condition_graded_valuation_witt_vectors 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) tiling_type v' ∧ ∀ f, witt_vector_truncation_agreement_core_diophantine_approximation n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def witt_vector_truncation : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → ∀ n t : ℕ, 0 < n → ∃ D' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → ∀ (κ : combinatorial_data_structure Φ B s) (l E k : ℕ) Q R,
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → κ.monic_homogeneous_degree_condition 𝓜 l E p n c Q R → ∀ J, dual_vector_sum_formula p 1 J ≤ t →
      ∃ R', R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (k + D' : ℕ) ∧ κ.monic_homogeneous_degree_condition 𝓜 l (E + D') p n c (D p _ J Q) R'

def polynomial_decomposition_property_graded_valuation_witt_vectors : Prop := ∀ s n k : ℕ, 0 < n → ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : witt_mv_polynomial K n (Fin s)), Q ≠ 0 → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → grid_index_type fun _ : Fin s => n) (A : Fin m → witt_mv_polynomial K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, dual_vector_sum_formula p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 e

def combined_decomposition_perturbation_property : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → ∀ Q₀ : witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → witt_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s))
      (h : MvPolynomial (Fin s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧ ∀ (κ : combinatorial_data_structure Φ B s) (l E : ℕ) R₀, R₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → κ.monic_homogeneous_degree_condition 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧ combinatorial_data_structure.monic_homogeneous_degree_condition 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def implies_evaluation_extension : Prop := derivation_height_bounds → evaluation_extension_property_graded_valuation_witt_vectors
def implies_perturbation_existence : Prop := ode_fixed_point_lipschitz → root_existence_lift → perturbation_existence_property_graded_valuation_witt_vectors
def implies_degree_increment : Prop := perturbation_existence_property_graded_valuation_witt_vectors → evaluation_extension_property_graded_valuation_witt_vectors → witt_vector_truncation
def implies_polynomial_decomposition_graded_valuation_witt_vectors_2 : Prop := evaluation_extension_property_graded_valuation_witt_vectors → polynomial_decomposition_property_graded_valuation_witt_vectors
def implies_combined_property : Prop := witt_vector_truncation → polynomial_decomposition_property_graded_valuation_witt_vectors → combined_decomposition_perturbation_property

theorem iterated_exp_properties_conjunction (collective_hypotheses_height_bound_implications : derivation_height_bounds) (fixed : ode_fixed_point_lipschitz) (lift : root_existence_lift) (clear : implies_evaluation_extension)
    (witt_lift_plus_teichmuller : implies_perturbation_existence) (taylor : implies_degree_increment) (lift_implies_growth_bound : implies_polynomial_decomposition_graded_valuation_witt_vectors_2) (family : implies_combined_property) :
    combined_decomposition_perturbation_property := family (taylor (witt_lift_plus_teichmuller fixed lift) (clear collective_hypotheses_height_bound_implications)) (lift_implies_growth_bound (clear collective_hypotheses_height_bound_implications))

end bounded_height_framework.V.graded_valuation_witt_vectors
