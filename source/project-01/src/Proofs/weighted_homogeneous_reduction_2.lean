module
public import Proofs.witt_cone_weighted_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial descent_data_frobenius_lifting

def weighted_homogeneous_reduction : Prop :=
  ∀ (σ k : Type) [CommRing k] (w w' : σ → ℕ) (q : σ → Polynomial ℤ) (s : Finset σ),
    (∀ v, w v = 0 → v ∈ s ∧ (q v).Monic ∧ w' v = 0) →
    ∀ (d : ℕ) (G : MvPolynomial σ k), G.IsWeightedHomogeneous w d →
      ∃ G' : MvPolynomial σ k, G'.IsWeightedHomogeneous w d ∧
        G'.totalDegree ≤ d + ∑ v ∈ s, (q v).natDegree ∧
        G'.weightedTotalDegree w' ≤ G.weightedTotalDegree w' ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (z : σ → A),
          (∀ v, w v = 0 → Polynomial.aeval (z v) (q v) = 0) → aeval z G' = aeval z G

def constant_coefficient_vanishing_graded_kernel_cone_3 : Prop :=
  ∀ (𝒞 : Cone) (y : 𝒞.η) (q : Polynomial (MvPolynomial 𝒞.θ ℤ)), 𝒞.wt y = 0 →
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I →
    ∀ (A : Type) [CommRing A] (z : 𝒞.θ ⊕ 𝒞.η → A), (∀ G ∈ 𝒞.I, aeval z G = 0) →
      Polynomial.aeval (z (.inr y)) (q.map constantCoeff) = 0

def weight_positive_vanishing : Prop :=
  ∀ (𝒞 : Cone) (k : Type) [Field k] (z : 𝒞.θ ⊕ 𝒞.η → k), (∀ G ∈ 𝒞.I, aeval z G = 0) →
    (∀ m, z (.inl m) = 0) → ∀ y, 0 < 𝒞.wt y → z (.inr y) = 0

def degree_bound_reduction : Prop :=
  ∀ (𝒞 : Cone) (c : ℕ), 𝒞.cone_bounded_degree_monic_family c →
    ∀ (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] (x : D → valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
      (P : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth), (∀ j, 𝒞.frame_structure_ideal_saturation_main_theorems (x j)) → 𝒞.cone_evaluation_cross_scale_structure x g w P →
      ∃ P' : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth, 𝒞.cone_evaluation_cross_scale_structure x g w P' ∧ ∀ f, (P' f).totalDegree ≤ w + c

def main_implication_chain_1_graded_kernel_cone : Prop := weighted_homogeneous_reduction → constant_coefficient_vanishing_graded_kernel_cone_3 → degree_bound_reduction

def weighted_homogeneous_nonvanishing_graded_kernel_cone : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (x : valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) k) (g w : ℕ)
    (P : computable_with_exp_bound k 𝒞.depth), (∀ G ∈ 𝒞.I, aeval x G = 0) →
    P.IsWeightedHomogeneous (fun v => 𝒞.action_2 v.1.1 * p ^ v.1.2) w →
    weightedTotalDegree (fun v => v.1.2) P ≤ g → ev k _ x P ≠ 0 → ¬ p ∣ w ∨ p * g < w →
      ∃ m, (x (.inl m)).coeff 0 ≠ 0

def main_implication_chain_2_graded_kernel_cone : Prop := weight_positive_vanishing → weighted_homogeneous_nonvanishing_graded_kernel_cone

def degree_increment : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k D : Type) [Field k] [Infinite k] [Finite D]
    (x : D → valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) k) (g w m : ℕ) (P : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth),
    (∀ j, ∃ a, (x j (.inl a)).coeff 0 ≠ 0) → 𝒞.cone_evaluation_cross_scale_structure x g w P →
      ∃ P' : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth, 𝒞.cone_evaluation_cross_scale_structure x g (w + m) P'

def main_implication_chain_3_graded_kernel_cone : Prop := nonvanishing_linear_combination_descent_data_frobenius_lifting → degree_increment

def separable_root_solution_existence : Prop :=
  ∀ (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ) (g w c : ℕ),
    root.IsWeightedHomogeneous 𝒞.action_2 0 → q.Monic → Polynomial.aeval root q ∈ 𝒞.I →
    (q.map (Int.castRingHom k)).Separable →
    (∀ ω : k, Polynomial.aeval ω q = 0 → 𝒞.cone_proliferation_property p (𝒞.root_ideal_span root ω) g w c) →
    ∀ (D : Type) [Finite D] (x : D → valuation_ring_structure p (𝒞.θ ⊕ 𝒞.η) k), (∀ j, 𝒞.frame_structure_ideal_saturation_main_theorems (x j)) →
      ∃ P : 𝒞.Φ → computable_with_exp_bound k 𝒞.depth, 𝒞.cone_evaluation_cross_scale_structure x g w P

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
