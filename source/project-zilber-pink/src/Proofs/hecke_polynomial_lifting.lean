import Proofs.frame_pade_approximation
import Proofs.vojta_triple_product

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.LT.A filtration_structure_module_map_teichmuller_2
open frobenius_lift_framework (graded_structure)
open differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2)

structure main_structure_graded_algebra_evaluation_complex (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) {l : ℕ} (H : graded_structure D.n l) (P : sq_matrix D.n ℂ) : Prop where
  tower_one_lower_bound : matrix_degree_bounded.growth_param_conditions D D.y₀ 𝔱
  σ : Std H
  un : IsUnit P
  hm : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P
  eval_shift_hom : ∀ x, P *ᵥ x ∈ cons_bit 𝔱 ↔ x ∈ kernel_zero_submodule H
  sj : ∀ σ : fixed_weight_structure, intertwining_matrix_structure_valuation_embedding_lifting H H (P⁻¹ * P.map σ)
def all_data_admit_good_polynomial_valuation_embedding_lifting_2 : Prop := ∀ D C (g : local_data_structure_weight_decomposition_proximity D C), main_structure_graded_algebra_evaluation_complex D g.𝔱 g.H₀ g.P₀
def consequences : Prop := ∀ D 𝔱 l (H : graded_structure D.n l) P, Top.is_zero_or_monomial D → main_structure_graded_algebra_evaluation_complex D 𝔱 H P → ∀ o, H.wt o ≠ 0 →
  (∃ σ, B D.L (unit_conjugate D.y₀) (S σ (P *ᵥ prime_bound o)) ≠ 0) ∧ ∃ W, is_ad_invariant D.L W ∧ P *ᵥ prime_bound o ∈ W ∧ ∀ σ,
    (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧ S σ (P *ᵥ prime_bound o) = c • P *ᵥ prime_bound o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ prime_bound o)) z = 0
def invariant_subspace_existence : Prop := ∀ D 𝔱 l (H : graded_structure D.n l) P s op m ν h orthogonal_pair_l, main_structure_graded_algebra_evaluation_complex D 𝔱 H P → paired_weight_structure H s op m ν h → H.wt orthogonal_pair_l ≠ 0 →
  B D.L (unit_conjugate D.y₀) (P *ᵥ prime_bound orthogonal_pair_l) ≠ 0 → (∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ : fixed_weight_structure, (P⁻¹ * P.map σ) a orthogonal_pair_l ≠ 0) →
  ∃ T, matrix_degree_bounded.good_submodule_condition D.y₀ 𝔱 T ∧ cons_bit T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ prime_bound o ∨ v = P *ᵥ prime_bound (op o)}
def local_field_conditions : Prop := (∀ a : ℂ, IsAlgebraic ℚ a → ∃ c, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = a) ∧ ∀ p (e : Loc p), 2 < p →
  (∀ w (k : ℕ), e.sigma_on_W w = w → ∃ z : ℤ, (p : e.W) ^ k ∣ w - z) ∧
  (∀ (s₀ d : e.W) (s : ℂ), IsUnit s₀ → (p : e.W) ∣ d - s₀ ^ 2 → s ^ 2 = e.ι d → ∃ w, (e.ι w : ℂ) = s ∧ ((p : e.W) ∣ w - s₀ ∨ (p : e.W) ∣ w + s₀)) ∧
  ∃ ζ : e.Wˣ, e.sigma_on_W ζ = ζ⁻¹.1 ∧ ∀ k : ℤ, ¬ (p + 1 : ℤ) ∣ k → IsUnit ((ζ ^ k).1 - 1)
def galois_fixed_matrix_factorization : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) p (v : matrix_degree_bounded.transcendental_witness p) (g g' : sq_matrix D.n ℂ), ∀ y ∈ D.X, p.Prime → L.parabolic_automorphism_structure D.L g → g * g' = 1 → (∀ σ : fixed_weight_structure, g.map σ = g) →
  g *ᵥ unit_conjugate y = unit_conjugate y → (∀ i j, g i j ∈ v.V ∧ g' i j ∈ v.V) → ∃ θ, le_pow_base_bound θ = g ∧ matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ transpose_2 θ y = y
def heat_kernel_expansion : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => (∃ P P' : sq_matrix D.n e.W, matrix_to_complex e P = e.P₀ ∧ matrix_to_complex e P' = e.P₀⁻¹) ∧ ∀ (J : Set (Fin D.n)) (x : vec_2 D.n e.W) (k : ℕ),
  (∀ (σ : fixed_weight_structure) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.sigma_on_W (x i) = x i ∧ (i ∉ J → x i = 0)) →
  ∃ (a : vec_2 D.n ℚ) (x' : vec_2 D.n e.W), unit_conjugate (int_to_rat_coe a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
    ∀ i, e.sigma_on_W (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i
def m_def_14 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ ν (z : e.Wˣ) (k : ℕ), e.sigma_on_W z = z → ∃ (θ : sq_matrix D.n ℚ) (u : Fin e.l₀ → e.Wˣ), matroid_structure_entropy_decomposition_determinant_4 D p θ ∧
  transpose_2 θ D.y₀ = D.y₀ ∧ le_pow_base_bound θ * e.P₀ = e.P₀ * matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ u) ∧ (∀ k, e.sigma_on_W (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (prod_pow_units u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : fixed_weight_structure) V, joint_eigenvector e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → prod_pow_units u w = 1)
def main_implication_chain_valuation_embedding_lifting : Prop := loc_global_hypotheses → all_data_admit_good_polynomial_valuation_embedding_lifting_2 → m_def_14 → F_divisibility_and_fixed_point_condition

end almost_complex_lattice_automorphic.pade_approximation_main.valuation_embedding_lifting
