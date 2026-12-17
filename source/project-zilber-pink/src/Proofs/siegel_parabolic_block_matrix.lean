import Proofs.siegel_parabolic_covering_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n : ℕ}

def matrix_map_subtype {R ι : Type} [Zero R] (n : ℕ) (v : ι → R) : Matrix ι (Fin (n + 1)) R := Matrix.of fun i => Fin.cons (v i) 0
def theta_log_map (y : Fin n → ℂ) : triplet_structure (n + 1) := diagonal (Fin.cons 0 fun j => log (y j) / (Real.pi * I))
def reindexed_product_function (p : parameter_triple g n) : triplet_structure (g + (n + 1)) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 (matrix_map_subtype n p.2.1) (matrix_map_subtype n p.2.1)ᵀ (theta_log_map p.2.2))
def sub_zero_one (n : ℕ) : Sub (n + 1) := Submodule.span ℚ {single 0 0 1}
def exists_decomposition (𝔥 : Lie g) (B : Submodule ℚ (fin_g_coproduct g → ℚ)) (v₀ : fin_g_coproduct g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (parameter_triple g n) := {p | p.1 ∈ h_omega_set 𝔥 ∧
      (∃ v ∈ span_rational_set ℝ (B : Set (fin_g_coproduct g → ℚ)), p.2.1 = affine_transform p.1 fun i => (v₀ i : ℝ) + v i) ∧
      ∃ w ∈ span_rational_set ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => exp_decay_factor ((w₀ j : ℂ) + w j)}
def theta_level_inductive_condition : Prop := ∀ g n M c 𝒯, good_function_structure_probabilistic_independence_bounds g M c 𝒯 → ∀ D : cell_lifting_data g (n + 1) M (sub_zero_one n),
  (∀ S', (S' ⊆ up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function (convex_set_univ g n) ∧ D.is_toric_image_set S') ↔ ∃ 𝔥 B v₀ L w₀, (h_omega_set 𝔥).Nonempty ∧
    (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧ S' = up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function (exists_decomposition 𝔥 B v₀ L w₀)) ∧
  ∃ 𝔥 T, good_sequence_properties 𝔥 T ∧ pair_well_formed g (sub_zero_one n) ≤ 𝔥 ∧ up (extended_siegel_domain g (n + 1)) D.θ reindexed_product_function (convex_set_univ g n) = jet_universe_contains_special_set (star_preserves_lie_bracket g (n + 1) M) (shifted_set 𝔥 T) ∧
    product_height 𝔥 T = g * (g + 1) / 2 + g + n + 1
def bounded_mem (τ : triplet_structure g) (v : fin_g_coproduct g → ℝ) : ℂ := (fun j => (v (.inr j) : ℂ)) ⬝ᵥ affine_transform τ v
def alg_hom_rename (m : ℕ) (f : triplet_structure g → (Fin g → ℂ) → ℂ) (τ : triplet_structure g) (v : fin_g_coproduct g → ℝ) : ℂ := f τ (affine_transform τ v) * exp_decay_factor (-(m * bounded_mem τ v))
def automorphic_transformation_property (Γ : Subgroup (multiplicative_submultiplicative g)) (k m : ℕ) (u : triplet_structure g → (fin_g_coproduct g → ℝ) → ℂ) : Prop :=
  (∀ γ ∈ Γ, ∀ τ ∈ symm_implies g, ∀ v, u (multiplicative_action_instance γ.1 τ) (toR (omega_is_good γ.1) *ᵥ v) = (den γ.1 τ).det ^ k * u τ v) ∧
  (∀ τ ∈ symm_implies g, ∀ v, ∀ l : fin_g_coproduct g → ℤ, u τ (v + fun i => (l i : ℝ)) =
    exp_decay_factor (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ)) * u τ v) ∧
  ∀ (γ : multiplicative_submultiplicative g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ symm_implies g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ v, ‖u (multiplicative_action_instance γ.1 τ) v‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k
def automorphic_form_characterization : Prop := ∀ g, (∀ τ ∈ symm_implies g, Function.Surjective (affine_transform τ) ∧ ∀ (γ : multiplicative_submultiplicative g) v,
    transformed_vector_theta_series_lie_algebra γ.1 τ (affine_transform τ v) = affine_transform (multiplicative_action_instance γ.1 τ) (toR (omega_is_good γ.1) *ᵥ v)) ∧
  ∀ (Γ : Subgroup (multiplicative_submultiplicative g)) k m f, jacobi_form_conditions Γ k m f ↔
    DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ symm_implies g} ∧ automorphic_transformation_property Γ k m (alg_hom_rename m f)

theorem transposed_hankel_product_is_scalar {R ι : Type} [CommRing R] [Fintype ι] (p q : ι → R) :
    (matrix_map_subtype n q)ᵀ * matrix_map_subtype n p = (q ⬝ᵥ p) • single 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [matrix_map_subtype, Matrix.mul_apply, dotProduct, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem hankel_matrix_mul_vector {R ι κ : Type} [CommRing R] [Fintype ι] (A : Matrix κ ι R) (p : ι → R) : A * matrix_map_subtype n p = matrix_map_subtype n (A *ᵥ p) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [matrix_map_subtype, Matrix.mul_apply, Matrix.mulVec, dotProduct]
theorem hankel_matrix_additive {R ι : Type} [AddZeroClass R] (p q : ι → R) : matrix_map_subtype n (p + q) = matrix_map_subtype n p + matrix_map_subtype n q := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [matrix_map_subtype]
theorem hankel_matrix_map_commutes {R S ι : Type} [Zero R] [Zero S] (f : R → S) (h : f 0 = 0) (p : ι → R) :
    (matrix_map_subtype n p).map f = matrix_map_subtype n fun i => f (p i) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [matrix_map_subtype, h]
theorem theta_shift_identity_siegel_parabolic_covering (τ : triplet_structure g) (v : fin_g_coproduct g → ℝ) (y : Fin n → ℂ) :
    reindexed_product_function (τ, affine_transform τ v, y) = scaled_y0 τ (matrix_map_subtype n v) (theta_log_map y + bounded_mem τ v • single 0 0 1) := by
  have a : tau_matrix τ * real_cast_bound_at_level (matrix_map_subtype n v) = matrix_map_subtype n (affine_transform τ v) := by rw [real_cast_bound_at_level, hankel_matrix_map_commutes _ ofReal_zero, hankel_matrix_mul_vector]; rfl
  have b : real_cast_bound_at_level (matrix_map_subtype n v).toRows₂ = matrix_map_subtype n fun j => (v (.inr j) : ℂ) := hankel_matrix_map_commutes _ ofReal_zero fun j => v (.inr j)
  rw [scaled_y0, a, b, transposed_hankel_product_is_scalar, transposed_hankel_product_is_scalar, dotProduct_comm (affine_transform τ v), reindexed_product_function, bounded_mem]
  congr 2
  module

end theta_series_lie_algebra.siegel_parabolic_covering
