import Proofs.matrix_theta_equivalence
import Proofs.block_diagonal_sigma_decomp
import Proofs.standard_etale_chart

open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice
open galois_stabilizer_arithmetic
open scoped InnerProductSpace
noncomputable section
namespace lattice_reindexing_linear_maps

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}

theorem frobenius_identity_matrix : matrix_equivalence_via_linear_map Ω Ω (LinearMap.id : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n) := ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem composition_preserves_relation_lattice_reindexing_linear_maps {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ} {φ : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n'}
    {ψ : pair_of_rational_vectors n' →ₗ[ℚ] pair_of_rational_vectors m} (k : matrix_equivalence_via_linear_map Ω Ω' φ) (k' : matrix_equivalence_via_linear_map Ω' W ψ) : matrix_equivalence_via_linear_map Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def inj (i : ι) : pair_of_rational_vectors (m i) →ₗ[ℚ] pair_of_rational_vectors (Σ i, m i) where
  toFun a := piSum_of_families (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

set_option linter.unusedSectionVars false

theorem block_diag_inj_eq_pi_single (i j : ι) (a : pair_of_rational_vectors (m j)) : frobenius_complement_map i (inj j a) = Pi.single (M := fun i => pair_of_rational_vectors (m i)) j a i :=
  rfl

theorem block_diag_inj_is_linear_map_i (i : ι) : matrix_equivalence_via_linear_map (blockDiagonal' W) (W i) (frobenius_complement_map i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (block_diagonal_quadratic_form_component (replace_form a) i).symm⟩

theorem block_diag_inj_is_linear_map (i : ι) : matrix_equivalence_via_linear_map (W i) (blockDiagonal' W) (inj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (block_diagonal_quadratic_form_component (Ω := W) (replace_form (inj i a)) j) x).trans ?_
    exact congrFun (Pi.apply_single (fun j => matrix_add_monoid_hom (W j)) (fun _ => map_zero _) i a j) x⟩

theorem block_diag_inj_apply_linear_map (y : ∀ i, pair_of_rational_vectors (m i) →ₗ[ℚ] pair_of_rational_vectors (m i)) (i a) : frobenius_complement_map i (block_diagonal_linear_map_sigma_decomposition_and_lattice y a) = y i (frobenius_complement_map i a) := rfl

end

end lattice_reindexing_linear_maps

end
