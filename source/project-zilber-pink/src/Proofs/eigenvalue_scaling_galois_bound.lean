import Proofs.adjugate_intertwining
import Proofs.bounded_field_degree_2
import Proofs.finite_order_eigenvalue_props
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (parabolic_automorphism_structure)
open Lie (is_good_transform)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation ad_embed_eq_mapMatrix)
variable {n m : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']
variable {u g s ε : sq_matrix n K} {x : vec_2 n K}
variable [IsAlgClosed K] (matrix_block_embedding : eigenvalue_exponentiation_property) (hk : (transpose_relation L ℚ).det ≠ 0)
include matrix_block_embedding hk
theorem eigenvalue_scaling_existence (a : parabolic_automorphism_structure L s) (t : cyclic_vector_property_cartan_subalgebra_spectral s) (φ : K → ℤ) (hφ : ∀ μ ∈ set_indicator_representation s, ∀ ν ∈ set_indicator_representation s, φ (μ * ν) = φ μ + φ ν) {z : K} (z0 : z ≠ 0) :
    ∃ τ ∈ U L K, ∀ (μ : K) v, s *ᵥ v = μ • v → τ *ᵥ v = z ^ φ μ • v := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : sq_matrix n K, ∀ (μ : K) v, s *ᵥ v = μ • v → δ *ᵥ v = (φ μ : K) • v := ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (aeval_eigenvalue_action h (Lagrange.interpolate (spectrum_is_finite (s := s)).toFinset id fun μ => (φ μ : K))).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (spectrum_is_finite.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨y, rfl⟩ := ad_surjective hk (δ := δ) (linear_map_agrees_on_diagonalizable t (f := almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L K ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft K δ - LinearMap.mulRight K δ) ∘ₗ almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L K) fun μ v o h => matrix_equal_on_diagonalizable_eigenvectors t fun ν w o' h' => by
      show ad L K (δ *ᵥ v) *ᵥ w = (δ * ad L K v - ad L K v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a.commutator_x, h, h', almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, mul_smul]), hφ μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  obtain ⟨c, c0, hc⟩ := matrix_block_embedding n L hk
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z c0
  obtain ⟨τ, m, hτ⟩ := hc K y r (ne_zero_pow c0.ne' z0) ⟨(spectrum_is_finite (s := s)).toFinset.image φ, matrix_equal_on_diagonalizable_eigenvectors t fun μ v o h => by
    rw [← Polynomial.aeval_map_algebraMap K, aeval_eigenvalue_action (hδ μ v h), zero_mulVec, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_image_of_mem φ (spectrum_is_finite.mem_toFinset.2 ⟨v, o, h⟩)) (by simp), zero_smul]⟩
  exact ⟨τ, m, fun μ v h => by rw [hτ v _ (hδ μ v h), _root_.zpow_mul, _root_.zpow_natCast]⟩
theorem torsion_free_membership_criterion (a : parabolic_automorphism_structure L s) (t : cyclic_vector_property_cartan_subalgebra_spectral s) (Γ : Subgroup Kˣ) [IsMulTorsionFree Γ] (h : ∀ μ ∈ set_indicator_representation s, ∃ γ : Γ, γ.1.1 = μ) : s ∈ U L K := by
  classical
  let w : Additive Γ → K := fun γ => γ.toMul.1.1
  have nat_log_eval : Function.Injective w := fun _ _ e => Additive.toMul.injective (Subtype.ext (Units.ext e))
  let M := Submodule.span ℤ (w ⁻¹' set_indicator_representation s)
  haveI : Module.Finite ℤ M := .span_of_finite ℤ (spectrum_is_finite.preimage nat_log_eval.injOn)
  have b := Module.Free.chooseBasis ℤ M
  have e : ∀ j (x : M), Function.extend (fun x : M => w x) (b.coord j) 0 (w x) = b.coord j x := fun j =>
    (nat_log_eval.comp Subtype.val_injective).extend_apply _ _
  have k : ∀ μ ∈ set_indicator_representation s, ∃ x : M, w x = μ := fun μ m => let ⟨γ, e⟩ := h μ m
    ⟨⟨.ofMul γ, Submodule.subset_span (show w (.ofMul γ) ∈ set_indicator_representation s from Set.mem_of_eq_of_mem e m)⟩, e⟩
  have l : ∀ T : Finset _, ∃ τ ∈ U L K, ∀ (x : M) v, s *ᵥ v = w x • v → τ *ᵥ v = w (∑ j ∈ T, b.repr x j • b j : M) • v := fun T => by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, one_mem _, fun x v _ => (one_mulVec v).trans (one_smul K v).symm⟩
    | cons j T m ih =>
      obtain ⟨τ, t1, t2⟩ := ih
      obtain ⟨τ', sum_bounded_by_next_growth, opaque_implication_3⟩ := eigenvalue_scaling_existence matrix_block_embedding hk a t (Function.extend (fun x : M => w x) (b.coord j) 0) (fun μ m ν m' => by
        obtain ⟨x, rfl⟩ := k μ m
        obtain ⟨y, rfl⟩ := k ν m'
        rw [e, e, ← map_add, ← e]
        rfl) (z := w (b j)) (Units.ne_zero _)
      refine ⟨τ * τ', mul_mem t1 sum_bounded_by_next_growth, fun x v o => ?_⟩
      rw [← mulVec_mulVec, opaque_implication_3 _ v o, mulVec_smul, t2 x v o, e, smul_smul, Finset.sum_cons]
      exact congrArg (fun c => (c * _) • v) (Units.val_zpow_eq_zpow_val _ _).symm
  obtain ⟨τ, m, hτ⟩ := l Finset.univ
  rwa [matrix_equal_on_diagonalizable_eigenvectors t (A := s) (B := τ) fun μ v o c => by
    obtain ⟨x, rfl⟩ := k μ ⟨v, o, c⟩
    rw [hτ x v c, b.sum_repr, c]]
omit hk in
theorem galois_group_subring_bound {l : ℕ} {H : frobenius_lift_framework.graded_structure n l} (σ : algebraic_group_decomposition.Std H) : algebraic_group_decomposition.G H ⊤ (⊤ : Subring K) ≤ U H.L K := by
  refine sup_le (Submonoid.closure_le.2 ?_) (std_unit_group_bound σ _)
  · rintro _ ⟨ν, z, -, -, rfl⟩
    have nat_log_eval : Function.Injective fun k : ℤ => (2 : K) ^ k := fun a b e => zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)
      (Rat.cast_injective (α := K) (by simpa using e))
    have d : ∀ (z : Kˣ) i, H.nat_poly_bound_growth_bound_predicates ν z *ᵥ Pi.single i 1 = z.1 ^ (H.wt i ⬝ᵥ ν) • (Pi.single i 1 : vec_2 n K) := fun z i => by
      rw [frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_mulVec_single, ← Pi.single_smul', Units.val_zpow_eq_zpow_val, smul_eq_mul]
    have k : ∀ μ ∈ set_indicator_representation (H.nat_poly_bound_growth_bound_predicates ν (Units.mk0 (2 : K) two_ne_zero)), ∃ k : ℤ, (2 : K) ^ k = μ := fun μ ⟨v, o, e⟩ =>
      let ⟨i, c⟩ := Function.ne_iff.1 o
      ⟨_, (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : K) two_ne_zero) _).symm.trans
        (mul_right_cancel₀ c ((mulVec_diagonal _ _ i).symm.trans (congrFun e i)))⟩
    obtain ⟨τ, m, hτ⟩ := eigenvalue_scaling_existence matrix_block_embedding σ.transpose_relation (algebraic_group_decomposition.group_element_property_algebraic_group_decomposition ν (Units.mk0 (2 : K) two_ne_zero)) (eq_top_iff.2 ((Pi.basisFun K _).span_eq.ge.trans
      (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        rw [Pi.basisFun_apply]
        exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2 (d _ i))))))
      (Function.extend (fun k : ℤ => (2 : K) ^ k) id 0) (fun μ m ν m' => by
        obtain ⟨a, rfl⟩ := k μ m
        obtain ⟨b, rfl⟩ := k ν m'
        rw [← zpow_add₀ two_ne_zero, nat_log_eval.extend_apply, nat_log_eval.extend_apply, nat_log_eval.extend_apply]
        rfl) z.ne_zero
    rwa [ext_of_mulVec_single (M := H.nat_poly_bound_growth_bound_predicates ν z) (N := τ) fun i => by rw [hτ _ _ (d _ i), d, Units.val_mk0, nat_log_eval.extend_apply]; rfl]
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
