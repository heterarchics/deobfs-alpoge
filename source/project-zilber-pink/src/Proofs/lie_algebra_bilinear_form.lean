import Proofs.pairing_additivity_lemma
import Proofs.block_diag_matrix_equiv
import Proofs.rational_matrix_extend_scalars
import Proofs.nilpotent_block_matrix_id
import Proofs.conjugation_sandwich

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.axiom_dimension_formula
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.LT.block_matrix_bilinear
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

section
variable {R : Type} [CommRing R]
theorem eigenvector_separation {M N : matrix_over ((g₁ + g) + (r₁ + r)) R}
    (h : ∀ u v, M (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r u) (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r v) = N (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r u) (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r v)) : M = N := by
  ext x y
  obtain ⟨u, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).surjective y
  exact h u v
variable (A A' : matrix_over (g₁ + r₁) R) (B B' : matrix_over (g + r) R)
theorem add_add_lie_algebra_decomposition : map_finset_sum_matrix A B + map_finset_sum_matrix A' B' = map_finset_sum_matrix (A + A') (B + B') := eigenvector_separation fun u v => by
  simp only [Matrix.add_apply, blockDiag_apply_eq_fromBlocks]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem sub_sub_2 : map_finset_sum_matrix A B - map_finset_sum_matrix A' B' = map_finset_sum_matrix (A - A') (B - B') := eigenvector_separation fun u v => by
  simp only [Matrix.sub_apply, blockDiag_apply_eq_fromBlocks]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem smul_lie_algebra_decomposition (c : R) : c • map_finset_sum_matrix A B = map_finset_sum_matrix (c • A) (c • B) := eigenvector_separation fun u v => by
  simp only [Matrix.smul_apply, blockDiag_apply_eq_fromBlocks]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem zero_zero_lie_algebra_decomposition : map_finset_sum_matrix (0 : matrix_over (g₁ + r₁) R) (0 : matrix_over (g + r) R) = 0 := by
  rw [blockDiag_eq_reindex_fromBlocks, fromBlocks_zero]; rfl
theorem block_diag_one_lie_algebra_decomposition : map_finset_sum_matrix (1 : matrix_over (g₁ + r₁) R) (1 : matrix_over (g + r) R) = 1 := by
  rw [blockDiag_eq_reindex_fromBlocks, fromBlocks_one, reindex_apply, submatrix_one_equiv]
variable {A A' B B'}
theorem block_diag_injective_lie_algebra_decomposition (h : map_finset_sum_matrix A B = map_finset_sum_matrix A' B') : A = A' ∧ B = B' :=
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  ⟨this.1, this.2.2.2⟩
theorem block_diag_pred_iff : anti_commutes_with_J (map_finset_sum_matrix A B) ↔ anti_commutes_with_J A ∧ anti_commutes_with_J B := by
  have left_kernel_of_one_minus_eps : (J (Fin ((g₁ + g) + (r₁ + r))) R) = map_finset_sum_matrix (J (Fin (g₁ + r₁)) R) (J (Fin (g + r)) R) := eigenvector_separation fun u v => by
    rw [blockDiag_apply_eq_fromBlocks]
    rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
      simp [sumSumComm_inl_inl, sumSumComm_inl_inr, sumSumComm_inr_inl, sumSumComm_inr_inr, Matrix.J, one_apply, (box_add_rearrangement g₁ r₁ g r).injective.eq_iff]
  rw [anti_commutes_with_J, left_kernel_of_one_minus_eps, blockDiag_transpose_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, add_add_lie_algebra_decomposition, ← zero_zero_lie_algebra_decomposition]
  exact ⟨block_diag_injective_lie_algebra_decomposition, fun h => congrArg₂ map_finset_sum_matrix h.1 h.2⟩
theorem eigenvector_iff_diag_eigenvalue (B : matrix_over (g + r) R) (c : R) (j : Fin r) : B *ᵥ low R g j = c • low R g j ↔
    ∀ y, B y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then c else 0 := by
  simp [funext_iff, mulVec, dotProduct, low, Pi.single_apply]
theorem block_diag_low_eigenvalue_split (c : R) : (∀ j, map_finset_sum_matrix A B *ᵥ low R (g₁ + g) j = c • low R (g₁ + g) j) ↔
    (∀ j, A *ᵥ low R g₁ j = c • low R g₁ j) ∧ ∀ j, B *ᵥ low R g j = c • low R g j := by
  simp only [eigenvector_iff_diag_eigenvalue]
  rw [Fin.forall_fin_add]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rw [← sum_inl_natAdd_eq_natAdd_castAdd, ← sumSumComm_inl_inl, (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, blockDiag_apply_eq_fromBlocks]
  · rw [← sum_inr_natAdd_eq_natAdd_natAdd, ← sumSumComm_inr_inl, (sum_sum_comm_equiv_block_matrix_bilinear_3 g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, blockDiag_apply_eq_fromBlocks]
end

theorem lie_algebra_galois_descent {𝔩 : Lie G} {X : matrix_over G ℂ} : X ∈ cons_bit 𝔩 ↔ ∀ f : ℂ →ₗ[ℚ] ℚ, X.map f ∈ 𝔩 :=
  analytic_coordinate_subalgebra.generator_in_span_modular_pair_constructions (U := 𝔩.toSubmodule)
theorem block_diag_toC_commutes (A : matrix_over (g₁ + r₁) ℚ) (B : matrix_over (g + r) ℚ) : toC (map_finset_sum_matrix A B) = map_finset_sum_matrix (toC A) (toC B) :=
  blockDiag_map_block_matrix_bilinear _ Rat.cast_zero A B

def ev (T : triplet_structure G) : matrix_over G ℂ →ₗ[ℂ] triplet_structure G where
  toFun M := tau_matrix T * M * extract_row_from_torus T
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem eq_map_ev (𝔩 : Lie G) (T : triplet_structure G) : idempotent_trace_decomposition 𝔩 T = (cons_bit 𝔩).map (ev T) := by
  rw [idempotent_trace_decomposition, cons_bit, Submodule.map_span, ← Set.image_comp]; rfl
theorem eval_linear_map_equals_eval (T : triplet_structure G) (M : matrix_over G ℂ) :
    ev T M = M.toBlocks₁₁ * T + M.toBlocks₁₂ + -T * (M.toBlocks₂₁ * T + M.toBlocks₂₂) := by
  show tau_matrix T * M * extract_row_from_torus T = _
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [Matrix.mul_assoc, extract_row_from_torus, tau_matrix, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.one_mul]
theorem ev_block_diag_zero (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) (B : matrix_over (g + r) ℂ) :
    ev (combine_integrals s T) (map_finset_sum_matrix 0 B) = combine_integrals 0 (ev T B) := by
  have h : -combine_integrals s T = combine_integrals (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [additive_block_matrix_bilinear, add_neg_cancel, add_neg_cancel, block_matrix_reindex_from_blocks, fromBlocks_zero]; rfl)
  conv_rhs => rw [← (ev s).map_zero]
  simp only [eval_linear_map_equals_eval, h, blockDiag_toBlocks, multiplicative_block_matrix_bilinear, additive_block_matrix_bilinear]

theorem proj {T : triplet_structure G} {K : matrix_over G ℂ} (h1 : K * extract_row_from_torus T = I • extract_row_from_torus T) (h2 : tau_matrix T * K = -I • tau_matrix T) (Z : matrix_over G ℂ) :
    ev T ((1 + I • K) * Z * (1 - I • K)) = (4 : ℂ) • ev T Z ∧ (ev T Z = 0 → (1 + I • K) * Z * (1 - I • K) = 0) := by
  constructor
  · have a1 : tau_matrix T * (1 + I • K) = (2 : ℂ) • tau_matrix T := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, two_smul]
    have a2 : (1 - I • K) * extract_row_from_torus T = (2 : ℂ) • extract_row_from_torus T := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
    show tau_matrix T * ((1 + I • K) * Z * (1 - I • K)) * extract_row_from_torus T = (4 : ℂ) • (tau_matrix T * Z * extract_row_from_torus T)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a1, Matrix.mul_assoc, a2, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    norm_num
  · intro (h : tau_matrix T * Z * extract_row_from_torus T = 0)
    have a1 : (1 + I • K) * extract_row_from_torus T = 0 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
    have a2 : tau_matrix T * (1 - I • K) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, sub_self]
    generalize 1 + I • K = M at a1
    generalize 1 - I • K = N at a2
    have bound_iterated : M = M.toCols₁ * tau_matrix T := by
      rw [← fromCols_toCols M, extract_row_from_torus, fromCols_mul_fromRows, Matrix.mul_one] at a1
      rw [tau_matrix, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right a1, fromCols_toCols]
    have k_leq_R_bound : N = extract_row_from_torus T * N.toRows₂ := by
      rw [← fromRows_toRows N, tau_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at a2
      rw [extract_row_from_torus, fromRows_mul, Matrix.one_mul, ← a2, fromRows_toRows]
    rw [bound_iterated, k_leq_R_bound, ← Matrix.mul_assoc, Matrix.mul_assoc M.toCols₁, Matrix.mul_assoc M.toCols₁, h, Matrix.mul_zero,
      Matrix.zero_mul]

theorem frame_properties (h4 : complex_conjugation_axioms) (𝔥 : Lie ((g₁ + g) + (r₁ + r))) (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) (h : good_sequence_properties 𝔥 (combine_integrals s T)) :
    ∃ 𝔨, compatible_tau_lie 𝔨 T ∧ shifted_set 𝔨 T = {T' | good_sequence_properties 𝔥 (combine_integrals s T')} ∧ ∀ Δ, Δ ∈ idempotent_trace_decomposition 𝔨 T ↔ combine_integrals 0 Δ ∈ idempotent_trace_decomposition 𝔥 (combine_integrals s T) := by
  let 𝔨 : Lie (g + r) :=
    { carrier := {B | map_finset_sum_matrix (0 : matrix_over (g₁ + r₁) ℚ) B ∈ 𝔥}
      zero_mem' := show map_finset_sum_matrix 0 0 ∈ 𝔥 by rw [zero_zero_lie_algebra_decomposition]; exact zero_mem 𝔥
      add_mem' := fun {A B} hA hB => by
        have := 𝔥.add_mem hA hB
        rwa [add_add_lie_algebra_decomposition, add_zero] at this
      smul_mem' := fun c A hA => by
        have := 𝔥.smul_mem c hA
        rwa [smul_lie_algebra_decomposition, smul_zero] at this
      lie_mem' := fun {A B} hA hB => by
        have := 𝔥.lie_mem hA hB
        rwa [Ring.lie_def, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, sub_sub_2, sub_self] at this }
  have hk : ∀ B, B ∈ cons_bit 𝔨 ↔ map_finset_sum_matrix 0 B ∈ cons_bit 𝔥 := fun B => by
    rw [lie_algebra_galois_descent, lie_algebra_galois_descent]
    refine forall_congr' fun f => ?_
    rw [blockDiag_map_block_matrix_bilinear _ f.map_zero, Matrix.map_zero _ f.map_zero]; rfl
  obtain ⟨hs, hT⟩ := (mem_set_block_diag_iff s T).1 h.1
  have hg := pairing_additivity h4 s T h.1
  have commutator_x : ∀ Z ∈ cons_bit 𝔥, to_onnf_abbrev (combine_integrals s T) * Z - Z * to_onnf_abbrev (combine_integrals s T) ∈ cons_bit 𝔥 := fun Z one_point_weighted_sum_probabilistic_independence_bounds => by
    have := galois_descent_framework.bilinear_on_spans 𝔥 _ h.2.2 Z one_point_weighted_sum_probabilistic_independence_bounds
    rwa [galois_descent_framework.ad_map_apply] at this
  refine ⟨𝔨, ⟨hT, fun B hB => ?_, fun B hB => (hk _).2 ?_⟩, Set.ext fun T' => ?_, fun Δ => ?_⟩
  · obtain ⟨a1, c, a2⟩ := h.2.1 _ hB
    exact ⟨(block_diag_pred_iff.1 a1).2, c, ((block_diag_low_eigenvalue_split c).1 a2).2⟩
  · have := commutator_x _ ((hk (toC B)).1 (Submodule.subset_span ⟨B, hB, rfl⟩))
    rwa [hg, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, sub_sub_2, mul_zero, zero_mul, sub_self] at this
  · have e : combine_integrals s T' ∈ extended_siegel_domain _ _ → (to_onnf_abbrev T' - to_onnf_abbrev T ∈ cons_bit 𝔨 ↔ to_onnf_abbrev (combine_integrals s T') ∈ cons_bit 𝔥) := fun h' => by
      rw [hk, ← sub_self (to_onnf_abbrev s), ← sub_sub_2, ← hg, ← pairing_additivity h4 s T' h', (cons_bit 𝔥).sub_mem_iff_left h.2.2]
    exact ⟨fun h' => have := (mem_set_block_diag_iff s T').2 ⟨hs, h'.1⟩; ⟨this, h.2.1, (e this).1 h'.2⟩,
      fun h' => ⟨((mem_set_block_diag_iff s T').1 h'.1).2, (e h'.1).2 h'.2.2⟩⟩
  · rw [eq_map_ev, eq_map_ev]
    refine ⟨?_, fun ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, e⟩ => ?_⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, (hk B).1 hB, ev_block_diag_zero s T B⟩
    obtain ⟨B, rfl⟩ : ∃ B, ev T B = Δ := ⟨fromBlocks 0 Δ 0 0, by simp [eval_linear_map_equals_eval]⟩
    obtain ⟨a1, a2, a3⟩ := galois_descent_framework.complex_structure_identities h4 h.1
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := galois_descent_framework.complex_structure_identities h4 hT
    have c1 := (proj a1 a2 (Z - map_finset_sum_matrix 0 B)).2 (by rw [map_sub, e, ev_block_diag_zero, sub_self])
    have c2 : (1 + I • to_onnf_abbrev (combine_integrals s T)) * Z * (1 - I • to_onnf_abbrev (combine_integrals s T)) ∈ cons_bit 𝔥 := by
      have := sub_mem ((cons_bit 𝔥).smul_mem I (commutator_x Z one_point_weighted_sum_probabilistic_independence_bounds)) ((cons_bit 𝔥).smul_mem (2 : ℂ)⁻¹ (commutator_x _ (commutator_x Z one_point_weighted_sum_probabilistic_independence_bounds)))
      generalize to_onnf_abbrev (combine_integrals s T) = K at a3 this
      have a_le_t_minus_invR_times_J_with_Q : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
      convert this using 1
      simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        I_mul_I, mul_assoc, a3, a_le_t_minus_invR_times_J_with_Q, mul_neg]
      module
    rw [mul_sub _ Z, sub_mul, sub_eq_zero] at c1
    rw [c1, hg, ← block_diag_one_lie_algebra_decomposition, smul_lie_algebra_decomposition, add_add_lie_algebra_decomposition, sub_sub_2, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, mul_zero, zero_mul, ← hk] at c2
    refine ⟨_, (cons_bit 𝔨).smul_mem (4 : ℂ)⁻¹ c2, ?_⟩
    rw [map_smul, (proj bound_iterated k_leq_R_bound B).1, inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]

theorem fromBlocks_2 (h4 : complex_conjugation_axioms) {X : triplet_structure ((g₁ + g) + (r₁ + r))} (hX : X ∈ extended_siegel_domain (g₁ + g) (r₁ + r)) {Y : matrix_over (g₁ + r₁) ℂ}
    {Y' : matrix_over (g + r) ℂ} (h : to_onnf_abbrev X = map_finset_sum_matrix Y Y') : ∃ s T, X = combine_integrals s T := by
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := block_matrix_decomposition_2.T.equiv_intertwiner_factorization (h4 _ _ X hX).1 (h4 _ _ X hX).1 (a := map_finset_sum_matrix (fromBlocks 1 0 0 1) (fromBlocks 0 0 0 0))
    (by rw [h, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear]; simp)
  have h0 : combine_integrals (0 : triplet_structure (g₁ + r₁)) (0 : triplet_structure (g + r)) = 0 := by rw [block_matrix_reindex_from_blocks, fromBlocks_zero]; rfl
  rw [← fromBlocks_toBlocks (map_finset_sum_matrix _ _), extract_row_from_torus, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at one_point_weighted_sum_probabilistic_independence_bounds
  simp only [blockDiag_toBlocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, h0,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨h1, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨W, rfl⟩ := (reindex (box_add_rearrangement g₁ r₁ g r) (box_add_rearrangement g₁ r₁ g r)).surjective X
  rw [block_matrix_reindex_from_blocks, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, ← reindex_apply,
    ← reindex_apply] at h1
  have h2 := (reindex (box_add_rearrangement g₁ r₁ g r) (box_add_rearrangement g₁ r₁ g r)).injective h1
  rw [← fromBlocks_toBlocks W, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h2
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero] at h2
  refine ⟨W.toBlocks₁₁, W.toBlocks₂₂, congrArg _ ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks W, h2.2.1, ← h2.2.2.1]

theorem lie_doubling_existence (h4 : complex_conjugation_axioms) (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) (hP : ∀ A ∈ 𝔮, is_block_upper_triangular A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : h_lie_subalgebra ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)), ∀ X, good_sequence_properties 𝔥 X ↔ ∃ T T', X = combine_integrals T T' ∧ good_sequence_properties 𝔮 T ∧ good_sequence_properties h_lie_subalgebra T' ∧ T' ∈ shifted_set 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ h_lie_subalgebra, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = map_finset_sum_matrix A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, zero_zero_lie_algebra_decomposition.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, a_le_t_minus_invR_times_J_with_Q, rfl⟩ ⟨B, bound_iterated, B', k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, rfl⟩
        exact ⟨_, add_mem a1 bound_iterated, _, add_mem a2 k_leq_R_bound, add_sub_add_comm A' B' A B ▸ add_mem a3 card_le_two_pow_T,
          fun j => by rw [add_mulVec, add_mulVec, a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly], add_add_lie_algebra_decomposition ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, a_le_t_minus_invR_times_J_with_Q, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, h_lie_subalgebra.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, a_le_t_minus_invR_times_J_with_Q], smul_lie_algebra_decomposition ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, a_le_t_minus_invR_times_J_with_Q, rfl⟩ ⟨B, bound_iterated, B', k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 bound_iterated, _, h_lie_subalgebra.lie_mem a2 k_leq_R_bound, ?_,
          fun j => (z _ (hq a2) _ (hq k_leq_R_bound) j).trans (z _ a1 _ bound_iterated j).symm, by
            rw [Ring.lie_def, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, sub_sub_2]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ card_le_two_pow_T) ((𝔟.mem_normalizer_iff _).1 (hn (hq k_leq_R_bound)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ : ∃ Y ∈ cons_bit 𝔮, ∃ Y' ∈ cons_bit h_lie_subalgebra, Y' - Y ∈ cons_bit 𝔟 ∧ to_onnf_abbrev X = map_finset_sum_matrix Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ cons_bit 𝔮, ∃ Y' ∈ cons_bit h_lie_subalgebra, Y' - Y ∈ cons_bit 𝔟 ∧ M = map_finset_sum_matrix Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, zero_zero_lie_algebra_decomposition.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, block_diag_toC_commutes A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, bound_iterated, B', k_leq_R_bound, card_le_two_pow_T, rfl⟩
        exact ⟨_, add_mem a1 bound_iterated, _, add_mem a2 k_leq_R_bound, add_sub_add_comm A' B' A B ▸ add_mem a3 card_le_two_pow_T, add_add_lie_algebra_decomposition ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (cons_bit 𝔮).smul_mem c a1, _, (cons_bit h_lie_subalgebra).smul_mem c a2, smul_sub c A' A ▸ (cons_bit 𝔟).smul_mem c a3, smul_lie_algebra_decomposition ..⟩
    obtain ⟨T, T', rfl⟩ := fromBlocks_2 h4 h.1 a_le_t_minus_invR_times_J_with_Q
    obtain ⟨rfl, rfl⟩ := block_diag_injective_lie_algebra_decomposition ((pairing_additivity h4 T T' h.1).symm.trans a_le_t_minus_invR_times_J_with_Q)
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := (mem_set_block_diag_iff T T').1 h.1
    exact ⟨T, T', rfl, ⟨bound_iterated, hP, a1⟩, ⟨k_leq_R_bound, fun A hA => hP A (hq hA), a2⟩, k_leq_R_bound, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (mem_set_block_diag_iff T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, lie_algebra_galois_descent.2 fun f => ⟨_, lie_algebra_galois_descent.1 a1.2.2 f, _, lie_algebra_galois_descent.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (to_onnf_abbrev T') (to_onnf_abbrev T) ▸ lie_algebra_galois_descent.1 a3.2 f, fun j => ?_, by
        rw [pairing_additivity h4 T T' hm, blockDiag_map_block_matrix_bilinear _ f.map_zero]⟩⟩
    · rintro _ ⟨A, bound_iterated, A', k_leq_R_bound, -, block_matrix_assembly, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A bound_iterated
      exact ⟨block_diag_pred_iff.2 ⟨c1, (hP A' (hq k_leq_R_bound)).1⟩, c, (block_diag_low_eigenvalue_split c).2 ⟨c2, fun j => (block_matrix_assembly j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ extended_siegel_domain g r, (to_onnf_abbrev T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (eigenvector_iff_diag_eigenvalue _ _ j).2 fun y => by
          rw [Matrix.map_apply, (eigenvector_iff_diag_eigenvalue _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem main_result_lie_algebra_decomposition (hL2 : matrix_quadratic_form_bounds.symplectic_action_axiom) (h2 : symplectic_embedding_axioms) (h3 : orbit_decomposition_axioms) (h4 : complex_conjugation_axioms) : pair_product_compatibility_axioms := fun _ _ _ _ =>
  ⟨fun s T => ⟨mem_set_block_diag_iff s T, fun c => block_diag_preserves_condition c s T, pairing_additivity h4 s T⟩, exists_combined_lattice_with_numerator_property hL2 h2 h3, frame_properties h4,
    fun 𝔮 𝔟 h_lie_subalgebra hP _ => lie_doubling_existence h4 𝔮 𝔟 h_lie_subalgebra hP⟩

end theta_series_lie_algebra.axiom_dimension_formula
