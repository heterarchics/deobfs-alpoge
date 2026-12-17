import Proofs.parameter_relation_monotone
import Proofs.lie_algebra_bilinear_form
import Proofs.complex_exp_properties

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.axiom_dimension_formula
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.LT.block_matrix_bilinear
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem lie_algebra_decomposition_existence (h4 : complex_conjugation_axioms) (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) (hP : ∀ A ∈ 𝔮, is_block_upper_triangular A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : h_lie_subalgebra ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)),
      (∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ h_lie_subalgebra, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = map_finset_sum_matrix A A') ∧
      ∀ X, good_sequence_properties 𝔥 X ↔ ∃ T T', X = combine_integrals T T' ∧ good_sequence_properties 𝔮 T ∧ good_sequence_properties h_lie_subalgebra T' ∧ T' ∈ shifted_set 𝔟 T := by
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
  refine ⟨𝔥, fun _ => Iff.rfl, fun X => ⟨fun h => ?_, ?_⟩⟩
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

theorem linear_functional_span_membership {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {U : Submodule ℚ V} (φ : V →ₗ[ℚ] ℚ) {B₀ B : V}
    (h0 : φ B₀ ≠ 0) (h : ∀ A ∈ S, φ B₀ • A - φ A • B₀ ∈ U) (hB : B ∈ Submodule.span ℚ S) (e : φ B = 0) : B ∈ U := by
  have : φ B₀ • B - φ B • B₀ ∈ U := by
    clear e
    induction hB using Submodule.span_induction with
    | mem A a => exact h A a
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, smul_add, add_smul, add_sub_add_comm]; exact add_mem a b
    | smul t _ _ a => rw [map_smul, smul_comm, smul_assoc, ← smul_sub]; exact U.smul_mem t a
  rwa [e, zero_smul, sub_zero, U.smul_mem_iff h0] at this

def bounded_conjugation_condition_lie_algebra_decomposition (γ : multiplicative_submultiplicative G) (N : ℕ) (A : matrix_over G ℚ) : Prop :=
  ∃ B : matrix_over G ℤ, (∀ i j, |B i j| ≤ N) ∧ omega_is_good B = omega_is_good γ.1 * A * omega_is_good γ⁻¹.1
theorem mul_inv_cancel_2 (γ : multiplicative_submultiplicative G) : omega_is_good γ⁻¹.1 * omega_is_good γ.1 = 1 := by
  rw [← theta_series_lie_algebra.int_to_rat_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem inverse_matrix_right_mul (γ : multiplicative_submultiplicative G) : omega_is_good γ.1 * omega_is_good γ⁻¹.1 = 1 := by
  rw [← theta_series_lie_algebra.int_to_rat_mul, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem bounded_span_generates_lie {γ : multiplicative_submultiplicative G} {𝔩 coset_elem : Lie G} {N : ℕ} (c : compatible_data (omega_is_good γ.1) 𝔩 coset_elem) (h : bounded_rational_submodule coset_elem.toSubmodule N) (A : matrix_over G ℚ)
    (a : A ∈ 𝔩) : A ∈ Submodule.span ℚ {A ∈ 𝔩 | bounded_conjugation_condition_lie_algebra_decomposition γ N A} := by
  have e : ∀ X, omega_is_good γ.1 * (omega_is_good γ⁻¹.1 * X * omega_is_good γ.1) * omega_is_good γ⁻¹.1 = X := fun X => by
    rw [mul_assoc, mul_assoc, inverse_matrix_right_mul, mul_one, ← mul_assoc, inverse_matrix_right_mul, one_mul]
  have k : ∀ X ∈ Submodule.span ℚ
      {A ∈ coset_elem.toSubmodule | ∃ B : matrix_over G ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A},
      omega_is_good γ⁻¹.1 * X * omega_is_good γ.1 ∈ Submodule.span ℚ {A ∈ 𝔩 | bounded_conjugation_condition_lie_algebra_decomposition γ N A} := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem X x =>
      obtain ⟨x, B, bound_iterated, k_leq_R_bound⟩ := x
      exact Submodule.subset_span ⟨(c _).2 (by rw [← theta_series_lie_algebra.norm_inv_unit, e]; exact x), B, bound_iterated, k_leq_R_bound.trans (e X).symm⟩
    | zero => rw [mul_zero, zero_mul]; exact zero_mem _
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | smul t _ _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ t a
  have := k _ (h ((c A).1 a))
  rwa [← theta_series_lie_algebra.norm_inv_unit, mul_assoc, mul_assoc, mul_inv_cancel_2, mul_one, ← mul_assoc, mul_inv_cancel_2, one_mul] at this

theorem lie_decomposition_bounded_property (l : symplectic_orbit_axioms_bundle) {𝔮 𝔟 h_lie_subalgebra : Lie (g + r)} {𝔥 : Lie ((g + g) + (r + r))} {γ : multiplicative_submultiplicative (g + r)} (hγ : fixes_low_vectors γ)
    (hP : ∀ A ∈ 𝔮, is_block_upper_triangular A) (hb : 𝔟 ≤ 𝔮) (hq : h_lie_subalgebra ≤ 𝔮)
    (h_intro_96 : ∀ X, X ∈ 𝔥 ↔ ∃ A ∈ 𝔮, ∃ A' ∈ h_lie_subalgebra, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ X = map_finset_sum_matrix A A')
    {R N : ℕ} (h1 : R ≤ N) (h2 : R * R + R * R ≤ N) (block_extract_lower_right : ∀ A ∈ 𝔟, A ∈ Submodule.span ℚ {A ∈ 𝔟 | bounded_conjugation_condition_lie_algebra_decomposition γ R A})
    (sq : ∀ A ∈ h_lie_subalgebra, A ∈ Submodule.span ℚ {A ∈ h_lie_subalgebra | bounded_conjugation_condition_lie_algebra_decomposition γ R A}) : spectral_gap_data 𝔥 N := by
  obtain ⟨δ, hδ, e1, -⟩ := (l.pair_product_compat g r g r).2.1 γ γ hγ hγ
  have hα := ((l.symplectic_embedding_axioms_2 g r).2.2.1 γ hγ).1.2
  have hβ := ((l.symplectic_embedding_axioms_2 g r).2.2.1 _ (theta_series_lie_algebra.units_inv l hγ)).1.2
  have e2 : omega_is_good δ.1 = map_finset_sum_matrix (omega_is_good γ.1) (omega_is_good γ.1) := by rw [e1]; exact blockDiag_map_block_matrix_bilinear _ Int.cast_zero _ _
  have g_inverse_lipschitz : omega_is_good δ⁻¹.1 = map_finset_sum_matrix (omega_is_good γ⁻¹.1) (omega_is_good γ⁻¹.1) := by
    rw [theta_series_lie_algebra.norm_inv_unit δ, e2]; exact Matrix.inv_eq_left_inv (by rw [blockDiag_mul_block_matrix_bilinear, mul_inv_cancel_2, block_diag_one_lie_algebra_decomposition])
  have gen : ∀ A A', bounded_conjugation_condition_lie_algebra_decomposition γ N A → bounded_conjugation_condition_lie_algebra_decomposition γ N A' → bounded_conjugation_condition_lie_algebra_decomposition δ N (map_finset_sum_matrix A A') := by
    rintro A A' ⟨B, bound_iterated, k_leq_R_bound⟩ ⟨B', card_le_two_pow_T, block_matrix_assembly⟩
    refine ⟨map_finset_sum_matrix B B', fun x y => ?_, by
      rw [e2, g_inverse_lipschitz, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, ← k_leq_R_bound, ← block_matrix_assembly]; exact blockDiag_map_block_matrix_bilinear _ Int.cast_zero _ _⟩
    obtain ⟨u, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g r g r).surjective x
    obtain ⟨v, rfl⟩ := (sum_sum_comm_equiv_block_matrix_bilinear_3 g r g r).surjective y
    rw [blockDiag_apply_eq_fromBlocks]
    rcases u with u | u <;> rcases v with v | v
    exacts [bound_iterated u v, by simp, by simp, card_le_two_pow_T u v]
  have up : ∀ A, bounded_conjugation_condition_lie_algebra_decomposition γ R A → bounded_conjugation_condition_lie_algebra_decomposition γ N A := fun A ⟨B, bound_iterated, k_leq_R_bound⟩ => ⟨B, fun i j => (bound_iterated i j).trans (by exact_mod_cast h1), k_leq_R_bound⟩
  let U := Submodule.span ℚ {X ∈ 𝔥 | bounded_conjugation_condition_lie_algebra_decomposition δ N X}
  let d1 : matrix_over (g + r) ℚ →ₗ[ℚ] matrix_over ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => map_finset_sum_matrix A A, fun _ _ => (add_add_lie_algebra_decomposition ..).symm⟩, fun _ _ => (smul_lie_algebra_decomposition ..).symm⟩
  let d2 : matrix_over (g + r) ℚ →ₗ[ℚ] matrix_over ((g + g) + (r + r)) ℚ :=
    ⟨⟨fun A => map_finset_sum_matrix A 0, fun _ _ => by rw [add_add_lie_algebra_decomposition, add_zero]⟩, fun _ _ => by simp only [RingHom.id_apply, smul_lie_algebra_decomposition, smul_zero]⟩
  have matrix_right_inverse : ∀ A ∈ h_lie_subalgebra, A ∈ U.comap d1 := fun A a => (Submodule.span_le (p := U.comap d1)).2 (fun B b =>
    show map_finset_sum_matrix B B ∈ U from Submodule.subset_span ⟨(h_intro_96 _).2 ⟨B, hq b.1, B, b.1, by rw [sub_self]; exact zero_mem _,
      fun _ => rfl, rfl⟩, gen _ _ (up _ b.2) (up _ b.2)⟩) (sq A a)
  have kappa_injective : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → bounded_conjugation_condition_lie_algebra_decomposition γ N A → A ∈ U.comap d2 := fun A a z s =>
    show map_finset_sum_matrix A 0 ∈ U from Submodule.subset_span ⟨(h_intro_96 _).2 ⟨A, hb a, 0, zero_mem _, sub_mem (zero_mem _) a,
      fun j => by rw [z, zero_mulVec], rfl⟩, gen _ _ s ⟨0, by simp, by simp [omega_is_good]⟩⟩
  have matrix_left_inverse : ∀ A ∈ 𝔟, (∀ j, A *ᵥ low ℚ g j = 0) → A ∈ U.comap d2 := fun A a z => by
    by_cases H : ∃ B ∈ 𝔟, bounded_conjugation_condition_lie_algebra_decomposition γ R B ∧ ∃ j, B *ᵥ low ℚ g j ≠ 0
    swap
    · exact (Submodule.span_le (p := U.comap d2)).2
        (fun B b => kappa_injective B b.1 (fun j => by_contra fun n => H ⟨B, b.1, b.2, j, n⟩) (up _ b.2)) (block_extract_lower_right A a)
    obtain ⟨B₀, index_three, ⟨C₀, c1, c2⟩, j, n0⟩ := H
    let k : fin_g_coproduct (g + r) := .inl (Fin.natAdd g j)
    let φ : matrix_over (g + r) ℚ →ₗ[ℚ] ℚ := ⟨⟨fun A => (omega_is_good γ.1 * A * omega_is_good γ⁻¹.1) k k, fun _ _ => by rw [mul_add, add_mul]; rfl⟩,
      fun _ _ => by simp only [mul_smul_comm, smul_mul_assoc]; rfl⟩
    have hφ : ∀ A c, A *ᵥ low ℚ g j = c • low ℚ g j → φ A = c := fun A c h =>
      ((eigenvector_iff_diag_eigenvalue (omega_is_good γ.1 * A * omega_is_good γ⁻¹.1) c j).1
        (by rw [← mulVec_mulVec, ← mulVec_mulVec, hβ, h, mulVec_smul, hα]) k).trans (if_pos rfl)
    have hφ' : ∀ A ∈ 𝔟, ∀ i, A *ᵥ low ℚ g i = φ A • low ℚ g i := fun A a i => by
      obtain ⟨-, c, h⟩ := hP A (hb a)
      rw [hφ A c (h j), h]
    have t : ∀ a b : ℤ, |a| ≤ R → |b| ≤ R → |a * b| ≤ R * R := fun a b h h' => by
      rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _)
    refine linear_functional_span_membership φ (B₀ := B₀) (fun e => n0 (by rw [hφ' B₀ index_three, e, zero_smul])) ?_ (block_extract_lower_right A a) (hφ A 0 (by rw [z, zero_smul]))
    rintro B ⟨b, C, abs_le_one_cases, main_result_step_three⟩
    refine kappa_injective _ (sub_mem (𝔟.smul_mem _ b) (𝔟.smul_mem _ index_three))
      (fun i => by rw [sub_mulVec, smul_mulVec, smul_mulVec, hφ' B b, hφ' B₀ index_three, smul_comm, sub_self])
      ⟨of fun x y => C₀ k k * C x y - C k k * C₀ x y, fun x y => (abs_sub _ _).trans
        ((add_le_add (t _ _ (c1 _ _) (abs_le_one_cases _ _)) (t _ _ (abs_le_one_cases _ _) (c1 _ _))).trans (by exact_mod_cast h2)), ?_⟩
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      show φ B₀ = C₀ k k from (congrFun₂ c2 k k).symm, show φ B = C k k from (congrFun₂ main_result_step_three k k).symm, ← c2, ← main_result_step_three]
    ext x y
    simp [omega_is_good]
  refine ⟨δ, hδ, fun X x => ?_⟩
  obtain ⟨A, a, A', a', b, z, rfl⟩ := (h_intro_96 X).1 x
  rw [show map_finset_sum_matrix A A' = map_finset_sum_matrix A' A' - map_finset_sum_matrix (A' - A) 0 by rw [sub_sub_2, sub_sub_cancel, sub_zero]]
  exact U.sub_mem (matrix_right_inverse A' a') (matrix_left_inverse _ b fun j => by rw [sub_mulVec, z, sub_self])

end theta_series_lie_algebra.axiom_dimension_formula

namespace good_triples_height.S
open matrix_quadratic_form_bounds theta_series_lie_algebra Matrix MvPolynomial
open theta_series_lie_algebra.C (frac_ring_poly_relation_is_symmetric)
open approximation_growth_bounds (growth_param_conditions E Le)
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness

theorem rename_preserves_weighted_homogeneity_exponential_bound_arithmetic {σ τ : Type} {w : τ → ℕ} {f : σ → τ} {P : MvPolynomial σ ℤ} {k : ℕ} (h : P.IsWeightedHomogeneous (w ∘ f) k) :
    (rename f P).IsWeightedHomogeneous w k := fun d hd => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← h hu, Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (h := fun i c => c • w i) (fun _ => zero_smul _ _) fun _ _ _ => add_smul ..

theorem matrix_entry_bound_pair (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (gl_int_to_matrix_R : main_prop_statement_good_triples_height) (height_one_spectrum_of_maximal : existence_of_polynomial_representation) : bilinear_ideal_membership_condition := by
  intro g M lv r R amf_construction 𝔮 𝔟 h_lie_subalgebra theta_series_sub γ a sl ha hγ hs
  have hR : growth_param_conditions R := (lv.product_with_multiplier.E 95).mono amf_construction.1
  have b := graded_alg_hom_iterated g r M _ _ (gl_int_to_matrix_R g M (lv.mono (by norm_num) le_rfl)).good
  have b₂ := graded_alg_hom_iterated (g + g) (r + r) M _ _ (gl_int_to_matrix_R (g + g) M (lv.doubling.mono (by norm_num) le_rfl)).good
  obtain ⟨a', hw, ha', -⟩ := sl.ex a ha
  obtain ⟨𝔥, h_decomposition_10, h_intro_96⟩ := theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_decomposition_existence l.complex_conjugation_axioms_2 𝔮 𝔟 h_lie_subalgebra ha.2.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_intro_96 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, trace_zero_sl2_subalgebra⟩ := (bound_iterated g r).2 g r M
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs h_lie_subalgebra (.inr (.inr rfl))
  have n0 : Le 98 R (R * R) := Le.mul (.le_of_le_R le_rfl) (.le_of_le_R le_rfl)
  have shift_two : g + r + (g + r) ≤ E 10 R := approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum hR (Le.add (.le_of_le_R amf_construction.2) (.le_of_le_R amf_construction.2)))
  obtain ⟨μ, hμ, ρ, 𝒢, p1, p2, two_pow_le_ack_three⟩ := height_one_spectrum_of_maximal (g + g) M lv.doubling (r + r) (E 10 R) ⟨approximation_growth_bounds.le_R_implies_le_E 10 amf_construction.1, by omega⟩ 𝔥 _ a₂
    (theta_series_lie_algebra.axiom_dimension_formula.lie_decomposition_bounded_property l hγ ha.2.1 sl.le.1 sl.le.2.2.1 h_decomposition_10 (approximation_growth_bounds.E_geq_R_monotone_lower_bound 10 R) (approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum hR (n0.add n0)))
      (theta_series_lie_algebra.axiom_dimension_formula.bounded_span_generates_lie c1 s1) (theta_series_lie_algebra.axiom_dimension_formula.bounded_span_generates_lie c2 s2))
  clear n0
  rw [approximation_growth_bounds.E_add_cancel] at hμ p1 p2
  have max_bound_bounded_arithmetic_instances_3_2 := fun p p' => ((l.pair_product_compat g r g r).1 p p').1.2
  refine ⟨μ, hμ, ρ, rename (Sum.map id fun k => (π₁ k, π₂ k)) '' 𝒢, ?_, p2, fun p hp p' hp' =>
    Iff.trans (b := combine_integrals p p' ∈ jet_universe_contains_special_set (star_preserves_lie_bracket (g + g) (r + r) M) (theta_series_lie_algebra.shifted_set 𝔥 (combine_integrals a a'))) ?_ ⟨?_, ?_⟩⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨q_bracket_bound, k, pm_identity⟩ := p1 F hF
    refine ⟨fun t x h1 h2 => ?_, k, rename_preserves_weighted_homogeneity_exponential_bound_arithmetic (by rw [Sum.elim_comp_map]; exact pm_identity)⟩
    rw [aeval_rename]
    exact q_bracket_bound _ x h1 fun i => h2 _
  · rw [two_pow_le_ack_three, Set.forall_mem_image, approximation_structure_probabilistic_independence_bounds, Set.mem_sep_iff, funext (hπ p hp p' hp')]
    simp only [aeval_rename, Sum.elim_comp_map]
    exact ⟨fun h => ⟨max_bound_bounded_arithmetic_instances_3_2 p p' ⟨hp, hp'⟩, h⟩, fun h => h.2⟩
  · rintro ⟨δ, hδ, z, hz, e'⟩
    obtain ⟨s, s0, e⟩ := ((b₂.mem δ).1 hδ).2 z hz.1
    rw [← e'] at e
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_intro_96 z).1 (a₂.kernel_membership_iff_stability.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → theta_series_lie_algebra.co M p k * theta_series_lie_algebra.co M p' k' = s * (theta_series_lie_algebra.co M x k * theta_series_lie_algebra.co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := trace_zero_sl2_subalgebra k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (frac_ring_poly_relation_is_symmetric ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', g_inverse_lipschitz⟩ := b.sep p' hp' y a2.1 (frac_ring_poly_relation_is_symmetric ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, g_inverse_lipschitz ▸ a2, e2 ▸ g_inverse_lipschitz ▸ a3⟩
  · rintro ⟨δ, hδ, δ', h_delta_prime_bound, a1, a2, a3⟩
    obtain ⟨s, s0, e⟩ := ((b.mem δ).1 hδ).2 p hp
    obtain ⟨t, t0, e'⟩ := ((b.mem δ').1 h_delta_prime_bound).2 p' hp'
    obtain ⟨ε, hε, e2⟩ := b₂.sep _ (max_bound_bounded_arithmetic_instances_3_2 _ _ ⟨a1.1, a2.1⟩) _ (max_bound_bounded_arithmetic_instances_3_2 p p' ⟨hp, hp'⟩) (frac_ring_poly_relation_is_symmetric ⟨s * t, mul_ne_zero s0 t0,
      funext fun k => by
        rw [Pi.smul_apply, hπ _ a1.1 _ a2.1, hπ p hp p' hp', e, e']
        exact mul_mul_mul_comm _ _ _ _⟩)
    exact ⟨ε, hε, _, a₂.kernel_membership_iff_stability.2 ((h_intro_96 _).2 ⟨_, _, rfl, a1, a2, a3⟩), e2⟩

end good_triples_height.S
