import Proofs.matrix_diagonalization

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.zmod_two
open Matrix Polynomial Module

variable {ι k K F : Type} [Fintype ι] [DecidableEq ι] [Field k] [Field K] [Field F] [Algebra F K] {c : ι → Matrix ι ι ℤ}
  {U : Submodule F (ι → F)}
theorem commutant_map_algebraMap {ω : Matrix ι ι F} (a : ∀ x, ω * D_action_on_c_via_phi c F x = D_action_on_c_via_phi c F x * ω) (x) :
    ω.map (algebraMap F K) * D_action_on_c_via_phi c K x = D_action_on_c_via_phi c K x * ω.map (algebraMap F K) :=
  ex_plus_one_le_2n_plus_51 (K := F) (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft K (ω.map _) ∘ₗ matrix_linear_combination_map c K) (LinearMap.mulRight K (ω.map _) ∘ₗ matrix_linear_combination_map c K))
    (fun x _ => show _ * D_action_on_c_via_phi c K _ = D_action_on_c_via_phi c K _ * _ by
      simpa only [Matrix.map_mul, map_ad_map] using congrArg (Matrix.map · (algebraMap F K)) (a x)) (mem_ex_iff_linear_map_composition.2 fun _ => trivial)
theorem commutant_closure_map_preserved (h : ⊤ ≤ span_of_matrix_actions {ω | ∀ x, ω * D_action_on_c_via_phi c F x = D_action_on_c_via_phi c F x * ω} U) : ⊤ ≤ span_of_matrix_actions {ω | ∀ x, ω * D_action_on_c_via_phi c K x = D_action_on_c_via_phi c K x * ω} (ex K U) := by
  refine fun v _ => ex_plus_one_le_2n_plus_51 (K := F) (U := ⊤) (fun x a => ?_) (mem_ex_iff_linear_map_composition.2 fun _ => trivial)
  exact span_of_matrix_actions_le (W := ((span_of_matrix_actions {ω | ∀ x, ω * D_action_on_c_via_phi c K x = D_action_on_c_via_phi c K x * ω} (ex K U)).restrictScalars F).comap ((Algebra.linearMap F K).compLeft ι))
    (fun ω a x b => Submodule.subset_span ⟨_, commutant_map_algebraMap a, _, extend_scalars_mem b, map_matrix_mul_vec_commute _ ω x⟩) (h a)
theorem auxiliary_data_exists {A : Matrix ι ι K} (h : ∀ x ∈ U, A *ᵥ (algebraMap F K ∘ x) ∈ ex K U) : ∀ x ∈ ex K U, A *ᵥ x ∈ ex K U :=
  ex_plus_one_le_2n_plus_51 (W := (ex K U).comap A.mulVecLin) h
theorem alternating_bilinear_trace_nondegenerate.tower_one_lower_bound (h : alternating_bilinear_trace_nondegenerate c) [CharZero k] [CharZero K] [Algebra K k] [IsAlgClosed k] [IsGalois K k]
    (sp : ⊤ ≤ span_of_matrix_actions {ω | ∀ x, ω * D_action_on_c_via_phi c F x = D_action_on_c_via_phi c F x * ω} U) (sub : ∀ x ∈ U, ∀ y ∈ U, D_action_on_c_via_phi c F x *ᵥ y ∈ U) {ω : Matrix ι ι F}
    (cm : ∀ x, ω * D_action_on_c_via_phi c F x = D_action_on_c_via_phi c F x * ω) {m : F[X]} (m1 : m.Separable) (double_poly_map : aeval ω m = 0)
    (M_of : ∀ (μ : k) (v : ι → k), v ≠ 0 → (ω.map (algebraMap F K)).map (algebraMap K k) *ᵥ v = μ • v → ∀ f : K[X], f.Monic →
      f.natDegree ≤ finrank F U → ∀ α, aeval α f = 0 → ∃ p : K[X], aeval μ p = α)
    (a : ι → K) (s : (minpoly K (D_action_on_c_via_phi c K a)).Separable) (st : ∀ x ∈ U, D_action_on_c_via_phi c K a *ᵥ (algebraMap F K ∘ x) ∈ ex K U) :
    ∃ y y', (∃ s : Finset ℤ, aeval (D_action_on_c_via_phi c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧
      (∃ s : Finset ℤ, aeval (D_action_on_c_via_phi c K y') (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ D_action_on_c_via_phi c K y *ᵥ a = 0 ∧
      (∀ b b', D_action_on_c_via_phi c K y *ᵥ b = 0 → D_action_on_c_via_phi c K y *ᵥ b' = 0 → D_action_on_c_via_phi c K b *ᵥ b' = 0) ∧ ∀ b, D_action_on_c_via_phi c K a *ᵥ b = 0 ↔ D_action_on_c_via_phi c K y' *ᵥ b = 0 := by
  have q := fun a (st : ∀ x ∈ ex K U, D_action_on_c_via_phi c K a *ᵥ x ∈ ex K U) (s : bounded_sum_inductive ((D_action_on_c_via_phi c K a).map (algebraMap K k))) =>
    (dual_annihilator_of_submodule (commutant_closure_map_preserved sp) (fun _ c => c a) st).elim fun f hf => h.exists_integer_valued_element_sharing_kernel (commutant_map_algebraMap cm)
      (separable_poly_implies_diagonalizable ((m1.map (f := algebraMap F K)).map (f := algebraMap K k)) (by
        rw [← aeval_map_ring_homomorphism, ← aeval_map_ring_homomorphism, double_poly_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)])) s hf.2.2
      fun μ α v v0 e => M_of μ v v0 e f hf.1 (hf.2.1.trans_le (extended_rank_bound U)) α
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ := h.exists_orthogonal_nilpotent_element (k := k) (commutant_closure_map_preserved sp) (fun _ => id) (fun x p => auxiliary_data_exists fun y r => by
    rw [h.alt]
    exact neg_mem (auxiliary_data_exists (fun x p => by rw [← map_ad_map, ← map_matrix_mul_vec_commute]; exact extend_scalars_mem (sub y r x p)) x p)) (separable_minpoly_implies_semisimple (RingHom.id _) s) (auxiliary_data_exists st)
  obtain ⟨y, h1, h2⟩ := q x x1 n0_times_c0_cubed_bound
  obtain ⟨y', h3, h4⟩ := q a (auxiliary_data_exists st) (separable_minpoly_implies_semisimple _ s)
  exact ⟨y, y', h1, h3, (h2 a).1 c0_prime_bound, fun b b' c c' => delta_le_v0_times_two_pow_T b b' ((h2 b).2 c) ((h2 b').2 c'), h4⟩

end almost_complex_lattice_automorphic.zmod_two
