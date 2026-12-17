import Proofs.lie_map_block_matrices
import Proofs.lie_algebra_bilinear_form
import Proofs.stack_matrix_action

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups theta_series_lie_algebra.LT.block_matrix_bilinear augmented_filter_structure
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct anti_commutes_with_J multiplicative_submultiplicative symm_implies)
open theta_series_lie_algebra (map_finset_sum_matrix combine_integrals submatrix_top_left_sum_type is_block_upper_triangular low extended_siegel_domain delta_i)
open theta_series_lie_algebra.axiom_dimension_formula (add_add_lie_algebra_decomposition sub_sub_2 smul_lie_algebra_decomposition block_diag_pred_iff block_diag_low_eigenvalue_split block_diag_injective_lie_algebra_decomposition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem block_diag_det_bool {R : Type} [CommRing R] (A B : matrix_over (g + r) R) : submatrix_top_left_sum_type (map_finset_sum_matrix A B) = embed_to_r_vector g R (submatrix_top_left_sum_type A, submatrix_top_left_sum_type B) := block_matrix_uniqueness fun u v => by
  have fintype_index : ∀ u, Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (theta_series_lie_algebra.g_inverse_lipschitz g g u) = sum_sum_comm_equiv_block_matrix_bilinear_3 g r g r
      (Sum.map (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
    rintro ((a | a) | (a | a)) <;> simp [theta_series_lie_algebra.g_inverse_lipschitz, sumSumComm_inl_inl, sumSumComm_inl_inr, sumSumComm_inr_inl, sumSumComm_inr_inr]
  rw [submatrix_top_left_sum_type, submatrix_apply, fintype_index, fintype_index, blockDiag_apply_eq_fromBlocks]
  rcases u with u | u <;> rcases v with v | v <;> rfl
def linear_map_embedding (R : Type) [CommRing R] : matrix_over (g + r) R →ₗ[R] matrix_over ((g + g) + (r + r)) R :=
  ⟨⟨map_finset_sum_matrix 0, fun A B => by rw [add_add_lie_algebra_decomposition, add_zero]⟩, fun c A => by rw [smul_lie_algebra_decomposition, smul_zero]; rfl⟩
def lie_algebra_homomorphism : matrix_over (g + r) ℚ →ₗ⁅ℚ⁆ matrix_over ((g + g) + (r + r)) ℚ where
  toLinearMap := linear_map_embedding ℚ
  map_lie' {A B} := show map_finset_sum_matrix 0 (A * B - B * A) = map_finset_sum_matrix 0 A * map_finset_sum_matrix 0 B - map_finset_sum_matrix 0 B * map_finset_sum_matrix 0 A by
    rw [blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, sub_sub_2, sub_self]
theorem toC_commutes_with_lie_embedding (A : matrix_over (g + r) ℚ) : theta_series_lie_algebra.toC (lie_algebra_homomorphism A) = map_finset_sum_matrix 0 (theta_series_lie_algebra.toC A) :=
  (theta_series_lie_algebra.axiom_dimension_formula.block_diag_toC_commutes 0 A).trans (congrArg (map_finset_sum_matrix · _) (Matrix.map_zero _ Rat.cast_zero))
theorem centralizer_commutes_with_embedding (𝔩 : matrix_quadratic_form_bounds.Lie (g + r)) : theta_series_lie_algebra.cons_bit (𝔩.map lie_algebra_homomorphism) = (theta_series_lie_algebra.cons_bit 𝔩).map (linear_map_embedding ℂ) := by
  rw [theta_series_lie_algebra.cons_bit, theta_series_lie_algebra.cons_bit, Submodule.map_span, Set.image_image]
  exact congrArg _ ((Set.image_image _ _ _).trans (Set.image_congr' toC_commutes_with_lie_embedding))
theorem map_preserves_bracket_action (𝔩 : matrix_quadratic_form_bounds.Lie (g + r)) (s T : triplet_structure (g + r)) : theta_series_lie_algebra.product_height (𝔩.map lie_algebra_homomorphism) (combine_integrals s T) = theta_series_lie_algebra.product_height 𝔩 T := by
  let β : triplet_structure (g + r) →ₗ[ℂ] triplet_structure ((g + g) + (r + r)) := (reindexLinearEquiv ℂ ℂ (theta_series_lie_algebra.box_add_rearrangement g r g r) (theta_series_lie_algebra.box_add_rearrangement g r g r)).toLinearMap ∘ₗ
    ⟨⟨fun Δ => fromBlocks 0 0 0 Δ, fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
  have : theta_series_lie_algebra.idempotent_trace_decomposition (𝔩.map lie_algebra_homomorphism) (combine_integrals s T) = (theta_series_lie_algebra.idempotent_trace_decomposition 𝔩 T).map β := by
    rw [theta_series_lie_algebra.axiom_dimension_formula.eq_map_ev, theta_series_lie_algebra.axiom_dimension_formula.eq_map_ev, centralizer_commutes_with_embedding, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext (theta_series_lie_algebra.axiom_dimension_formula.ev_block_diag_zero s T))
  exact (congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) this).trans (Submodule.equivMapOfInjective β
    (fun _ _ h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) _).finrank_eq.symm
theorem commutator_in_nilpotent_ideal {A B : matrix_over (g + r) ℚ} (a : is_block_upper_triangular A) (b : is_block_upper_triangular B) :
    anti_commutes_with_J (A * B - B * A) ∧ ∀ j, (A * B - B * A) *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j := ⟨commutator_of_antisymmetric a.1 b.1, fun j => by
  obtain ⟨-, c, a⟩ := a
  obtain ⟨-, d, b⟩ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self, zero_smul]⟩
def nilpotent_lie_subalgebra (g r : ℕ) : matrix_quadratic_form_bounds.Lie (g + r) where
  carrier := {A | anti_commutes_with_J A ∧ ∀ j, A *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j}
  zero_mem' := ⟨(antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure _ ℚ).zero_mem, fun j => by rw [zero_mulVec, zero_smul]⟩
  add_mem' a b := ⟨(antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure _ ℚ).add_mem a.1 b.1, fun j => by rw [add_mulVec, a.2, b.2, zero_smul, add_zero]⟩
  smul_mem' c _ a := ⟨(antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure _ ℚ).smul_mem c a.1, fun j => by rw [smul_mulVec, a.2, zero_smul, smul_zero]⟩
  lie_mem' a b := commutator_in_nilpotent_ideal ⟨a.1, 0, a.2⟩ ⟨b.1, 0, b.2⟩
theorem nilpotent_maps_to_nilpotent {A : matrix_over (g + r) ℚ} (a : A ∈ nilpotent_lie_subalgebra g r) : is_block_upper_triangular (lie_algebra_homomorphism A) :=
  ⟨block_diag_pred_iff.2 ⟨(antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure _ ℚ).zero_mem, a.1⟩, 0, (block_diag_low_eigenvalue_split 0).2 ⟨(nilpotent_lie_subalgebra g r).zero_mem.2, a.2⟩⟩
theorem maps_into_E_X (B : augmented_filter_structure g) {x : B.P r} (m : x.1 ∈ extended_siegel_domain g r) : B.shifted_value x ∈ B.E.X ↔ x.2 ∈ B.D.X :=
  (B.prod_card_bound.2.1 _ _).trans (and_iff_right (B.pi_single_one_degree_bound.2.2.2.2.1.1 m.2))
theorem span_is_principal {B : augmented_filter_structure g} {𝔩 : matrix_quadratic_form_bounds.Lie (g + r)} {a : vec_2 B.E.n ℚ} :
    a ∈ Submodule.span ℚ {a : vec_2 B.E.n ℚ | ∃ A ∈ 𝔩, submatrix_top_left_sum_type A = B.ρ fun i => a (B.e (.inl i))} ↔
      ∃ A ∈ 𝔩, submatrix_top_left_sum_type A = B.ρ fun i => a (B.e (.inl i)) := ⟨fun h => by
  induction h using Submodule.span_induction with
  | mem a h => exact h
  | zero => exact ⟨0, zero_mem _, (map_zero B.ρ).symm⟩
  | add a a' _ _ h h' =>
    obtain ⟨A, u, v⟩ := h
    obtain ⟨A', u', v'⟩ := h'
    exact ⟨A + A', add_mem u u', (congrArg₂ (· + ·) v v').trans (map_add B.ρ _ _).symm⟩
  | smul c a _ h =>
    obtain ⟨A, u, v⟩ := h
    exact ⟨c • A, 𝔩.smul_mem c u, (congrArg (c • ·) v).trans (map_smul B.ρ _ _).symm⟩, fun h => Submodule.subset_span h⟩

variable (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle)
include l
theorem lie_span_of_nilpotent_traceless {A : matrix_over (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : matrix_over (g + r) ℚ | is_block_upper_triangular A ∧ submatrix_top_left_sum_type A = 0} ↔ is_block_upper_triangular A ∧ submatrix_top_left_sum_type A = 0 := by
  obtain ⟨𝔭, h, -⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  have q := (l.seminorm_axioms_2 g r).1 ℚ
  let W : matrix_quadratic_form_bounds.Lie (g + r) :=
    { carrier := {A | is_block_upper_triangular A ∧ submatrix_top_left_sum_type A = 0}
      zero_mem' := ⟨(h _).1 (zero_mem _), rfl⟩
      add_mem' := fun a b => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), (congrArg₂ (· + ·) a.2 b.2).trans (add_zero _)⟩
      smul_mem' := fun c _ a => ⟨(h _).1 (𝔭.smul_mem c ((h _).2 a.1)), (congrArg (c • ·) a.2).trans (smul_zero _)⟩
      lie_mem' := fun {A B} a b => ⟨(h _).1 (𝔭.lie_mem ((h _).2 a.1) ((h _).2 b.1)), by
        obtain ⟨⟨s, c, t⟩, u⟩ := a
        obtain ⟨⟨s', c', t'⟩, -⟩ := b
        obtain ⟨a, v, S, z, -, rfl⟩ := ((l.seminorm_axioms_2 g r).2.1 ℚ A (-c)).1 ⟨s, fun j => by rw [neg_neg, t]⟩
        obtain ⟨a', v', S', z', -, rfl⟩ := ((l.seminorm_axioms_2 g r).2.1 ℚ B (-c')).1 ⟨s', fun j => by rw [neg_neg, t']⟩
        rw [(q _ 0 0 _ 0 _ 0 _ 0).2.2.1] at u
        rw [Ring.lie_def, (q _ _ 0 _ _ _ _ _ _).2.2.2.2 z z', (q _ 0 0 _ 0 _ 0 _ 0).2.2.1, u, mul_zero, zero_mul, sub_self]⟩ }
  exact ⟨fun m => (LieSubalgebra.lieSpan_le (K := W)).2 subset_rfl m, fun m => LieSubalgebra.subset_lieSpan m⟩
theorem element_in_lie_subalgebra_and_normalizer {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : theta_series_lie_algebra.compatible_tau_lie (nilpotent_lie_subalgebra g r) T ∧ ∀ T' ∈ extended_siegel_domain g r, T' ∈ theta_series_lie_algebra.shifted_set (nilpotent_lie_subalgebra g r) T := by
  have a := fun T h => ((l.orbit_stabilizer_axioms_2 g r).2.2 T h).1
  refine ⟨(((l.orbit_stabilizer_axioms_2 g r).2.2 T h).2.2.2.1 (nilpotent_lie_subalgebra g r) fun A a => ⟨a.1, 0, a.2⟩).2 fun A u => (LieSubalgebra.mem_normalizer_iff _ _).2
    fun B b => commutator_in_nilpotent_ideal ((a T h).2.1 A u) ⟨b.1, 0, b.2⟩, fun T' h' => ⟨h', theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.2 fun f => ?_⟩⟩
  have s := fun T h => ((a T h).2.1 _ (theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.1 (a T h).2.2 f)).1
  have e : ∀ T ∈ extended_siegel_domain g r, ∀ j, (theta_series_lie_algebra.to_onnf_abbrev T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT j =>
    (theta_series_lie_algebra.axiom_dimension_formula.eigenvector_iff_diag_eigenvalue _ _ j).2 fun y => by
      rw [Matrix.map_apply, (theta_series_lie_algebra.axiom_dimension_formula.eigenvector_iff_diag_eigenvalue _ _ j).1 ((((l.complex_conjugation_axioms_2 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
  rw [Matrix.map_sub f f.map_sub]
  exact ⟨(antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure _ ℚ).sub_mem (s _ h') (s _ h), fun j => by rw [sub_mulVec, e T h, e T' h', sub_self, zero_smul]⟩
theorem trace_of_projection_formula {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : submatrix_top_left_sum_type (theta_series_lie_algebra.to_onnf_abbrev T) = (matrix_quadratic_form_bounds.cast_to_complex (delta_i T)).map ofReal := by
  rw [(l.complex_conjugation_axioms_2 g r T h).2.2.1]
  exact ((l.seminorm_axioms_2 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1

variable {B B' : augmented_filter_structure g} {B₂ : augmented_filter_structure (g + g)} {E₂ : data_bundle_almost_complex_lattice_automorphic} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ} {b' : Fin B'.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ} {b₂ : Fin B₂.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : lifting_condition_integrality_embedding_bounded e e₂ b b' b₂ Λ)
include h
theorem lifting_condition_integrality_embedding_bounded.shifted_value {x : B.P r} {x' : B'.P r} (m : x.1 ∈ extended_siegel_domain g r) (m' : x'.1 ∈ extended_siegel_domain g r) :
    B₂.shifted_value (r := r + r) (combine_integrals x.1 x'.1, probability_x e x.2 x'.2) = Λ.map (Int.cast : ℤ → ℝ) *ᵥ vec_concat e₂ (B.shifted_value x) (B'.shifted_value x') := by
  have m₂ := (mem_set_block_diag_iff _ _).2 ⟨m, m'⟩
  have c : matrix_quadratic_form_bounds.cast_to_complex (delta_i (combine_integrals x.1 x'.1)) = embed_to_r_vector g ℝ (matrix_quadratic_form_bounds.cast_to_complex (delta_i x.1), matrix_quadratic_form_bounds.cast_to_complex (delta_i x'.1)) := Matrix.map_injective ofReal_injective (by
    dsimp only
    rw [← trace_of_projection_formula l m₂, pairing_additivity l.complex_conjugation_axioms_2 _ _ m₂, block_diag_det_bool, trace_of_projection_formula l m, trace_of_projection_formula l m', preserved_under_complex_map _ ofReal_zero])
  rw [h.m₂.cast_to_complex (delta_i _) m₂.2, h.m.cast_to_complex (delta_i _) m.2, h.m'.cast_to_complex (delta_i _) m'.2, ← Prod.smul_mk, map_smul] at c
  exact (h.iff.2 ⟨smul_right_injective _ two_ne_zero c, rfl⟩).symm
theorem lifting_condition_integrality_embedding_bounded.scalar_multiple_in_eigenspace {y} (m : y ∈ E₂.X) : Λ.map (Int.cast : ℤ → ℝ) *ᵥ y ∈ B₂.E.X := by
  obtain ⟨a, d, a', d', rfl⟩ := surj_onto_image (e₂ := e₂) y
  rw [product_domain_iff h.p₂, product_domain_iff B.prod_card_bound, product_domain_iff B'.prod_card_bound] at m
  obtain ⟨τ, t, rfl⟩ := h.m.bij.2.2 m.1.1
  obtain ⟨τ', t', rfl⟩ := h.m'.bij.2.2 m.2.1
  obtain ⟨u, v, -⟩ := (l.orbit_decomposition_axioms_2 g 0).2.1 τ t 0 0 isSymm_zero
  obtain ⟨u', v', -⟩ := (l.orbit_decomposition_axioms_2 g 0).2.1 τ' t' 0 0 isSymm_zero
  rw [← v, ← v']
  exact h.shifted_value l (x := (_, d)) (x' := (_, d')) u u' ▸ (maps_into_E_X B₂ ((mem_set_block_diag_iff _ _).2 ⟨u, u'⟩)).2 ((h.p.2.1 _ _).2 ⟨m.1.2, m.2.2⟩)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem lifting_condition_integrality_embedding_bounded.den (G : theta_series_lie_algebra.composite_prop_bundle) (x : full_theorem_hypotheses) (submatrix_2 : Ab_condition_def) : ∃ c : ℕ, ∀ U N y, E₂.compatible_tau_lie U y → E₂.valuation_divisibility_property_bounded_integer_matrix_constructions U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.valuation_divisibility_property_bounded_integer_matrix_constructions (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨c, PP, hc, R⟩ := x.red E₂
  obtain ⟨a, ha⟩ := submatrix_2 B₂.E
  choose C1 h1 using fun P : gl_int E₂.n => bounded_approximation_properties.existence_of_bounded_coefficients_bounded_approximation_properties_3 x.existence_of_bounded_coefficients_bounded_approximation_properties_3 P hc
  obtain ⟨A, hA⟩ := (Set.finite_range fun p : _ × _ => (Λ p.1 p.2).natAbs).bddAbove
  obtain ⟨k, hk⟩ := integral_lift_result.polynomial_nat_bounded_by_power ((C E₂.n * (C A * (C (PP.sup C1) * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, q⟩ := R y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank t o).1
  have s := integral_lift_result.mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ N q o' (bounded_lattice_approximation.map_preserves_dependence t d)).1 (by gcongr; exact Finset.le_sup hP)
  obtain ⟨N', nb, bounded_of_succ⟩ := (ha _ (E₂.n * (A * (PP.sup C1 * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (integral_lift_result.lift_equiv s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (bounded_lattice_approximation.embedding_mul_vec _ _).symm, fun i => integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (fun j => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hA ⟨(i, j), rfl⟩) v⟩))).1 _
    (h.prime_bound.top_divides_y0 (fun w => by rw [int_cast_q_to_r_commutes, h.commutator_x]) (h.scalar_multiple_in_eigenspace l o'.1) o')
  obtain ⟨η, i, j⟩ := h.gamma_in_level3_implies_L_property G.f.complexification_tensor_lift G.f.gram_det_bounds x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert bounded_lattice_approximation.map_preserves_dependence i bounded_of_succ using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (int_vec_to_rat γ⁻¹), show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (gl_int_to_matrix_R_inv γ).2, one_mulVec]
theorem lifting_condition_integrality_embedding_bounded.one_2 (ρ' : B'.ρ = threshold_count ℚ b') (ρ₂ : B₂.ρ = threshold_count ℚ b₂) {x : B.P r} (hx : x ∈ B.X r) {k : B'.L r} {x'} (o : compatible_tau_lie k x')
    (z : k.1 ≤ nilpotent_lie_subalgebra g r) : ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (combine_integrals x.1 z.1, probability_x e x.2 z.2)
      compatible_tau_lie k₂ (j x') ∧ shifted_set k₂ (j x') = j '' shifted_set k x' ∧ product_height k₂ (j x') = product_height k x' := by
  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin B₂.E.n) (Fin B'.E.n) ℤ, ∀ (R : Type) [CommRing R] w,
      β.map (Int.cast : ℤ → R) *ᵥ w = Λ.map Int.cast *ᵥ vec_concat e₂ 0 w := ⟨Λ.submatrix id (e₂ ∘ .inr), fun R _ w => funext fun i => by
    simp [mulVec, dotProduct, ← e₂.sum_comp, sum_elim_inl_inr]⟩
  have prime_bound : lie_algebra_map_structure B'.E B₂.E (β.map Int.cast) := ⟨fun v w q => by
    rw [int_cast_q_to_r_commutes, mulVecLin_apply, mulVecLin_apply, hβ, hβ] at q
    exact ((sum_embedding_injective _ _ _ _).1 (h.inj q)).2, fun v w => by rw [hβ, hβ, hβ, ← h.commutator_x, product_adjoint_mul_compat h.p₂, mulVec_zero]⟩
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ z : B'.P r, z.1 ∈ extended_siegel_domain g r → B'.shifted_value z ∈ B'.E.X → B₂.shifted_value (r := r + r) (combine_integrals x.1 z.1, probability_x e x.2 z.2) ∈ B₂.E.X := fun z u v =>
    (maps_into_E_X B₂ ((mem_set_block_diag_iff _ _).2 ⟨hx.1, u⟩)).2 ((h.p.2.1 _ _).2 ⟨hx.2, (maps_into_E_X B' u).1 v⟩)
  have nat_literal_bound : ∀ w, ad B₂.E.L ℝ (B₂.shifted_value (r := r + r) (combine_integrals x.1 x'.1, probability_x e x.2 x'.2)) *ᵥ (map_to_real_x (β.map Int.cast) *ᵥ w) =
      map_to_real_x (β.map Int.cast) *ᵥ (ad B'.E.L ℝ (B'.shifted_value x') *ᵥ w) := fun w => by
    rw [int_cast_q_to_r_commutes, hβ, hβ, h.shifted_value l hx.1 o.1.1, ← h.commutator_x, product_adjoint_mul_compat h.p₂, mulVec_zero]
  have m₂ := (mem_set_block_diag_iff _ _).2 ⟨hx.1, o.1.1⟩
  have gb := @pairing_additivity g r g r l.complex_conjugation_axioms_2
  refine ⟨(k.1.map lie_algebra_homomorphism, k.2.map (β.map Int.cast).mulVecLin), ⟨⟨m₂, ?_, ?_⟩, prime_bound.top_divides_y0 nat_literal_bound (max_bound_bounded_arithmetic_instances_3_2 _ o.1.1 o.2.1) o.2⟩,
    Set.Subset.antisymm ?_ ?_, congrArg₂ (· + ·) ((congrArg (theta_series_lie_algebra.product_height · _) (le_antisymm ?_ ?_)).trans (map_preserves_bracket_action _ _ _))
      ((congrArg (B₂.E.product_height · _) (le_antisymm ?_ ?_)).trans (prime_bound.product_height nat_literal_bound (max_bound_bounded_arithmetic_instances_3_2 _ o.1.1 o.2.1)))⟩
  · rintro _ ⟨A, a, rfl⟩
    exact nilpotent_maps_to_nilpotent (z a)
  · rintro _ ⟨A, a, rfl⟩
    refine (centralizer_commutes_with_embedding _).ge ⟨_, o.1.2.2 A a, show map_finset_sum_matrix 0 _ = theta_series_lie_algebra.to_onnf_abbrev (combine_integrals _ _) * theta_series_lie_algebra.toC (lie_algebra_homomorphism A) - theta_series_lie_algebra.toC (lie_algebra_homomorphism A) * theta_series_lie_algebra.to_onnf_abbrev (combine_integrals _ _) from ?_⟩
    rw [gb _ _ m₂, toC_commutes_with_lie_embedding, blockDiag_mul_block_matrix_bilinear, blockDiag_mul_block_matrix_bilinear, sub_sub_2, mul_zero, zero_mul, sub_self]
  · rintro ⟨Z, y⟩ ⟨⟨m, u⟩, v, w⟩
    obtain ⟨Y, a, c⟩ := (centralizer_commutes_with_embedding _).le u
    replace c : theta_series_lie_algebra.to_onnf_abbrev Z = map_finset_sum_matrix (0 + theta_series_lie_algebra.to_onnf_abbrev x.1) (Y + theta_series_lie_algebra.to_onnf_abbrev x'.1) := by rw [← add_add_lie_algebra_decomposition, ← gb _ _ m₂]; exact (eq_sub_iff_add_eq.1 c).symm
    obtain ⟨s, T, rfl⟩ := theta_series_lie_algebra.axiom_dimension_formula.fromBlocks_2 l.complex_conjugation_axioms_2 m c
    obtain ⟨y, y', rfl⟩ := sumElimReindex_surjective e y
    obtain ⟨c1, c2⟩ := block_diag_injective_lie_algebra_decomposition ((gb _ _ m).symm.trans c)
    obtain ⟨m1, double_poly_map⟩ := (mem_set_block_diag_iff _ _).1 m
    obtain rfl : s = x.1 := theta_series_lie_algebra.analytic_coordinate_subalgebra.inj_on (l.complex_conjugation_axioms_2 g r _ m1).1 (l.complex_conjugation_axioms_2 g r _ hx.1).1 (c1.trans (zero_add _))
    obtain ⟨t, ht, etale_and_subring⟩ := (span_map_eq_map_span _).le w
    rw [int_cast_q_to_r_commutes, mulVecLin_apply, hβ, h.shifted_value l hx.1 o.1.1, ← indicator_eq_sum y, h.shifted_value l (x := (x.1, y)) (x' := (T, y')) m1 double_poly_map, ← mulVec_sub, sum_embedding_sub] at etale_and_subring
    obtain ⟨d1, rfl⟩ := (sum_embedding_injective _ _ _ _).1 (h.inj etale_and_subring)
    obtain rfl : y = x.2 := ((sum_embedding_injective _ _ _ _).1 (sub_eq_zero.1 d1.symm)).2
    exact ⟨(T, y'), ⟨⟨double_poly_map, by rwa [c2, add_sub_cancel_right]⟩, (maps_into_E_X B' double_poly_map).2 ((h.p.2.1 _ _).1 ((maps_into_E_X B₂ m).1 v)).2, ht⟩, rfl⟩
  · rintro _ ⟨y, ⟨⟨m, u⟩, v, w⟩, rfl⟩
    have m' := (mem_set_block_diag_iff _ _).2 ⟨hx.1, m⟩
    refine ⟨⟨m', (centralizer_commutes_with_embedding _).ge ⟨_, u, show map_finset_sum_matrix 0 _ = theta_series_lie_algebra.to_onnf_abbrev (combine_integrals _ _) - theta_series_lie_algebra.to_onnf_abbrev (combine_integrals _ _) by rw [gb _ _ m', gb _ _ m₂, sub_sub_2, sub_self]⟩⟩,
      max_bound_bounded_arithmetic_instances_3_2 y m v, (span_map_eq_map_span _).ge ⟨_, w, ?_⟩⟩
    rw [int_cast_q_to_r_commutes, mulVecLin_apply, hβ, h.shifted_value l hx.1 o.1.1, h.shifted_value l hx.1 m, ← mulVec_sub, sum_embedding_sub, sub_self]
  · rintro _ ⟨⟨A, a, rfl⟩, c⟩
    exact ⟨A, ⟨a, (lie_span_of_nilpotent_traceless l).2 ⟨o.1.2.1 A a, congrArg Prod.snd (is_injective_pade_approximation_main
      (((block_diag_det_bool 0 A).symm.trans ((lie_span_of_nilpotent_traceless l).1 c).2).trans (map_zero _).symm))⟩⟩, rfl⟩
  · rintro _ ⟨A, ⟨a, c⟩, rfl⟩
    exact ⟨⟨A, a, rfl⟩, (lie_span_of_nilpotent_traceless l).2 ⟨nilpotent_maps_to_nilpotent (z a), (block_diag_det_bool 0 A).trans
      ((congrArg (fun C => embed_to_r_vector g ℚ (0, C)) ((lie_span_of_nilpotent_traceless l).1 c).2).trans (map_zero (embed_to_r_vector g ℚ)))⟩⟩
  all_goals
    have period_domain_implies_product_expansion : ∀ (w : vec_2 B'.E.n ℚ) (A : matrix_over (g + r) ℚ), (submatrix_top_left_sum_type (lie_algebra_homomorphism A) = B₂.ρ fun i => (β.map Int.cast *ᵥ w) (B₂.e (.inl i))) ↔
        submatrix_top_left_sum_type A = B'.ρ fun i => w (B'.e (.inl i)) := fun w A => by
      obtain ⟨a, d, rfl⟩ := sumElimReindex_surjective B'.e w
      obtain ⟨s, u, v⟩ := h.ex ℚ 0 0 a d
      rw [hβ, ← block_diag_zero (e := B.e), u, sumElimReindex_inl_recovers_x, sumElimReindex_inl_recovers_x, ρ', ρ₂, v, map_zero, show submatrix_top_left_sum_type (lie_algebra_homomorphism A) = _ from block_diag_det_bool 0 A, is_injective_pade_approximation_main.eq_iff,
        Prod.mk.injEq]
      exact and_iff_right rfl
  · rintro _ ⟨⟨w, a, rfl⟩, c⟩
    obtain ⟨_, ⟨A, u, rfl⟩, v⟩ := span_is_principal.1 c
    exact ⟨w, ⟨a, span_is_principal.2 ⟨A, u, (period_domain_implies_product_expansion w A).1 v⟩⟩, rfl⟩
  · rintro _ ⟨w, ⟨a, c⟩, rfl⟩
    obtain ⟨A, u, v⟩ := span_is_principal.1 c
    exact ⟨⟨w, a, rfl⟩, span_is_principal.2 ⟨_, ⟨A, u, rfl⟩, (period_domain_implies_product_expansion w A).2 v⟩⟩
omit h l

theorem iterate_R_ge_two (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (l1 : dimension_and_lattice_properties) : polynomial_step_bound := by
  intro g r B B' B₂ e E₂ e₂ p p₂
  obtain ⟨b, -, m⟩ := good_config_implies_basis B.pi_single_one_degree_bound
  obtain ⟨b', ρ', m'⟩ := good_config_implies_basis B'.pi_single_one_degree_bound
  obtain ⟨b₂, ρ₂, m₂⟩ := good_config_implies_basis B₂.pi_single_one_degree_bound
  obtain ⟨Λ, h⟩ := lifting_exists p p₂ m m' m₂
  obtain ⟨c, hc⟩ := h.den a.l a.G x y.submatrix_2
  refine ⟨fun z hz k z' o => ?_, c, fun G => ⟨_, hc G, fun 𝔥 z z' => and_congr_right fun u => ?_⟩⟩
  · obtain ⟨n, w⟩ := element_in_lie_subalgebra_and_normalizer a.l o.1.1
    obtain ⟨o', w', c1, c2⟩ := (((l1 g r B').2 k z').2 o).2.2.2 (nilpotent_lie_subalgebra g r, ⊤) ⟨n, o.2.1, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
    have s : shifted_set k z' ⊆ shifted_set (nilpotent_lie_subalgebra g r, ⊤) z' := fun t u => ⟨w _ u.1.1, u.2.1, mem_real_span_top⟩
    have := h.one_2 a.l ρ' ρ₂ hz o' inf_le_right
    rwa [w', Set.inter_eq_left.2 s, c1.antisymm (c2.1 s)] at this
  · obtain ⟨m1, double_poly_map⟩ := (mem_set_block_diag_iff _ _).1 u.1
    refine and_congr ((maps_into_E_X B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (maps_into_E_X B m1) (maps_into_E_X B' double_poly_map))).symm))
      (and_congr h.prime_bound.sub_2 ?_)
    rw [h.shifted_value a.l m1 double_poly_map, ← int_cast_q_to_r_commutes]
    exact h.prime_bound.lift_zero_mem
end automorphic_transfer_framework.T
