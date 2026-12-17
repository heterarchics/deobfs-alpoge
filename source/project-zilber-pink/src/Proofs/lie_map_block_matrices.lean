import Proofs.automorphic_transfer_hypotheses_3
import Proofs.equivariance_antisymmetric_forms
import Proofs.block_diagonal_reindex
import Proofs.matrix_entry_bounds_3

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct anti_commutes_with_J multiplicative_submultiplicative symm_implies)

section
variable {E F : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin F.n) (Fin E.n) ℚ} {U : nat_le_mul_class E.n} {y : vec_2 E.n ℝ} {z : vec_2 F.n ℝ}
structure lie_algebra_map_structure (E F : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin F.n) (Fin E.n) ℚ) : Prop where
  inj : Function.Injective (map_to_real_x α).mulVecLin
  commutator_x : ∀ a b, α *ᵥ (ad E.L ℚ a *ᵥ b) = ad F.L ℚ (α *ᵥ a) *ᵥ (α *ᵥ b)
variable (h : lie_algebra_map_structure E F α)
include h
theorem lie_algebra_map_structure.lift_zero_mem : map_to_real_x α *ᵥ y ∈ real_span_lie (U.map α.mulVecLin) ↔ y ∈ real_span_lie U := by
  rw [span_map_eq_map_span]
  exact ⟨fun ⟨_, a, e⟩ => h.inj e ▸ a, fun a => ⟨y, a, rfl⟩⟩
theorem lie_algebra_map_structure.sub_2 : F.Sub (U.map α.mulVecLin) ↔ E.Sub U :=
  ⟨fun s a u b v => by
    rw [← coe_mem_real_span_iff, ← h.lift_zero_mem, coe_matrix_vecMul_commute, coe_mem_real_span_iff, h.commutator_x]
    exact s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩, by
    rintro s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩
    exact ⟨_, s a u b v, h.commutator_x a b⟩⟩
variable (r : ∀ w, ad F.L ℝ z *ᵥ (map_to_real_x α *ᵥ w) = map_to_real_x α *ᵥ (ad E.L ℝ y *ᵥ w)) (hz : z ∈ F.X)
include r hz
theorem lie_algebra_map_structure.top_divides_y0 (o : E.compatible_tau_lie U y) : F.compatible_tau_lie (U.map α.mulVecLin) z := ⟨hz, h.sub_2.2 o.2.1, by
  rintro _ ⟨a, u, rfl⟩
  rw [mulVecLin_apply, ← coe_matrix_vecMul_commute, r]
  exact h.lift_zero_mem.2 (o.2.2 a u)⟩
theorem lie_algebra_map_structure.product_height : F.product_height (U.map α.mulVecLin) z = E.product_height U y := by
  have : real_span_lie (U.map α.mulVecLin) ⊓ F.pp z = (real_span_lie U ⊓ E.pp y).map (map_to_real_x α).mulVecLin := by
    rw [span_map_eq_map_span]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨w, a, rfl⟩, b⟩
      refine ⟨w, ⟨a, -(ad E.L ℝ y *ᵥ w), h.inj ?_⟩, rfl⟩
      have := ad_y_squared_neg_one hz b
      rw [mulVecLin_apply, r, r] at this
      simp only [mulVecLin_apply, mulVec_neg, this, neg_neg]
    · rintro _ ⟨_, ⟨a, w, rfl⟩, rfl⟩
      exact ⟨⟨_, a, rfl⟩, _, r w⟩
  rw [data_bundle_almost_complex_lattice_automorphic.product_height, this, ← (Submodule.equivMapOfInjective _ h.inj _).finrank_eq]
  rfl
end

variable {g : ℕ}
section
variable {R : Type} [CommRing R]
variable (R g) in
def embed_to_r_vector : (matrix_over g R × matrix_over g R) →ₐ[R] matrix_over (g + g) R := (reindexAlgEquiv R R (theta_series_lie_algebra.g_inverse_lipschitz g g)).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
theorem block_diagonal_alg_hom_spec (p : matrix_over g R × matrix_over g R) : embed_to_r_vector g R p = reindex (theta_series_lie_algebra.g_inverse_lipschitz g g) (theta_series_lie_algebra.g_inverse_lipschitz g g) (fromBlocks p.1 0 0 p.2) := rfl
theorem block_matrix_uniqueness {A : matrix_over (g + g) R} {p : matrix_over g R × matrix_over g R}
    (h : ∀ u v, A (theta_series_lie_algebra.g_inverse_lipschitz g g u) (theta_series_lie_algebra.g_inverse_lipschitz g g v) = fromBlocks p.1 0 0 p.2 u v) : A = embed_to_r_vector g R p :=
  Matrix.ext fun a b => by rw [block_diagonal_alg_hom_spec, reindex_apply, submatrix_apply, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem is_injective_pade_approximation_main : Function.Injective (embed_to_r_vector g R) := fun _ _ h =>
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  Prod.ext this.1 this.2.2.2
theorem preserved_under_complex_map {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A B : matrix_over g R) :
    (embed_to_r_vector g R (A, B)).map f = embed_to_r_vector g S (A.map f, B.map f) := by
  simp only [block_diagonal_alg_hom_spec, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h]
theorem block_diag_transpose_integrality_embedding_bounded (A B : matrix_over g R) : (embed_to_r_vector g R (A, B))ᵀ = embed_to_r_vector g R (Aᵀ, Bᵀ) := by
  simp only [block_diagonal_alg_hom_spec, transpose_reindex, fromBlocks_transpose, transpose_zero]
theorem all_ones_block_diag : J (Fin (g + g)) R = embed_to_r_vector g R (J (Fin g) R, J (Fin g) R) := block_matrix_uniqueness fun u v => by
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [theta_series_lie_algebra.g_inverse_lipschitz, Matrix.J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
theorem block_diag_preserves_property_integrality_embedding_bounded {A B : matrix_over g R} (a : anti_commutes_with_J A) (b : anti_commutes_with_J B) : anti_commutes_with_J (embed_to_r_vector g R (A, B)) := by
  rw [anti_commutes_with_J, all_ones_block_diag, block_diag_transpose_integrality_embedding_bounded, ← map_mul, ← map_mul, ← map_add, ← map_zero (embed_to_r_vector g R)]
  exact congrArg _ (Prod.ext a b)
theorem bilinear_form_sum_decomposition_integrality_embedding_bounded {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (c : Fin n → matrix_over g ℤ) (c' : Fin n' → matrix_over g ℤ) (x : vec_2 n R) (x' : vec_2 n' R) :
    threshold_count R (vec_concat e c c') (vec_concat e x x') = threshold_count R c x + threshold_count R c' x' := by
  simp only [rank_equals_kR, ← e.sum_comp, sum_elim_inl_inr, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
end
theorem matrix_vec_mul_coproduct {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (γ : gl_int n) (δ : gl_int n') (x : vec_2 n ℚ) (x' : vec_2 n' ℚ) :
    int_vec_to_rat (pair_height_add e γ δ) *ᵥ vec_concat e x x' = vec_concat e (int_vec_to_rat γ *ᵥ x) (int_vec_to_rat δ *ᵥ x') := by rw [int_vec_to_rat, unit_pair_map_cast, block_diag_mul_vec]; rfl

variable {B B' : augmented_filter_structure g} {B₂ : augmented_filter_structure (g + g)} {E₂ : data_bundle_almost_complex_lattice_automorphic} (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n)
  (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (b : Fin B.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ) (b' : Fin B'.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ) (b₂ : Fin B₂.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over (g + g) ℤ)
structure lifting_condition_integrality_embedding_bounded (Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ) : Prop where
  (p : is_product_embedding e) (p₂ : is_product_embedding e₂) (m : main_structure_graded_algebra_evaluation_complex B.transfer_structure_transfer_structure_and_integral_closure b B.π) (m' : main_structure_graded_algebra_evaluation_complex B'.transfer_structure_transfer_structure_and_integral_closure b' B'.π) (m₂ : main_structure_graded_algebra_evaluation_complex B₂.transfer_structure_transfer_structure_and_integral_closure b₂ B₂.π)
  ex : ∀ (R : Type) [CommRing R] a d a' d', ∃ s, Λ.map (Int.cast : ℤ → R) *ᵥ vec_concat e₂ (vec_concat B.e a d) (vec_concat B'.e a' d') =
    vec_concat B₂.e s (vec_concat e d d') ∧ threshold_count R b₂ s = embed_to_r_vector g R (threshold_count R b a, threshold_count R b' a')
variable {e e₂ b b' b₂}
theorem lifting_exists (p : is_product_embedding e) (p₂ : is_product_embedding e₂) (m : main_structure_graded_algebra_evaluation_complex B.transfer_structure_transfer_structure_and_integral_closure b B.π) (m' : main_structure_graded_algebra_evaluation_complex B'.transfer_structure_transfer_structure_and_integral_closure b' B'.π) (m₂ : main_structure_graded_algebra_evaluation_complex B₂.transfer_structure_transfer_structure_and_integral_closure b₂ B₂.π) :
    ∃ Λ, lifting_condition_integrality_embedding_bounded e e₂ b b' b₂ Λ := by
  have z : ∀ n, anti_commutes_with_J (0 : matrix_over n ℤ) := fun n => (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure n ℤ).zero_mem
  choose u hu using fun i => m₂.surjectivity_alpha (vec_concat e₂ (vec_concat B.e (fun i => embed_to_r_vector g ℤ (b i, 0)) 0) (vec_concat B'.e (fun i => embed_to_r_vector g ℤ (0, b' i)) 0) i) (by
    obtain ⟨i | i, rfl⟩ := e₂.surjective i
    · obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> rw [sum_elim_inl_inr, Sum.elim_inl, sum_elim_inl_inr]
      exacts [block_diag_preserves_property_integrality_embedding_bounded (m.sp i) (z _), z _]
    · obtain ⟨i | i, rfl⟩ := B'.e.surjective i <;> rw [sum_elim_inl_inr, Sum.elim_inr, sum_elim_inl_inr]
      exacts [block_diag_preserves_property_integrality_embedding_bounded (z _) (m'.sp i), z _])
  refine ⟨Matrix.of (vec_concat B₂.e (fun i k => u k i) (vec_concat e (fun i => Pi.single (e₂ (.inl (B.e (.inr i)))) 1)
    fun i => Pi.single (e₂ (.inr (B'.e (.inr i)))) 1)), p, p₂, m, m', m₂, fun R _ a d a' d' => ?_⟩
  generalize hw : vec_concat e₂ (vec_concat B.e a d) (vec_concat B'.e a' d') = w
  refine ⟨∑ k, w k • (Int.castRingHom R ∘ u k), (sum_embedding_map_commutes _ _ fun v : vec_2 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
    ((sum_embedding_injective _ _ _ _).2 ⟨funext fun i => by simp [dotProduct, mul_comm], (sum_embedding_map_commutes _ _ fun v : vec_2 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
      ((sum_embedding_injective _ _ _ _).2 ⟨funext fun i => ?_, funext fun i => ?_⟩)⟩), ?_⟩
  · simp [dotProduct, Pi.single_apply, ← hw, sum_elim_inl_inr]
  · simp [dotProduct, Pi.single_apply, ← hw, sum_elim_inl_inr]
  · simp only [map_sum, map_smul, ← coord_map_ring_hom, hu]
    refine (rank_equals_kR w).symm.trans ?_
    rw [← hw, bilinear_form_sum_decomposition_integrality_embedding_bounded, bilinear_form_sum_decomposition_integrality_embedding_bounded, bilinear_form_sum_decomposition_integrality_embedding_bounded]
    simp only [rank_equals_kR, preserved_under_complex_map (Int.cast : ℤ → R) Int.cast_zero, Pi.zero_apply, Matrix.map_zero (Int.cast : ℤ → R) Int.cast_zero, smul_zero, Finset.sum_const_zero,
      add_zero, ← map_smul, ← map_sum, ← map_add]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem surj_onto_image {R : Type} (w : vec_2 E₂.n R) : ∃ a d a' d', w = vec_concat e₂ (vec_concat B.e a d) (vec_concat B'.e a' d') := by
  obtain ⟨u, v, rfl⟩ := sumElimReindex_surjective e₂ w
  obtain ⟨a, d, rfl⟩ := sumElimReindex_surjective B.e u
  obtain ⟨a', d', rfl⟩ := sumElimReindex_surjective B'.e v
  exact ⟨a, d, a', d', rfl⟩
variable {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem int_cast_q_to_r_commutes {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : map_to_real_x (A.map (Int.cast : ℤ → ℚ)) = A.map (Int.cast : ℤ → ℝ) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
variable (h : lifting_condition_integrality_embedding_bounded e e₂ b b' b₂ Λ)
include h
section
variable {R : Type} [Field R] [CharZero R]
theorem lifting_condition_integrality_embedding_bounded.iff {a d a' d' s t} : Λ.map (Int.cast : ℤ → R) *ᵥ vec_concat e₂ (vec_concat B.e a d) (vec_concat B'.e a' d') = vec_concat B₂.e s t ↔
    threshold_count R b₂ s = embed_to_r_vector g R (threshold_count R b a, threshold_count R b' a') ∧ t = vec_concat e d d' := by
  obtain ⟨s', u, v⟩ := h.ex R a d a' d'
  rw [u, ← v, sum_embedding_injective, h.m₂.coord_injective.eq_iff, eq_comm, eq_comm (a := t)]
theorem lifting_condition_integrality_embedding_bounded.inj : Function.Injective (Λ.map (Int.cast : ℤ → R)).mulVecLin := (injective_iff_map_eq_zero _).2 fun w z => by
  obtain ⟨a, d, a', d', rfl⟩ := surj_onto_image (e₂ := e₂) w
  obtain ⟨u, v⟩ := h.iff.1 (z.trans block_diag_zero.symm)
  have u := is_injective_pade_approximation_main ((map_zero (embed_to_r_vector g R)).trans ((map_zero _).symm.trans u))
  obtain ⟨rfl, rfl⟩ := (sum_embedding_injective _ _ _ _).1 (block_diag_zero.trans v)
  rw [← h.m.coord_injective ((map_zero _).trans (congrArg Prod.fst u)), ← h.m'.coord_injective ((map_zero _).trans (congrArg Prod.snd u)), block_diag_zero, block_diag_zero,
    block_diag_zero]
theorem lifting_condition_integrality_embedding_bounded.commutator_x (v w : vec_2 E₂.n R) : Λ.map (Int.cast : ℤ → R) *ᵥ (ad E₂.L R v *ᵥ w) =
    ad B₂.E.L R (Λ.map Int.cast *ᵥ v) *ᵥ (Λ.map Int.cast *ᵥ w) := by
  obtain ⟨a, d, a', d', rfl⟩ := surj_onto_image (e₂ := e₂) v
  obtain ⟨c, f, c', f', rfl⟩ := surj_onto_image (e₂ := e₂) w
  obtain ⟨s, u, v⟩ := h.ex R a d a' d'
  obtain ⟨t, u', v'⟩ := h.ex R c f c' f'
  rw [u, u', product_adjoint_mul_compat h.p₂, product_adjoint_mul_compat B.prod_card_bound, product_adjoint_mul_compat B'.prod_card_bound, product_adjoint_mul_compat B₂.prod_card_bound, h.iff, h.m₂.commutator_x, h.m.commutator_x, h.m'.commutator_x, v, v', ← map_mul, ← map_mul,
    ← map_sub]
  exact ⟨rfl, product_adjoint_mul_compat h.p ..⟩
end
theorem lifting_condition_integrality_embedding_bounded.prime_bound : lie_algebra_map_structure E₂ B₂.E (Λ.map Int.cast) := ⟨by rw [int_cast_q_to_r_commutes]; exact h.inj, h.commutator_x⟩
theorem lifting_condition_integrality_embedding_bounded.gamma_in_level3_implies_L_property (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (lv : F.theta_abelian_variety_heights) {γ} (m : γ ∈ E₂.tag_of 3) : ∃ η, almost_complex_lattice_automorphic.preserves_structure B₂.E.L B₂.E.y₀ η ∧
    ∀ w, int_vec_to_rat η *ᵥ (Λ.map Int.cast *ᵥ w) = Λ.map Int.cast *ᵥ (int_vec_to_rat γ *ᵥ w) := by
  obtain ⟨_, u, _, u', rfl⟩ := (mem_special_subset_iff_pair h.p₂ lv dvd_rfl γ).1 m
  obtain ⟨α, v, δ, t, rfl⟩ := (mem_special_subset_iff_pair B.prod_card_bound lv dvd_rfl _).1 u
  obtain ⟨α', v', δ', t', rfl⟩ := (mem_special_subset_iff_pair B'.prod_card_bound lv dvd_rfl _).1 u'
  obtain ⟨β, q⟩ := h.m.surjectivity_onto_X choice_q_H_pi_bound l1 (((lv _ 3).1 _).1 v).1
  obtain ⟨β', q'⟩ := h.m'.surjectivity_onto_X choice_q_H_pi_bound l1 (((lv _ 3).1 _).1 v').1
  let β₂ : multiplicative_submultiplicative (g + g) := ⟨embed_to_r_vector g ℤ (β.1, β'.1), by
    rw [SymplecticGroup.mem_iff, all_ones_block_diag, block_diag_transpose_integrality_embedding_bounded, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext β.2 β'.2)⟩
  obtain ⟨α₂, s, q₂⟩ := h.m₂.exists_dual_element_for_beta choice_q_H_pi_bound β₂
  refine ⟨pair_height_add B₂.e α₂ (pair_height_add e δ δ'), (isometry_pair_iff B₂.prod_card_bound _ _).2 ⟨s, (isometry_pair_iff h.p _ _).2
    ⟨(((lv _ 3).1 _).1 t).1, (((lv _ 3).1 _).1 t').1⟩⟩, fun w => ?_⟩
  obtain ⟨a, d, a', d', rfl⟩ := surj_onto_image (e₂ := e₂) w
  obtain ⟨c, k, k'⟩ := h.ex ℚ a d a' d'
  have i : β₂.1.map (Int.castRingHom ℚ) * β₂⁻¹.1.map (Int.castRingHom ℚ) = 1 := by
    rw [← Matrix.map_mul, matrix_quadratic_form_bounds.poly_q.unit_mul_inv]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  simp only [k, matrix_vec_mul_coproduct]
  refine (h.iff.2 ⟨lift_factorization_existence i ((q₂.map (Int.castRingHom ℚ) c).symm.trans ?_), rfl⟩).symm
  rw [k', show β₂.1.map (Int.castRingHom ℚ) = _ from preserved_under_complex_map _ (map_zero _) _ _, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (q.map (Int.castRingHom ℚ) a) (q'.map (Int.castRingHom ℚ) a'))
end automorphic_transfer_framework.T
