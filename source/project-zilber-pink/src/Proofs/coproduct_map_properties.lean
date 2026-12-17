import Proofs.dual_submodule_transfer
import Proofs.cocycle_lie_ideal

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
open Matrix Module MvPolynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization g_S_bound)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x y : vec_2 D.n α} {x' y' : vec_2 D'.n α}
theorem coprod_map_apply_eq_sum_elim (a) : probability_x e x x' (e a) = Sum.elim x x' a := by simp only [probability_x, Function.comp_apply, Equiv.symm_apply_apply]
theorem coprod_map_apply_inl (a) : probability_x e x x' (e (.inl a)) = x a := coprod_map_apply_eq_sum_elim _
theorem coprod_map_apply_inr (a) : probability_x e x x' (e (.inr a)) = x' a := coprod_map_apply_eq_sum_elim _
variable (e) in
theorem coprod_map_surjective (u : vec_2 E.n α) : ∃ x x', u = probability_x e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [coprod_map_apply_inl, coprod_map_apply_inr]⟩
theorem coprod_map_injective : probability_x e x x' = probability_x e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [coprod_map_apply_inl] using congrFun h (e (.inl a)),
    funext fun a => by simpa only [coprod_map_apply_inr] using congrFun h (e (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem coprod_map_comp (f : α → β) : f ∘ probability_x e x x' = probability_x e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, coprod_map_apply_inl, coprod_map_apply_inr]
theorem coprod_map_forall_iff (P : α → Prop) : (∀ i, P (probability_x e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, coprod_map_apply_inl, coprod_map_apply_inr])
end
section
variable {R : Type} [CommRing R] {x y : vec_2 D.n R} {x' y' : vec_2 D'.n R} {A A' : sq_matrix D.n R} {B B' : sq_matrix D'.n R}
theorem degree_six_exceptional_bound : probability_x e x x' - probability_x e y y' = probability_x e (x - y) (x' - y') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Pi.sub_apply, coprod_map_apply_inl, coprod_map_apply_inr]
theorem coprod_map_eq_zero_iff : probability_x e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((coprod_map_forall_iff (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem block_matrix_apply (a b) : reindex_family_via_equiv_structure_transfer_via_reindexing e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [reindex_family_via_equiv_structure_transfer_via_reindexing, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem block_matrix_mul_vec_equivalence_block_matrix_properties : reindex_family_via_equiv_structure_transfer_via_reindexing e A B *ᵥ probability_x e x x' = probability_x e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, coprod_map_apply_inl, coprod_map_apply_inr, block_matrix_apply, Fintype.sum_sum_type] <;> simp
theorem block_matrix_mul_equivalence_block_matrix_properties : reindex_family_via_equiv_structure_transfer_via_reindexing e A B * reindex_family_via_equiv_structure_transfer_via_reindexing e A' B' = reindex_family_via_equiv_structure_transfer_via_reindexing e (A * A') (B * B') := by
  simp only [reindex_family_via_equiv_structure_transfer_via_reindexing, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem block_matrix_one : reindex_family_via_equiv_structure_transfer_via_reindexing e (1 : sq_matrix D.n R) 1 = 1 := by rw [reindex_family_via_equiv_structure_transfer_via_reindexing, fromBlocks_one, reindex_apply, submatrix_one_equiv]
theorem block_diag_injective_linear_algebra_transfer : reindex_family_via_equiv_structure_transfer_via_reindexing e A B = reindex_family_via_equiv_structure_transfer_via_reindexing e A' B' ↔ A = A' ∧ B = B' :=
  ⟨fun h => let k := fromBlocks_inj.1 ((reindex e e).injective h); ⟨k.1, k.2.2.2⟩, fun h => by rw [h.1, h.2]⟩
theorem pair_map_commutes {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (reindex_family_via_equiv_structure_transfer_via_reindexing e A B).map f = reindex_family_via_equiv_structure_transfer_via_reindexing e (A.map f) (B.map f) := by
  rw [reindex_family_via_equiv_structure_transfer_via_reindexing, reindex_family_via_equiv_structure_transfer_via_reindexing, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
end
theorem pair_congr_iff {N : ℕ} {A A' : sq_matrix D.n ℤ} {B B' : sq_matrix D'.n ℤ} : congruent_mod_n N (reindex_family_via_equiv_structure_transfer_via_reindexing e A B) (reindex_family_via_equiv_structure_transfer_via_reindexing e A' B') ↔ congruent_mod_n N A A' ∧ congruent_mod_n N B B' := by
  rw [congruent_mod_N_iff_map_zmod, congruent_mod_N_iff_map_zmod, congruent_mod_N_iff_map_zmod, pair_map_commutes _ (map_zero _), pair_map_commutes _ (map_zero _), block_diag_injective_linear_algebra_transfer]
theorem pair_coprime_to_one {N : ℕ} {A : sq_matrix D.n ℤ} {B : sq_matrix D'.n ℤ} (a : congruent_mod_n N A 1) (b : congruent_mod_n N B 1) : congruent_mod_n N (reindex_family_via_equiv_structure_transfer_via_reindexing e A B) 1 := by
  rw [← block_matrix_one (e := e)]; exact pair_congr_iff.2 ⟨a, b⟩
theorem pair_congr_scalar_mul {N : ℕ} {A B : sq_matrix D.n ℤ} (h : congruent_mod_n N A B) (a : vec_2 D.n ℤ) : congruent_mod_n N (ad D.L ℤ (A *ᵥ a)) (ad D.L ℤ (B *ᵥ a)) :=
  congruent_mod_N_iff_map_zmod.2 (by
    rw [map_matrix_adjoint_commutes, map_matrix_adjoint_commutes]
    exact congrArg _ (funext fun i => ((RingHom.map_mulVec _ A a i).trans (by rw [congruent_mod_N_iff_map_zmod.1 h])).trans
      (RingHom.map_mulVec _ B a i).symm))
theorem pair_limit_commutes (u : ℕ → sq_matrix D.n ℤ) (v : ℕ → sq_matrix D'.n ℤ) : ad_mul_vec_swap_right (fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (v N)) = reindex_family_via_equiv_structure_transfer_via_reindexing e (ad_mul_vec_swap_right u) (ad_mul_vec_swap_right v) := by
  ext i j
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  rw [block_matrix_apply]
  refine (congrArg hat (funext fun N => block_matrix_apply (e := e) (A := u N) (B := v N) a b)).trans ?_
  rcases a with a | a <;> rcases b with b | b
  exacts [rfl, map_zero hat, map_zero hat, rfl]

variable {x y : vec_2 D.n ℝ} {x' y' : vec_2 D'.n ℝ}
theorem gamma_eval_pair_compat {γ : gl_int E.n} {a : gl_int D.n} {b : gl_int D'.n} (h : γ.1 = reindex_family_via_equiv_structure_transfer_via_reindexing e a.1 b.1) :
    multiplicative_action_instance γ (probability_x e x x') = probability_x e (multiplicative_action_instance a x) (multiplicative_action_instance b x') := by rw [multiplicative_action_instance, h, pair_map_commutes _ Int.cast_zero, block_matrix_mul_vec_equivalence_block_matrix_properties]; rfl
theorem pair_relation_iff_equivalence_block_matrix_properties (h : is_product_embedding e) {a : vec_2 D.n ℚ} {a' : vec_2 D'.n ℚ} : spectral_sl2_analytic E (probability_x e x x') (probability_x e a a') ↔ spectral_sl2_analytic D x a ∧ spectral_sl2_analytic D' x' a' := by
  rw [spectral_sl2_analytic, show int_to_rat_coe (probability_x e a a') = probability_x e (int_to_rat_coe a) (int_to_rat_coe a') from coprod_map_comp Rat.cast, h.1, block_matrix_mul_vec_equivalence_block_matrix_properties, coprod_map_eq_zero_iff]; rfl
theorem pair_bilinear_form {κ κ' : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (θ' : vec_2 D'.n ℝ → κ' → ℂ) :
    slice_by_index e θ θ' (probability_x e x x') = fun p => θ x p.1 * θ' x' p.2 := funext fun p => by simp only [slice_by_index, coprod_map_apply_inl, coprod_map_apply_inr]

theorem pm (lp : direct_sum_preserves_structure) : matrix_entrywise_polynomial_growth_bound := fun D D' E e h T T' => by
  obtain ⟨l1, choice_q_H_pi_bound, -⟩ := lp D D' E e h
  refine ⟨⟨fun σ z z' w => ∃ x y u x' y' u', T.is_Galois_equivariant_pair σ x y u ∧ T'.is_Galois_equivariant_pair σ x' y' u' ∧ z = probability_x e x x' ∧ z' = probability_x e y y' ∧
    ∀ N, 0 < N → congruent_mod_n N (w N) (reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (u' N)), ?_, fun z hz z' w => ?_, ?_, ?_, ?_⟩, fun _ _ _ _ => Iff.rfl⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := T.wf _ _ _ _ m
    obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := T'.wf _ _ _ _ m'
    refine ⟨(h.2.1 _ _).2 ⟨a1, bound_iterated⟩, (h.2.1 _ _).2 ⟨a2, k_leq_R_bound⟩, relation_M_transitive (c 3 three_pos) (pair_coprime_to_one a3 card_le_two_pow_T), fun N N' p d =>
      relation_M_transitive (c N (Nat.pos_of_dvd_of_pos d p)) (relation_M_transitive (pair_congr_iff.2 ⟨a_le_t_minus_invR_times_J_with_Q N N' p d, block_matrix_assembly N N' p d⟩) (relation_M_symmetric (approx_cong_of_dvd d (c N' p)))),
      fun N p a => ?_⟩
    obtain ⟨a, a', rfl⟩ := coprod_map_surjective e a
    refine ⟨relation_M_transitive (approx_cong_mul (c N p) congruent_mod_N_refl) (relation_M_transitive ?_ (relation_M_symmetric (approx_cong_mul (pair_congr_scalar_mul (c N p) _) (c N p)))), fun k i => ?_⟩
    · rw [block_matrix_mul_vec_equivalence_block_matrix_properties, h.1, h.1, block_matrix_mul_equivalence_block_matrix_properties, block_matrix_mul_equivalence_block_matrix_properties]; exact pair_congr_iff.2 ⟨(ackermann_bound_by_A N p a).1, (le_two_pow_T N p a').1⟩
    · rw [show cast_vec_int_to_rat (probability_x e a a') = probability_x e (cast_vec_int_to_rat a) (cast_vec_int_to_rat a') from coprod_map_comp Int.cast] at k
      have k' := fun z s z' s' => (pair_relation_iff_equivalence_block_matrix_properties h).1 (k (probability_x e z z') ((h.2.1 _ _).2 ⟨s, s'⟩))
      have : ∀ i, (N : ℤ) ∣ (reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (u' N) *ᵥ probability_x e a a' - probability_x e a a') i := by
        rw [block_matrix_mul_vec_equivalence_block_matrix_properties, degree_six_exceptional_bound]
        exact (coprod_map_forall_iff _).2 ⟨(ackermann_bound_by_A N p a).2 fun z s => (k' z s x' bound_iterated).1, (le_two_pow_T N p a').2 fun z s => (k' x a1 z s).2⟩
      have := dvd_add (approx_cong_vec_mul (c N p) (probability_x e a a') i) (this i)
      rwa [← Pi.add_apply, sub_add_sub_cancel] at this
  · obtain ⟨x, x', rfl⟩ := coprod_map_surjective e z
    obtain ⟨s, s'⟩ := (h.2.1 _ _).1 hz
    constructor
    · rintro ⟨_, y, u, _, y', u', m, m', q, rfl, c⟩
      obtain ⟨rfl, rfl⟩ := coprod_map_injective.1 q
      obtain ⟨a, a1, rfl, a2⟩ := (T.one _ s _ _).1 m
      obtain ⟨b, bound_iterated, rfl, k_leq_R_bound⟩ := (T'.one _ s' _ _).1 m'
      obtain ⟨γ, g⟩ := choice_q_H_pi_bound a b
      exact ⟨γ, (l1 3 γ dvd_rfl).2 ⟨a, a1, b, bound_iterated, g⟩, (gamma_eval_pair_compat g).symm, fun N p =>
        relation_M_transitive (c N p) (by rw [g]; exact pair_congr_iff.2 ⟨a2 N p, k_leq_R_bound N p⟩)⟩
    · rintro ⟨γ, g, rfl, c⟩
      obtain ⟨a, a1, b, bound_iterated, g⟩ := (l1 3 γ dvd_rfl).1 g
      rw [g] at c
      exact ⟨x, _, fun _ => a.1, x', _, fun _ => b.1, (T.one _ s _ _).2 ⟨a, a1, rfl, fun _ _ => congruent_mod_N_refl⟩,
        (T'.one _ s' _ _).2 ⟨b, bound_iterated, rfl, fun _ _ => congruent_mod_N_refl⟩, rfl, gamma_eval_pair_compat g, c⟩
  · rintro σ _ _ w ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩
    obtain ⟨v, a, a'⟩ := T.inv _ _ _ _ m
    obtain ⟨v', b, b'⟩ := T'.inv _ _ _ _ m'
    exact ⟨fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (v N) (v' N), ⟨y, x, v, y', x', v', a, b, rfl, rfl, fun _ _ => congruent_mod_N_refl⟩, fun N p =>
      relation_M_transitive (approx_cong_mul congruent_mod_N_refl (c N p)) (by rw [block_matrix_mul_equivalence_block_matrix_properties]; exact pair_coprime_to_one (a' N p) (b' N p))⟩
  · rintro σ σ' _ _ _ w w' ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ ⟨_, z, v, _, z', v', k, k', q, rfl, c'⟩
    obtain ⟨rfl, rfl⟩ := coprod_map_injective.1 q
    exact ⟨x, z, _, x', z', _, T.mul _ _ _ _ _ _ _ m k, T'.mul _ _ _ _ _ _ _ m' k', rfl, rfl, fun N p => by
      rw [← block_matrix_mul_equivalence_block_matrix_properties]; exact approx_cong_mul (c' N p) (c N p)⟩
  · rintro M σ _ _ w p d ⟨x, y, u, x', y', u', m, m', rfl, rfl, c⟩ z hz
    obtain ⟨z, z', rfl⟩ := coprod_map_surjective e z
    obtain ⟨t, v, a, a'⟩ := T.tot M _ _ _ _ p d m z ((h.2.1 _ _).1 hz).1
    obtain ⟨t', v', b, b'⟩ := T'.tot M _ _ _ _ p d m' z' ((h.2.1 _ _).1 hz).2
    exact ⟨_, fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (v N) (v' N), ⟨z, t, v, z', t', v', a, b, rfl, rfl, fun _ _ => congruent_mod_N_refl⟩,
      relation_M_transitive (pair_congr_iff.2 ⟨a', b'⟩) (relation_M_symmetric (c M p))⟩

theorem pair_decompose_equivalence_block_matrix_properties {T : transfer_structure_transfer_structure_congruence D} {T' : transfer_structure_transfer_structure_congruence D'} {P : transfer_structure_transfer_structure_congruence E} (i : good_pair_structure_bounded_linear_combination_extremality e T T' P) {σ u v w} {N : ℕ} (p : 0 < N)
    (c : congruent_mod_n N (w N) (reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (v N))) (h : P.transfer_relation_at_N σ w N (probability_x e x x') (probability_x e y y')) : T.transfer_relation_at_N σ u N x y ∧ T'.transfer_relation_at_N σ v N x' y' := by
  obtain ⟨w', m, c'⟩ := h
  obtain ⟨_, _, u', _, _, v', a, b, q, q', k⟩ := (i _ _ _ _).1 m
  obtain ⟨rfl, rfl⟩ := coprod_map_injective.1 q
  obtain ⟨rfl, rfl⟩ := coprod_map_injective.1 q'
  have := pair_congr_iff.1 (relation_M_transitive (relation_M_symmetric (k N p)) (relation_M_transitive c' c))
  exact ⟨⟨u', a, this.1⟩, v', b, this.2⟩
theorem pair_surjectivity_mod (m0 : galois_analytic_division_framework) {T : transfer_structure_transfer_structure_congruence D} {σ u} {M : ℕ} (m : T.is_Galois_equivariant_pair σ x y u) (p : 0 < M) (d : 3 ∣ M) :
    ∀ z' ∈ D.X, ∃ z, T.transfer_relation_at_N σ u M z z' := fun z' s =>
  let ⟨_, _, a, b⟩ := (m0 D T σ x y u m).1
  (T.tot M _ _ _ _ p d a z' s).imp fun z => (b M p z z').2
theorem twisted_gl_map {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (B : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ a b : κ → ℂ, valid_params_probabilistic_independence_bounds (fun i => σ (a i)) (B *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  have q := h.eval₂ (C.comp σ.toRingHom) (fun i => ∑ j, C (B i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X _ _
  rw [one_mul] at q
  refine ⟨_, q, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e1 : (eval b).comp (C.comp σ.toRingHom) = σ.toRingHom := RingHom.ext fun _ => eval_C _
  have e2 : (fun i => eval b (∑ j, C (B i j) * MvPolynomial.X j)) = fun i => s * (σ.toRingHom ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e1, e2, matrix_quadratic_form_bounds.poly_q.aeval_homogeneous_scaling_rank_dimension_growth h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← eval₂_comp]
  exact σ.map_eq_zero_iff.symm
theorem independent_set_transfer {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {R : A → A → Prop} {σ : ℂ ≃+* ℂ} (B : Matrix κ κ ℂ)
    (h : ∀ x x', R x x' → x ∈ X ∧ x' ∈ X ∧ valid_params_probabilistic_independence_bounds (fun i => σ (θ x i)) (B *ᵥ θ x')) (o : ∀ x' ∈ X, ∃ x, R x x')
    (w : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) W) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) (g_S_bound R W) := by
  obtain ⟨S, a, rfl⟩ := w
  refine ⟨{g ∈ theta_specialization θ | ∃ f ∈ S, ∀ x x', R x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left, Set.ext fun x' =>
    ⟨fun ⟨x, b, r⟩ => ⟨(h _ _ r).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩, fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := o x' b.1
  refine ⟨x, ⟨(h _ _ r).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := twisted_gl_map σ B h1
  exact (e _ _ (h _ _ r).2.2).2 (b.2 (fun z => eval (θ z) Q) ⟨⟨k, Q, q, fun _ => trivial, rfl⟩, _, c,
    fun _ _ r => e _ _ (h _ _ r).2.2⟩)
theorem matrix_kronecker_sigma {κ κ' : Type} [Fintype κ] [Fintype κ'] {σ : ℂ ≃+* ℂ} {A : Matrix κ κ ℂ} {B : Matrix κ' κ' ℂ} {a a' : κ → ℂ}
    {b b' : κ' → ℂ} (h : valid_params_probabilistic_independence_bounds (fun i => σ (a i)) (A *ᵥ a')) (h' : valid_params_probabilistic_independence_bounds (fun i => σ (b i)) (B *ᵥ b')) :
    valid_params_probabilistic_independence_bounds (fun p : κ × κ' => σ (a p.1 * b p.2)) ((of fun p q => A p.1 q.1 * B p.2 q.2) *ᵥ fun q : κ × κ' => a' q.1 * b' q.2) := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨t, t0, e'⟩ := h'
  refine ⟨s * t, mul_ne_zero s0 t0, funext fun p => .trans (b := (A *ᵥ a') p.1 * (B *ᵥ b') p.2) ?_ ?_⟩
  · simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  · simp only [e, e', Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem approx_const (pd : matrix_entries_are_polynomials_of_degree_le) (pm : matrix_entrywise_polynomial_growth_bound) (main_result_function_class_preservation_and_block_diagonal_maps : direct_sum_preserves_base_change) (m0 : galois_analytic_division_framework) : expressible_by_small_circuit := fun D D' C C' => by
  obtain ⟨E, e, h⟩ := pd D D'
  obtain ⟨P, i⟩ := pm D D' E e h (transfer_from_class C) (transfer_from_class C')
  refine ⟨E, e, P, h, i, fun M σ z z' w p d m W => ?_⟩
  have k := main_result_function_class_preservation_and_block_diagonal_maps D D' E e h M _ _ _ _ _ _ p d (C.base M p d).1 (C'.base M p d).1
  obtain ⟨x, y, u, x', y', v, a, b, -, -, c⟩ := (i _ _ _ _).1 m
  obtain ⟨A, -, a'⟩ := C.lin M σ x y u p d a
  obtain ⟨B, -, b'⟩ := C'.lin M σ x' y' v p d b
  rw [k, k]
  refine independent_set_transfer (σ := σ) (of fun p q => A p.1 q.1 * B p.2 q.2) (fun s t r =>
    ⟨(P.wf _ _ _ _ r.choose_spec.1).1, (P.wf _ _ _ _ r.choose_spec.1).2.1, ?_⟩) (pair_surjectivity_mod m0 m p d)
  obtain ⟨s, s', rfl⟩ := coprod_map_surjective e s
  obtain ⟨t, t', rfl⟩ := coprod_map_surjective e t
  obtain ⟨⟨u', r1, r2⟩, v', minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := pair_decompose_equivalence_block_matrix_properties i p (c M p) r
  rw [pair_bilinear_form, pair_bilinear_form]
  exact matrix_kronecker_sigma ((a' s (C.wf _ _ _ _ r1).1).2 t u' r1 r2) ((b' s' (C'.wf _ _ _ _ minimum_exponential_sum_implies_zero_derivative).1).2 t' v' minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table)

end almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
