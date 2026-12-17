import Proofs.function_class_preservation
import Proofs.homogeneous_poly_inequalities
import Proofs.galois_descent_vanishing_transfer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace fast_growing_bounds_algebraic.U.matrix_eigenvalue_lattice
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure Matrix MvPolynomial Function
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
variable {D E E' : data_bundle_almost_complex_lattice_automorphic} {j : ℕ} {κ : Type}
section
variable (u : Fin j → κ → ℂ) (c : Fin j → κ)
theorem product_update_split (i t) : ∏ l, u l (update c i t l) = (∏ l ∈ Finset.univ.erase i, u l (c l)) * u i t := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem bilinear_rank (c' : Fin j → κ) : (∏ l, u l (c' l)) * (∏ l, u l (c l)) ^ j = (∏ l, u l (c l)) * ∏ i, ∏ l, u l (update c i (c' i) l) := by
  rw [← Finset.prod_mul_distrib, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [product_update_split, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; ring
variable {u}
theorem theta_proportionality {v : Fin j → κ → ℂ} (h : ∀ i, valid_params_probabilistic_independence_bounds (u i) (v i)) : valid_params_probabilistic_independence_bounds (fun c : Fin j → κ => ∏ i, u i (c i)) fun c => ∏ i, v i (c i) := by
  choose s n h using h
  exact ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => n i, funext fun c => by simp [h, Finset.prod_mul_distrib]⟩
end
theorem main_application_U [Fintype κ] {A B : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) {Y : Set B} {π : B → Fin j → A}
    (h : ∀ z ∈ Y, ∀ i, π z i ∈ X) (h' : ∀ p, (∀ i, p i ∈ X) → ∃ z ∈ Y, π z = p) :
    ∃ hl_bound, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting Y (fun z (c : Fin j → κ) => ∏ i, θ (π z i) (c i)) hl_bound := by
  classical
  refine ⟨Finset.univ.image fun p : (Fin j → κ) × (Fin j → 𝒯) => insert p.1 (Finset.univ.biUnion fun i => (p.2 i).1.image (update p.1 i)),
    fun z a => ?_, fun z a => ?_, ?_⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    exact ne_iff.2 ⟨c, Finset.prod_ne_zero_iff.2 fun i _ => n i⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    choose T t k using fun i => m.Z_F_family _ (h z a i)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (c, fun i => ⟨T i, t i⟩)), Finset.prod_ne_zero_iff.2 fun d o => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at o
    rcases o with rfl | ⟨i, -, s, o, rfl⟩
    · exact Finset.prod_ne_zero_iff.2 fun i _ => n i
    · rw [product_update_split fun i => θ (π z i)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n i) (Finset.prod_ne_zero_iff.1 (k i) s o)
  · rintro x - ⟨_, o, k⟩ r
    obtain ⟨⟨c, T⟩, -, rfl⟩ := Finset.mem_image.1 o
    rw [Finset.prod_ne_zero_iff] at k
    have n := k c (Finset.mem_insert_self _ _)
    choose p a s s0 hs using fun i => m.image (x ∘ update c i) (ne_iff.2 ⟨c i, by simpa using n⟩)
      ⟨_, (T i).2, Finset.prod_ne_zero_iff.2 fun t o => k _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ o⟩))⟩ fun l P q v => (eval_rename _ _ _).symm.trans
      (r l _ q.rename_isHomogeneous fun z b => by
        rw [eval_rename, show (fun c : Fin j → κ => ∏ i, θ (π z i) (c i)) ∘ update c i = (∏ l ∈ Finset.univ.erase i, θ (π z l) (c l)) • θ (π z i) from
          _root_.funext (product_update_split (fun i => θ (π z i)) c i), solution_constraints.hom_preserves_smul q, v _ (h z b i), mul_zero])
    obtain ⟨z, b, rfl⟩ := h' p a
    refine ⟨z, b, x c * (∏ i, s i) / x c ^ j, div_ne_zero (mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => s0 i)) (pow_ne_zero _ n),
      _root_.funext fun d => ?_⟩
    have q := IsHomogeneous.prod Finset.univ _ _ fun i _ => isHomogeneous_X ℂ (update c i (d i))
    rw [Fin.sum_const, smul_eq_mul, mul_one] at q
    have := r _ _ (((isHomogeneous_X ℂ d).mul (isHomogeneous_X_pow c j)).sub ((isHomogeneous_X ℂ c).mul q)) fun z _ => by simp only [map_sub, map_mul, map_pow, map_prod, eval_X, bilinear_rank (fun i => θ (π z i)), sub_self]
    simp only [map_sub, map_mul, map_pow, map_prod, eval_X, sub_eq_zero, show ∀ i, x (update c i (d i)) = s i * θ (π z i) (d i) from
      fun i => congrFun (hs i) _, Finset.prod_mul_distrib] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← this, mul_div_cancel_right₀ _ (pow_ne_zero _ n)]
theorem homogeneous_polynomial_product_extension [Fintype κ] {m : ℕ} {Q : MvPolynomial κ ℂ} {R : MvPolynomial (Fin j → κ) ℂ} (q : Q.IsHomogeneous m) (r : R.IsHomogeneous m) :
    ∃ H : MvPolynomial (Fin (j + 1) → κ) ℂ, H.IsHomogeneous m ∧
      ∀ x x', eval (fun c => x (c 0) * x' (Fin.tail c)) H = eval x Q * eval x' R := by
  obtain ⟨ι, _, c, a, h⟩ := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.product_sum_eval q
  obtain ⟨ι', _, c', a', h'⟩ := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.product_sum_eval r
  obtain ⟨H, k, e⟩ := transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.monomial_sum_is_homogeneous (fun p : ι × ι' => c p.1 * c' p.2) fun p l => (Fin.cons (a p.1 l) (a' p.2 l) : Fin (j + 1) → κ)
  refine ⟨H, k, fun x x' => ?_⟩
  simp only [e, h, h', Fin.cons_zero, Fin.tail_cons, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.prod_mul_distrib, mul_mul_mul_comm]

section
variable (e : Fin j × Fin D.n ≃ Fin E.n)
def reindex_family_via_equiv_structure_transfer_via_reindexing {R : Type} (p : Fin j → vec_2 D.n R) : vec_2 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def product_dimension_structure : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (reindex_family_via_equiv_structure_transfer_via_reindexing e x) *ᵥ reindex_family_via_equiv_structure_transfer_via_reindexing e y = reindex_family_via_equiv_structure_transfer_via_reindexing e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, reindex_family_via_equiv_structure_transfer_via_reindexing e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = reindex_family_via_equiv_structure_transfer_via_reindexing e fun _ => D.y₀
def reindexed_product_function (θ : vec_2 D.n ℝ → κ → ℂ) (z : vec_2 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
theorem block_matrix_apply {R : Type} (p : Fin j → vec_2 D.n R) (i a) : reindex_family_via_equiv_structure_transfer_via_reindexing e p (e (i, a)) = p i a := by simp [reindex_family_via_equiv_structure_transfer_via_reindexing]
theorem reindex_surjective_structure_transfer_via_reindexing {R : Type} (z : vec_2 E.n R) : ∃ p, z = reindex_family_via_equiv_structure_transfer_via_reindexing e p := ⟨fun i a => z (e (i, a)), funext fun k => by simp [reindex_family_via_equiv_structure_transfer_via_reindexing]⟩
theorem reindexed_product_simplification (θ : vec_2 D.n ℝ → κ → ℂ) (p) : reindexed_product_function e θ (reindex_family_via_equiv_structure_transfer_via_reindexing e p) = fun c => ∏ i, θ (p i) (c i) := funext fun c => by simp only [reindexed_product_function, block_matrix_apply]
theorem product_dimension_structure.c (h : product_dimension_structure e) (k l m) : E.L.c k l m = 0 ∨ ∃ a b d, E.L.c k l m = D.L.c a b d := by
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective k
  obtain ⟨⟨i', b⟩, rfl⟩ := e.surjective l
  obtain ⟨⟨i'', d⟩, rfl⟩ := e.surjective m
  have s : ∀ i a, reindex_family_via_equiv_structure_transfer_via_reindexing e (Pi.single i (Pi.single a (1 : ℤ))) = Pi.single (e (i, a)) 1 := fun i a => funext (e.surjective.forall.2 fun p => by
    rw [block_matrix_apply]; simp only [Pi.single_apply, ite_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, ite_and, Pi.zero_apply])
  have t : ∀ {n} (L : structure_alt_jac n) a b d, (ad L ℤ (Pi.single a 1) *ᵥ Pi.single d 1) b = L.c a b d := fun L a b d => by
    simp [ad, Pi.single_apply, -zsmul_eq_mul]
  have := congrFun (h.1 ℤ (Pi.single i (Pi.single a 1)) (Pi.single i'' (Pi.single d 1))) (e (i', b))
  rw [s, s, t, block_matrix_apply] at this
  by_cases o : i' = i
  · by_cases o' : i' = i''
    · exact .inr ⟨a, b, d, by rw [this, ← o, ← o', Pi.single_eq_same, Pi.single_eq_same, t]⟩
    · exact .inl (by rw [this, Pi.single_eq_of_ne o', mulVec_zero]; rfl)
  · exact .inl (by rw [this, Pi.single_eq_of_ne o, L.ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; rfl)
def cons_bit : Fin D.n ⊕ Fin E.n ≃ Fin (j + 1) × Fin D.n where
  toFun := Sum.elim (fun a => (0, a)) fun k => ((e.symm k).1.succ, (e.symm k).2)
  invFun p := Fin.cases (.inl p.2) (fun i => .inr (e (i, p.2))) p.1
  left_inv := by rintro (a | k) <;> simp
  right_inv := by rintro ⟨i, a⟩; cases i using Fin.cases <;> simp
variable (e' : Fin (j + 1) × Fin D.n ≃ Fin E'.n)
theorem reindex_cons_decomposition {R : Type} (p : Fin (j + 1) → vec_2 D.n R) : reindex_family_via_equiv_structure_transfer_via_reindexing e' p = vec_concat ((cons_bit e).trans e') (p 0) (reindex_family_via_equiv_structure_transfer_via_reindexing e (Fin.tail p)) :=
  sum_embedding_ext ((cons_bit e).trans e') (fun _ => by rw [sum_elim_inl_inr]; exact block_matrix_apply _ _ _ _) fun _ => by rw [sum_elim_inl_inr]; exact block_matrix_apply _ _ _ _
theorem reindex_cons_composition {R : Type} (x : vec_2 D.n R) (p) : vec_concat ((cons_bit e).trans e') x (reindex_family_via_equiv_structure_transfer_via_reindexing e p) = reindex_family_via_equiv_structure_transfer_via_reindexing e' (Fin.cons x p) := (reindex_cons_decomposition e e' (Fin.cons x p)).symm
variable {e e'}
theorem product_dimension_structure.prod_card_bound (h : product_dimension_structure e) : transfer_structure_congruence.is_product_embedding ((cons_bit e).trans e') ↔ product_dimension_structure e' := by
  refine ⟨fun k => ⟨fun R _ x y => ?_, fun p => ?_, ?_⟩, fun k => ⟨fun R _ x x' => toLin'.injective (LinearMap.ext fun y => ?_), fun x x' => ?_, ?_⟩⟩
  · rw [reindex_cons_decomposition e, reindex_cons_decomposition e, reindex_cons_decomposition e, product_adjoint_mul_compat k, h.1]; rfl
  · rw [reindex_cons_decomposition e, product_domain_iff k, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [reindex_cons_decomposition e, product_basepoint_eq k, h.2.2]; rfl
  · obtain ⟨y, y', rfl⟩ := sumElimReindex_surjective ((cons_bit e).trans e') y
    obtain ⟨p, rfl⟩ := reindex_surjective_structure_transfer_via_reindexing e x'
    obtain ⟨q, rfl⟩ := reindex_surjective_structure_transfer_via_reindexing e y'
    rw [toLin'_apply, toLin'_apply, block_diag_eq_map, block_diag_mul_vec, indicator_eq_sum, reindex_cons_composition, reindex_cons_composition, k.1, reindex_cons_decomposition e, h.1]; rfl
  · obtain ⟨p, rfl⟩ := reindex_surjective_structure_transfer_via_reindexing e x'
    rw [indicator_eq_sum, reindex_cons_composition, k.2.1, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [k.2.2, reindex_cons_decomposition e, h.2.2]; rfl
end
theorem nat_poly_bound_growth_bound_predicates (D : data_bundle_almost_complex_lattice_automorphic) (j : ℕ) : ∃ (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin j × Fin D.n ≃ Fin E.n), product_dimension_structure e := by
  induction j with
  | zero =>
    have m : (0 : vec_2 0 ℝ) ∈ special_mu_set ⟨Fin.elim0, (·.elim0), (·.elim0)⟩ := ⟨Subsingleton.elim _ _, by convert PosDef.one (n := Fin 0) (R := ℝ); exact Subsingleton.elim _ _⟩
    exact ⟨⟨0, _, 0, m⟩, Equiv.equivOfIsEmpty _ (Fin 0), fun _ _ _ _ => funext (·.elim0),
      fun p => ⟨fun _ => (·.elim0), fun _ => Set.mem_of_eq_of_mem (funext (·.elim0)) (mem_connectedComponentIn m)⟩, funext (·.elim0)⟩
  | succ j ih =>
    obtain ⟨E, e, h⟩ := ih
    obtain ⟨E', ε, k⟩ := prime_span_is_prime D E
    exact ⟨E', (cons_bit e).symm.trans ε, h.prod_card_bound.1 (by rwa [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans])⟩

variable (ch : N.arc_relation_property) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {k M : ℕ} (ad_J_is_idempotent_cubed : 3 ∣ M)
include ch cn lv ad_J_is_idempotent_cubed
theorem action_preserves_membership (triple_y_one_one_y_inv : ∀ m f, D.symplectic_change_of_basis M (k * m) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous m ∧ ∀ y ∈ D.X, f y = eval (θ y) P) (j : ℕ) :
    ∀ (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin j × Fin D.n ≃ Fin E.n), product_dimension_structure e → (∀ i, ∀ g ∈ D.tempered_analytic_functions, (fun z : vec_2 E.n ℝ => g fun a => z (e (i, a))) ∈ E.tempered_analytic_functions) ∧
      (∀ m f, E.symplectic_change_of_basis M (k * m) f → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous m ∧ ∀ z ∈ E.X, f z = eval (reindexed_product_function e θ z) P) ∧
      ∀ p q, reindex_family_via_equiv_structure_transfer_via_reindexing e q ∈ jet_universe_contains_special_set (E.tag_of M) {reindex_family_via_equiv_structure_transfer_via_reindexing e p} ↔ ∀ i, q i ∈ jet_universe_contains_special_set (D.tag_of M) {p i} := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨(·.elim0), fun m f _ => ⟨C (f 0) * X default ^ m, (isHomogeneous_X_pow _ _).C_mul _, fun z _ => by simp [reindexed_product_function, Subsingleton.elim z 0]⟩,
      fun p q => ⟨fun _ => (·.elim0), fun _ => ⟨1, one_mem _, _, rfl, Subsingleton.elim _ _⟩⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := nat_poly_bound_growth_bound_predicates D j
    obtain ⟨a, b, c⟩ := ih E e h
    have h := h.prod_card_bound.2 h'
    refine ⟨fun i g m => ?_, fun m f u => ?_, fun p q => ?_⟩
    · cases i using Fin.cases with
      | zero => exact left_inclusion_preserves_class h ch m
      | succ i => simpa [cons_bit] using right_inclusion_preserves_class h ch (a i g m)
    · obtain ⟨N, Q, R, ho, q⟩ := solution_constraints.interpolation_on_finset D.X E.X θ (reindexed_product_function e θ) (fun p q => f (vec_concat ((cons_bit e).trans e') p q)) m m
        (fun q hq => triple_y_one_one_y_inv _ _ (fiberwise_class_left h ch lv ad_J_is_idempotent_cubed u cn hq)) fun p hp => b _ _ (fiberwise_class_right h ch lv ad_J_is_idempotent_cubed u cn hp)
      choose H h1 h2 using fun i => homogeneous_polynomial_product_extension (ho i).1 (ho i).2
      refine ⟨∑ i, H i, .sum _ _ _ fun i _ => h1 i, fun z o => ?_⟩
      obtain ⟨p, rfl⟩ := reindex_surjective_structure_transfer_via_reindexing e' z
      rw [reindexed_product_simplification, reindex_cons_decomposition e] at *
      rw [show f _ = _ from q _ ((product_domain_iff h _ _).1 o).1 _ ((product_domain_iff h _ _).1 o).2, map_sum]
      simp only [← h2, reindexed_product_simplification, Fin.prod_univ_succ]; rfl
    · rw [reindex_cons_decomposition e, reindex_cons_decomposition e, Fin.forall_fin_succ]
      refine .trans ⟨?_, ?_⟩ (and_congr_right fun _ => c (Fin.tail p) (Fin.tail q))
      · rintro ⟨γ, g, _, rfl, o⟩
        obtain ⟨α, s, β, t, rfl⟩ := (mem_special_subset_iff_pair h lv ad_J_is_idempotent_cubed γ).1 g
        rw [action_pair_decompose, sum_embedding_injective] at o
        exact ⟨⟨α, s, _, rfl, o.1⟩, β, t, _, rfl, o.2⟩
      · rintro ⟨⟨α, s, _, rfl, o⟩, β, t, _, rfl, o'⟩
        exact ⟨_, (mem_special_subset_iff_pair h lv ad_J_is_idempotent_cubed _).2 ⟨α, s, β, t, rfl⟩, _, rfl, by rw [action_pair_decompose, o, o']⟩
theorem vanishing_set_closure (base : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) (m0 : 0 < M) {𝒯} (B : D.Base M θ 𝒯) {e : Fin j × Fin D.n ≃ Fin E.n} (h : product_dimension_structure e) (W) :
    transfer_structure_congruence.compatible_subring_structure E M W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X (theta_specialization (reindexed_product_function e θ)) W := by
  obtain ⟨k, kappa_injective, triple_y_one_one_y_inv⟩ := B.full
  obtain ⟨a, b, c⟩ := action_preserves_membership ch cn lv ad_J_is_idempotent_cubed (fun m f => (triple_y_one_one_y_inv m f).1) j E e h
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 ad_J_is_idempotent_cubed
    obtain ⟨T, hT, rfl⟩ := (weight_ker_subgroup E M _ Θ 𝒮 m0 ad_J_is_idempotent_cubed A W).2 cl
    obtain ⟨l, -, lift_to_zmod_p_pow⟩ := A.full
    have key : ∀ F ∈ T, ∃ G ∈ theta_specialization (reindexed_product_function e θ), ∀ z ∈ E.X, F z = 0 ↔ G z = 0 := fun F hF => by
      obtain ⟨i, P, hP, -, rfl⟩ := hT hF
      obtain ⟨Q, q, s⟩ := b (l * i) (fun u => eval (Θ u) (P ^ k)) (by
        rw [show k * (l * i) = l * (i * k) by ring]; exact (lift_to_zmod_p_pow _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩)
      exact ⟨_, ⟨_, Q, q, fun _ => trivial, rfl⟩, fun z o => by simp only [← s z o, map_pow, pow_eq_zero_iff kappa_injective.ne']⟩
    choose! G hG gb_result using key
    exact ⟨G '' T, by rintro _ ⟨F, a, rfl⟩; exact hG F a, Set.ext fun z => and_congr_right fun o =>
      (forall₂_congr fun F a => gb_result F a z o).trans (by simp)⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F o => ?_, rfl⟩, Set.Subset.antisymm ?_ (bounded_lattice_approximation.subset_of_saturation _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT o
      exact scalar_mult_eval_in_domain (s := reindexed_product_function e θ) (fun d => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition E).prod_mem (t := Finset.univ) fun i _ => a i _ (B.jet_implies (d i)))
        fun _ _ => by simp [reindexed_product_function]) P
    · rintro _ ⟨γ, g, z, ⟨o, t⟩, rfl⟩
      have o' := bounded_lattice_approximation.action_preserves_parabolic (((lv E M).1 γ).1 g).1 o
      refine ⟨o', fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      obtain ⟨p, rfl⟩ := reindex_surjective_structure_transfer_via_reindexing e z
      obtain ⟨q, w⟩ := reindex_surjective_structure_transfer_via_reindexing e (multiplicative_action_instance γ (reindex_family_via_equiv_structure_transfer_via_reindexing e p))
      rw [w] at o' ⊢
      obtain ⟨s, -, hs⟩ := theta_proportionality fun i => (B.sep _ ((h.2.1 p).1 o i) _ ((h.2.1 q).1 o' i)).2
        (let ⟨δ, d, _, x, y⟩ := (c p q).1 ⟨γ, g, _, rfl, w.symm⟩ i; ⟨δ, d, x ▸ y⟩)
      have := t _ hF
      simp only [reindexed_product_simplification] at this ⊢
      rw [hs, solution_constraints.hom_preserves_smul hP, this, mul_zero]
theorem sigma_maps_into_ball (base : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (m0 : 0 < M) (C : D.galois_descent_data_approximation_admissibility) {e : Fin j × Fin D.n ≃ Fin E.n} (h : product_dimension_structure e) :
    (∃ 𝒯, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting E.X (reindexed_product_function e (C.θ M)) 𝒯) ∧ matrix_quadratic_form_bounds.F.homogeneous_span_condition (reindexed_product_function e (C.θ M)) matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C E.X ∧
    (∀ W, transfer_structure_congruence.compatible_subring_structure E M W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X (theta_specialization (reindexed_product_function e (C.θ M))) W) ∧
    ∀ p q, reindex_family_via_equiv_structure_transfer_via_reindexing e q ∈ jet_universe_contains_special_set (E.tag_of M) {reindex_family_via_equiv_structure_transfer_via_reindexing e p} ↔ ∀ i, q i ∈ jet_universe_contains_special_set (D.tag_of M) {p i} := by
  obtain ⟨B, z⟩ := C.base M m0 ad_J_is_idempotent_cubed
  obtain ⟨k, -, triple_y_one_one_y_inv⟩ := B.full
  refine ⟨main_application_U B.model (π := fun (z : vec_2 E.n ℝ) i a => z (e (i, a))) (fun z o => ?_) fun p o => ⟨_, (h.2.1 p).2 o, by simp only [block_matrix_apply]⟩,
    dq _ _ _ _ matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype fun σ s x o => ?_, vanishing_set_closure ch cn lv ad_J_is_idempotent_cubed base weight_ker_subgroup m0 B h,
    (action_preserves_membership ch cn lv ad_J_is_idempotent_cubed (fun m f => (triple_y_one_one_y_inv m f).1) j E e h).2.2⟩
  · obtain ⟨p, rfl⟩ := reindex_surjective_structure_transfer_via_reindexing e z
    simpa only [block_matrix_apply] using (h.2.1 p).1 o
  · obtain ⟨p, rfl⟩ := reindex_surjective_structure_transfer_via_reindexing e x
    obtain ⟨a, b⟩ := C.ex M σ m0 ad_J_is_idempotent_cubed (s _ (mem_algebraicClosure_iff.2 z))
    choose q u m c using fun i => a _ ((h.2.1 p).1 o i)
    refine ⟨reindex_family_via_equiv_structure_transfer_via_reindexing e q, o, (h.2.1 q).2 fun i => (b _ _ _ (m i) (c i)).2.1, ?_⟩
    simp only [reindexed_product_simplification, map_prod]
    exact theta_proportionality (u := fun i l => σ (C.θ M (p i) l)) fun i => (b _ _ _ (m i) (c i)).2.2

end fast_growing_bounds_algebraic.U.matrix_eigenvalue_lattice
