import Proofs.bounded_complex_properties
import Proofs.bounded_predicate_tower

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K.P
open MvPolynomial Finset tower_exp_and_integral_bounds Complex
attribute [local irreducible] power_sum_product_bound

section
variable {K α β γ ι : Type} [Field K] [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] [FiniteDimAlgebraicClosure K γ] {R R' : ℕ} {f : α → β} {T : relation_data_fast_growing_bounds_algebraic K} {t : Finset ι}
theorem mono (h : hermitian_complex_structure K R f) (l : R ≤ R') : hermitian_complex_structure K R' f := fun j => (h j).imp fun _ k => ⟨mv_poly_height_bound_mono k.1 l, k.2⟩
theorem equiv_downward_closing {w w'} {a a' : α} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' :=
  fun P Q p q => h P Q (mv_poly_height_bound_mono p l) (mv_poly_height_bound_mono q l)
theorem equiv_symmetric_approximation_and_algebraic_transfer {w w'} {a a' : α} (h : Eqv T R w a w' a') : Eqv T R w' a' w a := fun P Q p q => (h P Q p q).symm
theorem approx_relation_monotone_approximation_and_algebraic_transfer {S : T.W → α → Prop} (h : invariant_under_equivalence T R S) (l : R ≤ R') : invariant_under_equivalence T R' S := fun _ _ _ _ e => h _ _ _ _ (equiv_downward_closing e l)
theorem co (h : hermitian_complex_structure K R f) (j) : hermitian_complex_structure K R fun a => FiniteDimAlgebraicClosure.e (K := K) (f a) j := fun _ => h j
theorem approx_poly_from_coeff (h : ∀ j, hermitian_complex_structure K R fun a => FiniteDimAlgebraicClosure.e (K := K) (f a) j) : hermitian_complex_structure K R f := fun j => h j ()
theorem approx_poly_identity (l : 1 ≤ R) : hermitian_complex_structure K R fun a : α => a := fun j => ⟨X j, mv_poly_var_height_bound l j, fun _ => (eval_X _).symm⟩
theorem const_nat_is_pred {b : β} (h : coordinate_integrality K R b) : hermitian_complex_structure K R fun _ : α => b := fun j => ⟨C _, constant_polynomial_valuation (h j), fun _ => (eval_C _).symm⟩
theorem rel {f g : α → K} (h : hermitian_complex_structure K R f) (k : hermitian_complex_structure K R g) : invariant_under_equivalence T R fun w a => T.r w (f a) (g a) := fun w a w' a' e r => by
  obtain ⟨⟨P, p, h⟩, Q, q, k⟩ := h (), k ()
  exact (congrArg₂ _ (h a') (k a')).mpr ((e P Q p q).1 ((congrArg₂ _ (h a) (k a)).mp r))
theorem G_sum {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, hermitian_complex_structure K R (f i)) : hermitian_complex_structure K (power_sum_product_bound^[4] R) fun a => ∑ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, valuation_finsum c p, fun a => (sum_congr rfl fun i m => e i m a).trans (map_sum (eval _) _ _).symm⟩
variable (n : card_ge_three_bound K α ≤ R)
include n
theorem prod_2 {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, hermitian_complex_structure K R (f i)) : hermitian_complex_structure K (power_sum_product_bound^[8] R) fun a => ∏ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, product_card_bound_analytic_combinatorics n c p, fun a => (prod_congr rfl fun i m => e i m a).trans (map_prod (eval _) _ _).symm⟩
variable (n' : card_ge_three_bound K β ≤ R) (l : 2 ≤ R) (h : hermitian_complex_structure K R f)
include n' l h
theorem G_bind : ∃ φ : MvPolynomial (FiniteDimAlgebraicClosure.ι K β) K → MvPolynomial (FiniteDimAlgebraicClosure.ι K α) K, ∀ P, (monomial_product_eval_multilinear_expansion_and_weighted_bounds R P → monomial_product_eval_multilinear_expansion_and_weighted_bounds (power_sum_product_bound^[28] R) (φ P)) ∧
    ∀ a, ev (f a) P = ev a (φ P) := by
  choose P p e using h
  exact ⟨bind₁ P, fun Q => ⟨valuation_bind n n' l p, fun a => (congrArg (eval · Q) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm⟩⟩
theorem comp {g : β → γ} (k : hermitian_complex_structure K R g) : hermitian_complex_structure K (power_sum_product_bound^[28] R) fun a => g (f a) := fun j =>
  let ⟨_, u⟩ := G_bind n n' l h; let ⟨P, p, e⟩ := k j; ⟨_, (u P).1 p, fun a => (e _).trans ((u P).2 a)⟩
theorem approx_relation_comp {S : T.W → β → Prop} (k : invariant_under_equivalence T R S) : invariant_under_equivalence T (power_sum_product_bound^[28] R) fun w a => S w (f a) := fun w a w' a' e =>
  let ⟨_, u⟩ := G_bind n n' l h
  k _ _ _ _ fun P Q p q => by simpa only [(u _).2] using e _ _ ((u P).1 p) ((u Q).1 q)
end
theorem computable_binary_composition_computable_function_closure_5 {R : ℕ} (b : growth_param_conditions R) {k : ℕ} (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem map_aeval_2 (K : Type) [Field K] : ranking_property K := fun α β _ _ _ b n n' => ⟨approx_poly_identity (computable_binary_composition_computable_function_closure_5 b), fun j => approx_poly_identity (K := K) (α := α × β) (computable_binary_composition_computable_function_closure_5 b) (Sum.inl j),
  fun j => approx_poly_identity (K := K) (α := α × β) (computable_binary_composition_computable_function_closure_5 b) (Sum.inr j),
  fun _ => const_nat_is_pred, fun _ _ _ _ h k => mono (comp n n' (computable_binary_composition_computable_function_closure_5 b) h k) (iterated_map_bound_bounded_k b), fun _ _ _ c h => ⟨mono (G_sum c h) (iterated_map_bound_bounded_k b),
    mono (prod_2 n c h) (iterated_map_bound_bounded_k b)⟩, fun _ _ _ h k => approx_relation_monotone_approximation_and_algebraic_transfer (approx_relation_comp n n' (computable_binary_composition_computable_function_closure_5 b) h k) (iterated_map_bound_bounded_k b)⟩

theorem algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {R : ℕ} {z : K} (h : vanishing_ideal_cone_geometry R z) : vanishing_ideal_cone_geometry R (φ z) :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩
theorem algebraic_element_reflected {K L : Type} [Field K] [CommRing L] [Nontrivial L] (φ : K →+* L) {R : ℕ} {z : K} (h : vanishing_ideal_cone_geometry R (φ z)) : vanishing_ideal_cone_geometry R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (map_eq_zero φ).1 ((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2)⟩
theorem algebraic_from_power_condition {K : Type} [CommRing K] {R : ℕ} {z : K} (b : growth_param_conditions R) (c : ℕ) (l : c ≤ 16) (h : c * z ^ 4 = 1) : vanishing_ideal_cone_geometry R z := by
  have k : ∀ i, (Polynomial.monomial 4 (c : ℤ) - 1).coeff i = (if 4 = i then (c : ℤ) else 0) - if i = 0 then 1 else 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_one]
  have := computable_binary_composition_computable_function_closure_5 b (k := 20)
  refine ⟨Polynomial.monomial 4 (c : ℤ) - 1, fun e => by simpa [e] using k 0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i u => by
    rw [k, if_neg (by omega), if_neg (by omega), sub_zero], fun i => ?_, by simp [Polynomial.aeval_monomial, h]⟩
  rw [k, abs_le]
  split_ifs <;> omega
section
variable {α ι : Type} [FiniteDimAlgebraicClosure ℝ α] {R : ℕ} (b : growth_param_conditions R)
include b
theorem complex_algebraic_membership {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : coordinate_integrality ℝ (power_sum_product_bound^[8] R) z := fun j => by
  have k : ∀ c : ℂ, 16 * c ^ 4 = 1 → vanishing_ideal_cone_geometry (power_sum_product_bound^[8] R) (z * c + starRingEnd ℂ (z * c)) := fun c u =>
    have := bounded_mul_tower_exp_and_integral_bounds h (algebraic_from_power_condition b 16 le_rfl u) (computable_binary_composition_computable_function_closure_5 b)
    bounded_add_tower_exp_and_integral_bounds this (algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure _ this) ((computable_binary_composition_computable_function_closure_5 b).trans (iterate_tower_exp_ge_identity 4 R))
  refine algebraic_element_reflected ofRealHom ?_
  fin_cases j
  · convert k (1 / 2) (by norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.re = _ by simp; ring)
  · convert k (-I / 2) (by rw [div_pow, neg_pow, I_pow_four]; norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.im = _ by simp; ring)
theorem mvpoly_eval_algebraic {P : MvPolynomial (FiniteDimAlgebraicClosure.ι ℝ α) ℂ} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds R P) : hermitian_complex_structure ℝ (power_sum_product_bound^[8] R) fun a : α => eval (fun i => (FiniteDimAlgebraicClosure.e (K := ℝ) a i : ℂ)) P := fun j => by
  classical
  refine ⟨∑ m ∈ P.support, monomial m (FiniteDimAlgebraicClosure.e (K := ℝ) (P.coeff m) j), ⟨(totalDegree_finsetSum_le fun m u => (totalDegree_monomial_le _ _).trans
    ((le_totalDegree u).trans h.1)).trans (iterate_tower_exp_ge_identity _ _), fun m => ?_⟩, fun a => ?_⟩
  · simp only [coeff_sum, coeff_monomial, sum_ite_eq']
    split_ifs
    exacts [complex_algebraic_membership b (h.2 m) j, zero_bounded_tower_exp_and_integral_bounds ((computable_binary_composition_computable_function_closure_5 b).trans (iterate_tower_exp_ge_identity _ _))]
  · simp only [ev, map_sum, eval_monomial]
    rw [eval_eq]
    simp only [← ofReal_pow, ← ofReal_prod]
    fin_cases j
    exacts [(re_sum _ _).trans (sum_congr rfl fun _ _ => re_mul_ofReal _ _), (im_sum _ _).trans (sum_congr rfl fun _ _ => im_mul_ofReal _ _)]
variable (n : card_ge_three_bound ℝ α ≤ R)
include n
theorem toC {f : α → ℂ} (h : hermitian_complex_structure ℝ R f) : ∃ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds (power_sum_product_bound^[12] R) P ∧ ∀ a, f a = eval (fun i => (FiniteDimAlgebraicClosure.e (K := ℝ) a i : ℂ)) P := by
  choose P p e using h
  have k : ∀ j, monomial_product_eval_multilinear_expansion_and_weighted_bounds R (map ofRealHom (P j)) := fun j => ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p j).1, fun m =>
    (coeff_map ofRealHom _ m).symm ▸ algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure _ ((p j).2 m)⟩
  refine ⟨∑ j : Fin 2, map ofRealHom (P j) * C (I ^ j.1), valuation_finsum (R := power_sum_product_bound^[8] R) ((computable_binary_composition_computable_function_closure_5 b (k := 2)).trans (iterate_tower_exp_ge_identity 8 R)) fun j _ => mv_poly_height_bound_mul n (k j)
    (constant_polynomial_valuation (algebraic_from_power_condition b 1 (by omega) (by rw [← pow_mul, mul_comm j.1, pow_mul]; simp))) (computable_binary_composition_computable_function_closure_5 b), fun a => ?_⟩
  have u : ∀ j, eval (fun i => (FiniteDimAlgebraicClosure.e (K := ℝ) a i : ℂ)) (map ofRealHom (P j)) = (FiniteDimAlgebraicClosure.e (K := ℝ) (f a) j : ℂ) := fun j => by
    rw [e, eval_map]; exact (eval₂_comp ofRealHom _ _).symm
  rw [Fin.sum_univ_two, map_add, map_mul, map_mul, u, u, eval_C, eval_C]
  exact (re_add_im (f a)).symm.trans (congrArg₂ _ (mul_one _).symm (congrArg _ (pow_one _).symm))
theorem finite_product_algebraic {t : Finset ι} {f : ι → α → ℂ} (c : t.card ≤ R) (h : ∀ i ∈ t, hermitian_complex_structure ℝ R (f i)) :
    hermitian_complex_structure ℝ (power_sum_product_bound^[28] R) fun a => ∏ i ∈ t, f i a := by
  choose! P p e using fun i m => toC b n (h i m)
  simpa only [map_prod, ← Function.iterate_add_apply, fun a => prod_congr rfl fun i m => e i m a] using
    mvpoly_eval_algebraic (b.trans ((iterate_tower_exp_ge_identity 12 R).trans (iterate_tower_exp_ge_identity 8 _))) (product_card_bound_analytic_combinatorics (n.trans (iterate_tower_exp_ge_identity 12 R)) (c.trans (iterate_tower_exp_ge_identity 12 R)) p)
end
class compatible_complex_real_algebra_structure (α : Type) [FiniteDimAlgebraicClosure ℂ α] [FiniteDimAlgebraicClosure ℝ α] : Prop where
  a : ∀ j b, ∃ j', ∀ x : α, FiniteDimAlgebraicClosure.e (K := ℝ) (FiniteDimAlgebraicClosure.e (K := ℂ) x j) b = FiniteDimAlgebraicClosure.e (K := ℝ) x j'
  b : ∀ j', ∃ j b, ∀ x : α, FiniteDimAlgebraicClosure.e (K := ℝ) (FiniteDimAlgebraicClosure.e (K := ℂ) x j) b = FiniteDimAlgebraicClosure.e (K := ℝ) x j'
section
variable {α β σ τ : Type} [FiniteDimAlgebraicClosure ℂ α] [FiniteDimAlgebraicClosure ℝ α] [u : compatible_complex_real_algebra_structure α] [Fintype σ] [Fintype τ] {R : ℕ}
instance : compatible_complex_real_algebra_structure ℂ := ⟨fun _ b => ⟨b, fun _ => rfl⟩, fun b => ⟨(), b, fun _ => rfl⟩⟩
instance : compatible_complex_real_algebra_structure Unit := ⟨(·.elim), (·.elim)⟩
instance [FiniteDimAlgebraicClosure ℂ β] [FiniteDimAlgebraicClosure ℝ β] [v : compatible_complex_real_algebra_structure β] : compatible_complex_real_algebra_structure (α × β) := ⟨Sum.rec (fun j b => (u.a j b).elim fun k e => ⟨.inl k, (e ·.1)⟩) fun j b => (v.a j b).elim fun k e => ⟨.inr k, (e ·.2)⟩,
  Sum.rec (fun k => let ⟨j, b, e⟩ := u.b k; ⟨.inl j, b, (e ·.1)⟩) fun k => let ⟨j, b, e⟩ := v.b k; ⟨.inr j, b, (e ·.2)⟩⟩
instance : compatible_complex_real_algebra_structure (σ → α) := ⟨fun j b => (u.a j.2 b).elim fun k e => ⟨(j.1, k), fun x => e (x j.1)⟩,
  fun k => let ⟨j, b, e⟩ := u.b k.2; ⟨(k.1, j), b, fun x => e (x k.1)⟩⟩
instance : compatible_complex_real_algebra_structure (Matrix σ τ α) := inferInstanceAs (compatible_complex_real_algebra_structure (σ → τ → α))
variable (b : growth_param_conditions R) (n' : card_ge_three_bound ℂ α ≤ R) (n : card_ge_three_bound ℝ α ≤ R)
include b n n'
theorem mvpoly_ev_algebraic {P : MvPolynomial (FiniteDimAlgebraicClosure.ι ℂ α) ℂ} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds R P) : hermitian_complex_structure ℝ (power_sum_product_bound^[48] R) fun a : α => ev a P := by
  choose Q q e using fun j => toC b n (f := fun a : α => FiniteDimAlgebraicClosure.e (K := ℂ) a j) fun c => (u.a j c).elim fun k e =>
    ⟨X k, mv_poly_var_height_bound (computable_binary_composition_computable_function_closure_5 b) k, fun a => (e a).trans (eval_X _).symm⟩
  have l := iterate_tower_exp_ge_identity 12 R
  exact (congrArg _ (_root_.funext fun a => (congrArg (eval · P) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm)).mpr
    (mvpoly_eval_algebraic (b.trans (l.trans (iterate_tower_exp_ge_identity 28 _))) (valuation_bind (n.trans l) (n'.trans l) ((computable_binary_composition_computable_function_closure_5 b).trans l) q (mv_poly_height_bound_mono h l)))
theorem approximation_from_matrix_structure_homogeneous_approximation_4 [FiniteDimAlgebraicClosure ℂ β] [FiniteDimAlgebraicClosure ℝ β] [v : compatible_complex_real_algebra_structure β] {f : α → β} (h : hermitian_complex_structure ℂ R f) : hermitian_complex_structure ℝ (power_sum_product_bound^[48] R) f := fun k =>
  let ⟨j, c, e⟩ := v.b k; let ⟨_, p, q⟩ := h j
  (mvpoly_ev_algebraic b n' n p c).imp fun _ r => ⟨r.1, fun a => ((e _).symm.trans (congrArg (FiniteDimAlgebraicClosure.e (K := ℝ) · c) (q a))).trans (r.2 a)⟩
theorem set_algebraic_closure {S : α → Prop} (h : complex_invariance R S) : structure_compatibility_and_submodule_decomposition (power_sum_product_bound^[48] R) S := fun _ a _ a' e => h () a () a' fun P Q p q => by
  have k : ∀ {a a' : α}, Eqv theta_series_sum_theta_series_lie_algebra (power_sum_product_bound^[48] R) () a () a' → ev a P = ev a Q → ev a' P = ev a' Q := fun e r => (FiniteDimAlgebraicClosure.e (K := ℝ)).injective
    (_root_.funext fun c => le_antisymm (rel (T := theta_series_sum_theta_series_lie_algebra) (co (mvpoly_ev_algebraic b n' n p) c) (co (mvpoly_ev_algebraic b n' n q) c) _ _ _ _ e (congrArg (FiniteDimAlgebraicClosure.e · c) r).le)
      (rel (T := theta_series_sum_theta_series_lie_algebra) (co (mvpoly_ev_algebraic b n' n q) c) (co (mvpoly_ev_algebraic b n' n p) c) _ _ _ _ e (congrArg (FiniteDimAlgebraicClosure.e · c) r).ge))
  exact ⟨k e, k (equiv_symmetric_approximation_and_algebraic_transfer e)⟩
end
theorem constant_algebraic_predicate {α : Type} [FiniteDimAlgebraicClosure ℂ α] {R : ℕ} (b : growth_param_conditions R) (n' : card_ge_three_bound ℂ α ≤ R) {S : α → Prop} (h : complex_invariance R S) : valuation_invariance (power_sum_product_bound^[12] R) fun _ => S := fun O a O' a' e => h () a () a' fun P Q p q => by
  have l := iterate_tower_exp_ge_identity 8 R
  have k : monomial_product_eval_multilinear_expansion_and_weighted_bounds (power_sum_product_bound^[4] (power_sum_product_bound^[8] R)) (∑ i, cond i P (C ((-1 : ℤ) : ℂ) * Q)) := valuation_finsum ((computable_binary_composition_computable_function_closure_5 b (k := 2)).trans l)
    fun | true, _ => mv_poly_height_bound_mono p l | false, _ => mv_poly_height_bound_mul n' (constant_polynomial_valuation (int_abs_le_implies_bounded (by simpa using computable_binary_composition_computable_function_closure_5 b (k := 1)) (computable_binary_composition_computable_function_closure_5 b))) q (computable_binary_composition_computable_function_closure_5 b)
  have := e _ _ k (constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds ((computable_binary_composition_computable_function_closure_5 b).trans (iterate_tower_exp_ge_identity 12 R))))
  simpa [valuation_subring_relation, base_scale_factor, ev, add_neg_eq_zero] using this
theorem zmod_matrix_is_integer_lift : auxiliary_data_reduction := fun σ _ R S b n h => by
  have n' : card_ge_three_bound ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  refine ⟨approx_relation_monotone_approximation_and_algebraic_transfer (set_algebraic_closure (b.trans (k_le_two_r_pow_k R)) (n'.trans (k_le_two_r_pow_k R)) ((Fintype.card_prod σ (Fin 2)).trans_le (valuation_mul_mono n (computable_binary_composition_computable_function_closure_5 b (k := 2))))
    (approx_relation_monotone_approximation_and_algebraic_transfer h (k_le_two_r_pow_k R))) (iterated_map_bound_bounded_k (k := 49) b), approx_relation_monotone_approximation_and_algebraic_transfer (constant_algebraic_predicate b n' h) (iterated_map_bound_bounded_k b), fun τ f x => h () x () _ fun P Q p q => ?_⟩
  have k : ∀ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds R P → ev (τ ∘ x) P = τ (ev x P) := fun P p => by
    simp only [ev, eval_eq, map_sum, map_mul, map_prod, map_pow, f _ (p.2 _)]; rfl
  rw [k P p, k Q q]
  exact τ.injective.eq_iff.symm
theorem bound_A_monotone (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem exists_submatrix_one_basis (leaf_2 : tensor_ranking_instance_1) (root_of_mapped_polynomial : bounded_field_operations) : submodule_span_by_small_degree := fun σ _ R U b n h => by
  classical
  have n' : card_ge_three_bound ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  have snoc_extend : hermitian_complex_structure ℂ R (Prod.snd : Unit × (σ → ℂ) → _) := fun j => approx_poly_identity (K := ℂ) (α := Unit × (σ → ℂ)) (computable_binary_composition_computable_function_closure_5 b) (Sum.inr j)
  have approx_of_leq_R : ∀ i (c : ℤ), |c| ≤ 1 → complex_invariance (A 1 R) fun p : Unit × (σ → ℂ) => p.2 i = c := fun i c u => approx_relation_monotone_approximation_and_algebraic_transfer (rel (T := base_scale_factor) (co snoc_extend (i, ()))
    (const_nat_is_pred fun _ => int_abs_le_implies_bounded (u.trans (by exact_mod_cast computable_binary_composition_computable_function_closure_5 b (k := 1))) (computable_binary_composition_computable_function_closure_5 b))) (bound_A_monotone 1 R)
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun _ k => k.1)
  induction hs : (univ.filter (x · ≠ 0)) using Finset.strongInduction generalizing x with | _ s ih
  obtain rfl | z := em (x = 0)
  · exact zero_mem _
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨u, v, w⟩, r⟩ := (leaf_2 Unit (σ → ℂ) _ (b.trans (bound_A_monotone 1 R)) (Nat.zero_le _) (n'.trans (bound_A_monotone 1 R))
    (fun _ p => p.2 ∈ U ∧ p.2 i = (1 : ℤ) ∧ ∀ j, x j = 0 → p.2 j = (0 : ℤ)) (fun _ _ _ _ e k => ⟨approx_relation_monotone_approximation_and_algebraic_transfer (approx_relation_comp
      ((Fintype.card_sum (α := Empty)).trans_le ((zero_add _).trans_le n')) n' (computable_binary_composition_computable_function_closure_5 b) snoc_extend h) (iterated_map_bound_bounded_k b) _ _ _ _ e k.1,
      approx_of_leq_R i 1 le_rfl _ _ _ _ e k.2.1, fun j o => approx_of_leq_R j 0 zero_le_one _ _ _ _ e (k.2.2 j o)⟩) () () ((x i)⁻¹ • x)
        ⟨U.smul_mem _ m, by simpa using inv_mul_cancel₀ z, fun j o => by simp [o]⟩).1
  have l := (bound_A_monotone 1 R).trans (bound_A_monotone 2 _)
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ (hs ▸ (ssubset_iff_of_subset fun j o => ?_).2 ⟨i, by simpa using z, by simp [show y i = _ from v]⟩) _
    (sub_mem m (U.smul_mem _ u)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun j => predicate_monotone_in_R_tower_exp_and_integral_bounds
      (root_of_mapped_polynomial.1 Unit _ _ (b.trans l) (Nat.zero_le _) (n'.trans l) () y (·.elim) r j) (bound_A_monotone 1 _)⟩))
  exact mem_filter.2 ⟨mem_univ j, fun k => (mem_filter.1 o).2 (by simp [k, show y j = _ from w j k])⟩

end fast_growing_bounds_algebraic.K.P
