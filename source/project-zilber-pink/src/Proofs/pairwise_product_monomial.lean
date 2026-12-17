import Proofs.automorphic_transfer_hypotheses_3
import Proofs.function_class_preservation
import Proofs.monomial_subfield_independence

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open Finsupp (degree mapDomain)
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (ring_like_structure_on_relation theta_specialization)
open theta_series_lie_algebra.C (monomial_to_poly monomial_eval_mul_symmetric_algebra_coefficients monomial_eval_map_domain eval_monomial_symmetric_algebra_coefficients min_gap_nnreal)
variable {A A' κ κ' ι : Type} {X W : Set A}

abbrev top_level_sigma_equals_base (a : κ → ℂ) (b : ι → ℂ) (i : κ × ι) : ℂ := a i.1 * b i.2
theorem univariate_slice_nonzero {a : κ → ℂ} {b : ι → ℂ} (u : a ≠ 0) (v : b ≠ 0) : top_level_sigma_equals_base a b ≠ 0 :=
  let ⟨i, u⟩ := Function.ne_iff.1 u
  let ⟨j, v⟩ := Function.ne_iff.1 v
  Function.ne_iff.2 ⟨(i, j), mul_ne_zero u v⟩
theorem pairwise_product_proportional_integrality_embedding_bounded {a a' : κ → ℂ} {b b' : ι → ℂ} : valid_params_probabilistic_independence_bounds a a' → valid_params_probabilistic_independence_bounds b b' → valid_params_probabilistic_independence_bounds (top_level_sigma_equals_base a b) (top_level_sigma_equals_base a' b') := by
  rintro ⟨s, u, rfl⟩ ⟨t, v, rfl⟩
  exact ⟨s * t, mul_ne_zero u v, funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem pairwise_product_ratio_in_subfield {K : Subfield ℂ} {a : κ → ℂ} {b : ι → ℂ} (u : ∀ i j, a i / a j ∈ K) (v : ∀ i j, b i / b j ∈ K) (i j) :
    top_level_sigma_equals_base a b i / top_level_sigma_equals_base a b j ∈ K := by
  rw [top_level_sigma_equals_base, top_level_sigma_equals_base, mul_div_mul_comm]
  exact mul_mem (u _ _) (v _ _)
theorem monomial_factorization_pairwise (a : κ → ℂ) (b : ι → ℂ) (d : κ × ι →₀ ℕ) :
    monomial_to_poly (top_level_sigma_equals_base a b) d = monomial_to_poly a (mapDomain Prod.fst d) * monomial_to_poly b (mapDomain Prod.snd d) := by rw [monomial_eval_map_domain, monomial_eval_map_domain, ← monomial_eval_mul_symmetric_algebra_coefficients]
theorem map_domain_degree_preserved (f : κ → ι) (d : κ →₀ ℕ) : degree (mapDomain f d) = degree d := by
  induction d using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add a b u v => rw [Finsupp.mapDomain_add, map_add, map_add, u, v]
  | single k e => simp
theorem mv_poly_monomial_degree_bound {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {d} (a : d ∈ P.support) : degree d = n :=
  by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n)
theorem separation_iff_pointwise {θ : A → κ → ℂ} : ring_like_structure_on_relation X (theta_specialization θ) W ↔ W ⊆ X ∧ ∀ p ∈ X, p ∉ W →
    ∃ (n : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous n ∧ (∀ q ∈ W, eval (θ q) P = 0) ∧ eval (θ p) P ≠ 0 := by
  refine ⟨?_, fun ⟨s, h⟩ => ⟨{f ∈ theta_specialization θ | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun f a => a.2 q m⟩)
    fun p m => by_contra fun n => let ⟨k, P, a, b, c⟩ := h p m.1 n; c (m.2 _ ⟨⟨k, P, a, fun _ => trivial, rfl⟩, b⟩)⟩⟩
  rintro ⟨T, s, rfl⟩
  refine ⟨fun _ h => h.1, fun p m n => by_contra fun c => n ⟨m, fun f a => by_contra fun z => c ?_⟩⟩
  obtain ⟨k, P, u, -, rfl⟩ := s a
  exact ⟨k, P, u, fun q h => h.2 _ a, z⟩
theorem project_all {X' S : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} (c : ring_like_structure_on_relation X' (theta_specialization θ') S) (J : A → A') (f : κ' → κ) (s : W ⊆ X)
    (h : ∀ p ∈ X, J p ∈ X' ∧ (∀ i, θ p (f i) = θ' (J p) i) ∧ (p ∈ W ↔ J p ∈ S)) : ring_like_structure_on_relation X (theta_specialization θ) W := separation_iff_pointwise.2 ⟨s, fun p m n => by
  obtain ⟨k, P, u, v, w⟩ := (separation_iff_pointwise.1 c).2 _ (h p m).1 (mt (h p m).2.2.2 n)
  have e : ∀ q ∈ X, eval (θ q) (rename f P) = eval (θ' (J q)) P := fun q a =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext (h q a).2.1))
  exact ⟨k, _, u.rename_isHomogeneous, fun q a => (e q (s a)).trans (v _ ((h q (s a)).2.2.1 a)), (e p m).trans_ne w⟩⟩
theorem separation_reindex {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (c : ring_like_structure_on_relation X (theta_specialization θ') W) (f : κ' → κ) (h : ∀ p i, θ p (f i) = θ' p i) :
    ring_like_structure_on_relation X (theta_specialization θ) W := project_all c id f (separation_iff_pointwise.1 c).1 fun p m => ⟨m, h p, Iff.rfl⟩
theorem pad_prefix {τ : Type} (s : Finset τ) (Q : τ → MvPolynomial κ ℂ) (R : τ → MvPolynomial ι ℂ) {m n : ℕ}
    (h : ∀ t ∈ s, (Q t).IsHomogeneous m ∧ (R t).IsHomogeneous n) (i : κ) (j : ι) : ∃ G : MvPolynomial (κ × ι) ℂ,
    G.IsHomogeneous (m + n) ∧ ∀ a b, eval (top_level_sigma_equals_base a b) G = b j ^ m * a i ^ n * ∑ t ∈ s, eval a (Q t) * eval b (R t) := by
  refine ⟨∑ t ∈ s, rename (·, j) (Q t) * rename (i, ·) (R t), IsHomogeneous.sum _ _ _ fun t a =>
    (h t a).1.rename_isHomogeneous.mul (h t a).2.rename_isHomogeneous, fun a b => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t u => ?_
  rw [map_mul, eval_rename, eval_rename, show (top_level_sigma_equals_base a b ∘ (·, j)) = b j • a from funext fun _ => mul_comm _ _,
    show (top_level_sigma_equals_base a b ∘ (i, ·)) = a i • b from rfl, solution_constraints.hom_preserves_smul (h t u).1, solution_constraints.hom_preserves_smul (h t u).2]
  ring
theorem sub_2 (φ : A → κ → ℂ) {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ} (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → φ' p ≠ 0 ∧ ψ p ≠ 0 ∧
    ∃ (t : Finset (κ × ι →₀ ℕ)) (c : (κ × ι →₀ ℕ) → ℂ) (n m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ (∀ d ∈ t, degree d = n ∧
      ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * monomial_to_poly (φ q) (mapDomain Prod.fst d)) ∧
      (∀ q ∈ W, ∑ d ∈ t, c d * monomial_to_poly (top_level_sigma_equals_base (φ q) (ψ q)) d = 0) ∧ ∑ d ∈ t, c d * monomial_to_poly (top_level_sigma_equals_base (φ p) (ψ p)) d ≠ 0) :
    ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (φ' p) (ψ p)) W := separation_iff_pointwise.2 ⟨s, fun p a b => by
  obtain ⟨u, v, t, c, n, m, μ, m0, k, z, z0⟩ := h p a b
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  choose! k Q hQ modular_e4 using k
  obtain ⟨G, hG, e⟩ := pad_prefix t Q (fun d => monomial (mapDomain Prod.snd d) (c d))
    (fun d a => ⟨hQ d a, isHomogeneous_monomial _ ((map_domain_degree_preserved _ d).trans (k d a))⟩) i j
  have e' : ∀ q ∈ X, eval (top_level_sigma_equals_base (φ' q) (ψ q)) G = ψ q j ^ m * φ' q i ^ n * (μ q * ∑ d ∈ t, c d * monomial_to_poly (top_level_sigma_equals_base (φ q) (ψ q)) d) := fun q a => by
    rw [e, Finset.mul_sum _ _ (μ q)]
    exact congrArg _ (Finset.sum_congr rfl fun d b => by rw [modular_e4 d b q a, eval_monomial_symmetric_algebra_coefficients, monomial_factorization_pairwise]; ring)
  exact ⟨_, G, hG, fun q w => by rw [e' q (s w), z q w, mul_zero, mul_zero],
    (e' p a).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) (mul_ne_zero m0 z0))⟩⟩
theorem eval_as_sum_monomials (y : κ → ℂ) (P : MvPolynomial κ ℂ) : eval y P = ∑ d ∈ P.support, P.coeff d * monomial_to_poly y d := eval_eq _ _

theorem hensel_lemma_style (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle) (bound_iterated : theta_series_lie_algebra.germ_valuation_axioms) {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (t : A → triplet_structure (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ theta_series_lie_algebra.extended_siegel_domain g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (theta_series_lie_algebra.co M (t p)) (ψ p)) W) : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (D.θ (t p)) (ψ p)) W := by
  classical
  obtain ⟨s, c⟩ := separation_iff_pointwise.1 c
  refine sub_2 (fun p => theta_series_lie_algebra.co M (t p)) s fun p a b => ⟨D.model.ne _ (ht p a).1, (ht p a).2, ?_⟩
  obtain ⟨n, P, hP, z, z0⟩ := c p a b
  rw [eval_as_sum_monomials, ← Finset.sum_fiberwise_of_maps_to fun d => Finset.mem_image_of_mem fun d => min_gap_nnreal 𝔲 (mapDomain Prod.fst d)] at z0
  obtain ⟨f, auxiliary_complex_matrix_G_result, z0⟩ := Finset.exists_ne_zero_of_sum_ne_zero z0
  obtain ⟨δ, m, n0, hj⟩ := D.gen _ (ht p a).1 ((P.support.filter fun d => min_gap_nnreal 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => theta_series_lie_algebra.C.equal_degree_and_hom_implies_equivalence (by rw [map_domain_degree_preserved, map_domain_degree_preserved, mv_poly_monomial_degree_bound hP u.1, mv_poly_monomial_degree_bound hP u'.1]) (u.2.trans u'.2.symm))
  refine ⟨_, _, n, m, fun q => monomial_to_poly (theta_series_lie_algebra.co M (t q)) δ, theta_series_lie_algebra.C.monomial_eval_ne_zero_iff.2 n0, fun d u => ⟨mv_poly_monomial_degree_bound hP (Finset.mem_filter.1 u).1, ?_⟩,
    fun q w => theta_series_lie_algebra.C.homogeneous_multivariate_integer_lift _ _ _ (fun S => ?_) f auxiliary_complex_matrix_G_result, z0⟩
  · obtain ⟨j, hj⟩ := hj _ (Finset.mem_image_of_mem _ u)
    refine ⟨∏ i, .X (j i), by
      simpa using IsHomogeneous.prod Finset.univ (fun i => .X (j i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, fun q _ => ?_⟩
    rw [mul_comm, ← theta_series_lie_algebra.C.S_multiplicative, hj, theta_series_lie_algebra.C.monomial_eval_finset_sum, map_prod]
    simp only [eval_X]; rfl
  · have m := (ht q (s w)).1
    obtain ⟨q', w', e1, e2⟩ := st q w _ ((theta_series_lie_algebra.C.orbit_under_symmetric_subspace l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
    rw [← z q' w', eval_as_sum_monomials, e1, e2]
    exact Finset.sum_congr rfl fun d _ => by
      rw [monomial_factorization_pairwise, monomial_factorization_pairwise, theta_series_lie_algebra.C.weight_function_shift_multiplicative l bound_iterated m (theta_series_lie_algebra.C.symm_from_span_membership D.symm S.toAdd.2), mul_assoc, mul_assoc (matrix_quadratic_form_bounds.ex _), mul_comm (_ * _)]; rfl

theorem separation_via_direct_sum_decomposition (x : full_theorem_hypotheses) {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : is_product_embedding e) {M : ℕ} (ad_J_is_idempotent_cubed : 3 ∣ M) {κ₂ : Type} [Fintype κ]
    [Fintype κ'] [Fintype κ₂] {θ : vec_2 D.n ℝ → κ → ℂ} {θ' : vec_2 D'.n ℝ → κ' → ℂ} {Θ : vec_2 E.n ℝ → κ₂ → ℂ} {𝒯 hl_bound 𝒮} (B : D.Base M θ 𝒯)
    (B' : D'.Base M θ' hl_bound) (B₂ : E.Base M Θ 𝒮) (y : A → vec_2 D.n ℝ) (y' : A → vec_2 D'.n ℝ) {ψ : A → ι → ℂ}
    (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D'.X ∧ ψ p ≠ 0) (c : ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (Θ (vec_concat e (y p) (y' p))) (ψ p)) W) :
    ring_like_structure_on_relation X (theta_specialization fun p => top_level_sigma_equals_base (top_level_sigma_equals_base (θ (y p)) (θ' (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := separation_iff_pointwise.1 c
  obtain ⟨k, kappa_injective, triple_y_one_one_y_inv⟩ := B.full
  obtain ⟨k', n_drop_first_var, finite_step_range⟩ := B'.full
  obtain ⟨l, -, lift_to_zmod_p_pow⟩ := B₂.full
  refine sub_2 (fun p => Θ (vec_concat e (y p) (y' p))) s fun p a b => ?_
  have u := B.model.ne _ (hy p a).1
  have u' := B'.model.ne _ (hy p a).2.1
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  obtain ⟨i, v⟩ := Function.ne_iff.1 u
  obtain ⟨i', v'⟩ := Function.ne_iff.1 u'
  refine ⟨univariate_slice_nonzero u u', (hy p a).2.2, (P ^ (k * k')).support, fun d => (P ^ (k * k')).coeff d, j * (k * k'), l * j * k' + l * j * k,
    fun q => θ' (y' q) i' ^ (l * j * k') * θ (y q) i ^ (l * j * k), mul_ne_zero (pow_ne_zero _ v') (pow_ne_zero _ v),
    fun d w => ⟨mv_poly_monomial_degree_bound (hP.pow _) w, ?_⟩, fun q w => by rw [← eval_as_sum_monomials, map_pow, z q w, zero_pow (mul_pos kappa_injective n_drop_first_var).ne'],
    by rw [← eval_as_sum_monomials, map_pow]; exact pow_ne_zero _ z0⟩
  have f1 : E.symplectic_change_of_basis M (l * (j * (k * k'))) fun u => monomial_to_poly (Θ u) (mapDomain Prod.fst d) := (lift_to_zmod_p_pow _ _).2 ⟨_, isHomogeneous_monomial 1
    ((map_domain_degree_preserved _ d).trans (mv_poly_monomial_degree_bound (hP.pow _) w)), fun _ _ => by rw [eval_monomial_symmetric_algebra_coefficients, one_mul]⟩
  have f2 := f1
  rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
  rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
  obtain ⟨N, Q, R, ho, q⟩ := solution_constraints.interpolation_on_finset D.X D'.X θ θ' (fun p q => monomial_to_poly (Θ (vec_concat e p q)) (mapDomain Prod.fst d)) _ _
    (fun q hq => (triple_y_one_one_y_inv _ _).1 (fiberwise_class_left h x.ch x.lv ad_J_is_idempotent_cubed f1 x.cone hq)) fun p hp => (finite_step_range _ _).1 (fiberwise_class_right h x.ch x.lv ad_J_is_idempotent_cubed f2 x.cone hp)
  obtain ⟨G, hG, gb_result⟩ := pad_prefix Finset.univ Q R (fun t _ => ho t) i i'
  exact ⟨G, hG, fun t w => (gb_result _ _).trans (congrArg _ (q _ (hy t w).1 _ (hy t w).2.1).symm)⟩
end automorphic_transfer_framework.T
