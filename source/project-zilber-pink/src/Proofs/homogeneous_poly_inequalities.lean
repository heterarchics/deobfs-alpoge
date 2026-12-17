import Proofs.homogeneous_vanishing_lattice

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition
open Matrix Complex Set Filter Topology MvPolynomial Metric almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {κ κ' : Type} {M k j : ℕ} {Λ : Subgroup (gl_int D.n)} {Λ' : Subgroup (gl_int D'.n)}

theorem product_sum_eval [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
    (a : ι → Fin j → κ), ∀ x, eval x P = ∑ i, c i * ∏ l, x (a i l) := by
  have e : ∀ d : P.support, (Σ i, Fin (d.1 i)) ≃ Fin j := fun d => Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finsupp.degree_eq_sum]
    exact by_contra fun z => (mem_support_iff.1 d.2) (h.coeff_eq_zero z))
  refine ⟨P.support, inferInstance, fun d => P.coeff d, fun d l => ((e d).symm l).1, fun x => ?_⟩
  rw [eval_eq', ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun d _ => congrArg _ (((e d).symm.prod_comp fun p => x p.1).trans ?_).symm
  simp [Fintype.prod_sigma]
theorem monomial_sum_is_homogeneous {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Fin j → κ) : ∃ H : MvPolynomial κ ℂ, H.IsHomogeneous j ∧
    ∀ x, eval x H = ∑ i, c i * ∏ l, x (a i l) :=
  ⟨∑ i, C (c i) * ∏ l, X (a i l), IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ (fun l => X (a i l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _) _,
    fun x => by simp⟩
theorem property_C_monotone [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖eval x P‖ ≤ C * ‖x‖ ^ j := by
  obtain ⟨ι, _, c, a, e⟩ := product_sum_eval h
  refine ⟨∑ i, ‖c i‖ + 1, by positivity, fun x => ?_⟩
  rw [e, add_mul, Finset.sum_mul]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (le_add_of_nonneg_right (by positivity))
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left ((show ∏ l, ‖x (a i l)‖ ≤ ∏ _l : Fin j, ‖x‖ by
    gcongr with l; exact norm_le_pi_norm x _).trans_eq (by simp)) (norm_nonneg _)
theorem max_bound_bounded_arithmetic_instances_3_2 [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem scaling_factor_existence {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (index_three : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 index_three (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem dvd_map {ε A B p q C : ℝ} (c0 : 0 < C) (index_three : 0 < B) (p0 : 0 ≤ p) (h : ε * (A * B) ≤ p * q) (hq : q ≤ C * B) :
    ε / C * A ≤ p := by
  rw [div_mul_eq_mul_div, div_le_iff₀ c0]
  exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hq p0]) index_three
theorem theta_proportionality {x y : κ → ℂ} {g g' s : ℂ} (x0 : x ≠ 0) (g_at_base : g ≠ 0) (s0 : s ≠ 0) (h : ∀ i, y i * g' = s * (x i * g)) :
    valid_params_probabilistic_independence_bounds x y := by
  have : g' ≠ 0 := fun z => x0 (_root_.funext fun i => by simpa [z, s0, g_at_base] using (h i).symm)
  refine ⟨s * g / g', div_ne_zero (mul_ne_zero s0 g_at_base) this, _root_.funext fun i => ?_⟩
  show y i = s * g / g' * x i
  rw [div_mul_eq_mul_div, eq_div_iff this, h]
  ring
theorem coeff_is_integral {f : ℂ → κ → ℂ} (g : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ g 0)
    (g_at_base : g 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * g t) 0 = s * (f 0 i * g 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv g 0 / g 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * g 0 + f 0 i * deriv g 0 = s * (f 0 i * g 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ g_at_base ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv g 0) g_at_base
theorem composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates {y f} (a : D.is_good_embedding_p_adic_galois_framework y) (h : D.smooth_decay_condition f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem matrix_map_subtype {e : ℕ} (x : κ → ℂ) (i c : κ) : ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * x c ^ e := by
  simp [Fin.prod_univ_succ]

variable [Fintype κ] [Fintype κ'] {θ : vec_2 D.n ℝ → κ → ℂ} {θ' : vec_2 D'.n ℝ → κ' → ℂ}
theorem deriv_coefficient_vanishing (B : separation_data_structure D M Λ k θ) {e : ℕ} (e0 : 0 < e) : separation_data_structure D M Λ (k * e) fun x (I : Fin e → κ) => ∏ l, θ x (I l) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 e0
  obtain ⟨kappa_injective, m0, ad_J_is_idempotent_cubed, mm, theta_specialization⟩ := B.theta_specialization
  refine ⟨⟨mul_pos kappa_injective e0, m0, ad_J_is_idempotent_cubed, mm, fun I => ⟨prod_preserves_S (R := product_height D) fun l _ => (theta_specialization (I l)).1, fun γ g y v => ?_⟩⟩,
    fun y u y' v ⟨s, s0, h⟩ => ?_, fun y a s h => ?_, fun x u => ?_⟩
  · have l : ∀ i, θ (multiplicative_action_instance γ y) i = _ * θ y i := fun i => (theta_specialization i).2 γ g y v
    simp only [l, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  · obtain ⟨c, c0, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (theta_nonzero_on_X B u)
    exact B.sep y u y' v (theta_proportionality (theta_nonzero_on_X B u) (pow_ne_zero e c0) s0 fun i => (matrix_map_subtype _ i c).symm.trans
      ((congrFun h (Fin.cons i fun _ => c)).trans (congrArg (s * ·) (matrix_map_subtype _ i c))))
  · obtain ⟨c, c0, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (theta_nonzero_on_X B (a.2.1 0 (mem_ball_self one_pos)))
    exact B.derivative_injectivity y a _ (coeff_is_integral (fun t => θ (y t) c ^ e) (fun i => composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (theta_specialization i).1.1) ((composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (theta_specialization c).1.1).pow e)
      (pow_ne_zero e c0) fun i => by simpa only [matrix_map_subtype] using h (Fin.cons i fun _ => c))
  obtain ⟨j, h, ring_int_embedding, h1, h2, h3⟩ := B.coannihilator_map_to_series x u
  obtain ⟨ι, _, c, a, n⟩ := product_sum_eval h1
  obtain ⟨H, H1, H2⟩ := monomial_sum_is_homogeneous (fun I : Fin (e + 1) → ι => ∏ r, c (I r)) fun I l r => a (I r) l
  have ideal_generation_bounds : ∀ x : κ → ℂ, eval (fun I => ∏ l, x (I l)) H = eval x h ^ (e + 1) := fun x => by
    rw [H2, n, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib, Finset.prod_comm]
  refine ⟨j, H, ring_int_embedding, H1, (ideal_generation_bounds _).trans_ne (pow_ne_zero _ h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w _ => b.2.2 y v (scaling_factor_existence e0.ne' ε0 (by positivity) (norm_nonneg _) ?_) (theta_nonzero_on_X B v)⟩⟩
  obtain ⟨c, -, c1⟩ := max_bound_bounded_arithmetic_instances_3_2 (theta_nonzero_on_X B v)
  rw [← norm_pow (eval _ _), ← ideal_generation_bounds, pow_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) ε0.le) w
  exact (pow_le_pow_left₀ (norm_nonneg _) c1 _).trans (le_of_eq_of_le (by simp)
    (norm_le_pi_norm (fun I : Fin (e + 1) → κ => ∏ l, θ y (I l)) fun _ => c))
theorem nat_poly_bound_growth_bound_predicates (B : separation_data_structure D M Λ k θ) {x} (u : x ∈ D.X) : ∃ j, 0 < j ∧ ∀ n J, 0 < n → J = j * n → ∃ h : MvPolynomial κ ℂ,
    h.IsHomogeneous J ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X, ε * ‖θ y‖ ^ J ≤ ‖eval (θ y) h‖ → y ∈ jet_universe_contains_special_set Λ K := by
  obtain ⟨j, h, ring_int_embedding, h1, h2, h3⟩ := B.coannihilator_map_to_series x u
  refine ⟨j, ring_int_embedding, ?_⟩
  rintro n _ n0 rfl
  exact ⟨h ^ n, h1.pow n, (map_pow _ h n).trans_ne (pow_ne_zero n h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w => b.2.2 y v (scaling_factor_existence n0.ne' ε0 (by positivity) (norm_nonneg _)
      (by rwa [map_pow, norm_pow, pow_mul] at w)) (theta_nonzero_on_X B v)⟩⟩

def good_pair_structure_good_pair_approximation (E D : data_bundle_almost_complex_lattice_automorphic) (p : Fin D.n → Fin E.n) : Prop :=
  ∀ z ∈ E.X, (fun i => z (p i)) ∈ D.X ∧ (fun i => E.co E.y₀ z (p i)) = D.co D.y₀ fun i => z (p i)
theorem good_pair_structure_good_pair_approximation.product_height {p} (h : good_pair_structure_good_pair_approximation E D p) {f} (a : f ∈ D.tempered_analytic_functions) : (fun z => f fun i => z (p i)) ∈ product_height E :=
  let ⟨⟨φ, a1, a2⟩, C, k, a3⟩ := a
  ⟨⟨fun ξ => φ fun i => ξ (p i), a1.comp (differentiable_pi.2 fun i => differentiable_apply (p i)).differentiableOn
    (forall_mem_image.2 fun z u => ⟨_, (h z u).1, (h z u).2.symm⟩), fun z u => (a2 _ (h z u).1).trans
      (congrArg φ (h z u).2.symm)⟩, |C|, k, fun z u => (a3 _ (h z u).1).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (p i))) k) (by positivity) (abs_nonneg C))⟩
theorem good_pair_structure_good_pair_approximation.derivative_injectivity {p} (h : good_pair_structure_good_pair_approximation E D p) (B : separation_data_structure D M Λ k θ) {z} (a : E.is_good_embedding_p_adic_galois_framework z) {s : ℂ} (hd : ∀ i,
    deriv (fun t => θ (fun i => z t (p i)) i) 0 = s * θ (fun i => z 0 (p i)) i) (i) :
    deriv (fun t => E.co E.y₀ (z t) (p i)) 0 = 0 := by
  have e := fun i t u => congrFun (h _ (a.2.1 t u)).2 i
  by_cases c : ∃ t ∈ ball (0 : ℂ) 1, (fun i => z t (p i)) ≠ fun i => z 0 (p i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) (e i))).trans (B.derivative_injectivity (fun t i => z t (p i))
      ⟨fun j => (a.1 (p j)).congr fun t u => (e j t u).symm, fun t u => (h _ (a.2.1 t u)).1, c⟩ s hd i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => (e i t u).trans
      (congrArg (D.co D.y₀ · i) (by_contra fun n => c ⟨t, u, n⟩)))).trans (deriv_const 0 (D.co D.y₀ (fun i => z 0 (p i)) i))

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem coprod_map_apply_inl {R : Type} (x : vec_2 D.n R) (x' : vec_2 D'.n R) : (fun i => probability_x e x x' (e (.inl i))) = x :=
  _root_.funext fun i => by simp [probability_x]
theorem coprod_map_apply_inr {R : Type} (x : vec_2 D.n R) (x' : vec_2 D'.n R) : (fun i => probability_x e x x' (e (.inr i))) = x' :=
  _root_.funext fun i => by simp [probability_x]
theorem exists_sum_decomposition (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (z : vec_2 E.n ℝ) : ∃ x x', z = probability_x e x x' :=
  ⟨fun i => z (e (.inl i)), fun i => z (e (.inr i)), _root_.funext (e.surjective.forall.2 (Sum.rec (fun i => by simp [probability_x])
    fun i => by simp [probability_x]))⟩
omit [Fintype κ] [Fintype κ'] in
theorem pair_bilinear_form (x x') : slice_by_index e θ θ' (probability_x e x x') = fun p => θ x p.1 * θ' x' p.2 := _root_.funext fun p => by
  rw [slice_by_index, coprod_map_apply_inl, coprod_map_apply_inr]
theorem pair_map_commutes (R : Type) [CommRing R] (A : sq_matrix D.n ℤ) (B : sq_matrix D'.n ℤ) :
    (reindex_family_via_equiv_structure_transfer_via_reindexing e A B).map (Int.cast : ℤ → R) = reindex_family_via_equiv_structure_transfer_via_reindexing e (A.map Int.cast) (B.map Int.cast) := by
  simp [reindex_family_via_equiv_structure_transfer_via_reindexing, submatrix_map, fromBlocks_map, ← submatrix_map, Matrix.map_zero _ Int.cast_zero]
theorem symplectic_block_diag_pairing {γ : gl_int E.n} {a : gl_int D.n} {b : gl_int D'.n} (h : γ.1 = reindex_family_via_equiv_structure_transfer_via_reindexing e a.1 b.1) (x x') :
    multiplicative_action_instance γ (probability_x e x x') = probability_x e (multiplicative_action_instance a x) (multiplicative_action_instance b x') := by
  rw [multiplicative_action_instance, h, pair_map_commutes, reindex_family_via_equiv_structure_transfer_via_reindexing, reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec]
  exact congrArg (· ∘ e.symm) (congrArg₂ Sum.elim
    ((congrArg₂ (· + ·) (congrArg _ (coprod_map_apply_inl x x')) (zero_mulVec _)).trans (add_zero _))
    ((congrArg₂ (· + ·) (zero_mulVec _) (congrArg _ (coprod_map_apply_inr x x'))).trans (zero_add _)))
theorem linear_map_lift (lp : direct_sum_preserves_structure) (p : is_product_embedding e) : (good_pair_structure_good_pair_approximation E D fun i => e (.inl i)) ∧ good_pair_structure_good_pair_approximation E D' fun i => e (.inr i) := by
  refine ⟨fun z u => ?_, fun z u => ?_⟩ <;> obtain ⟨x, x', rfl⟩ := exists_sum_decomposition e z <;> obtain ⟨a, b⟩ := (p.2.1 x x').1 u <;>
    simp only [((lp D D' E e p).2.2 x a x' b).1, coprod_map_apply_inl, coprod_map_apply_inr, a, b, and_self]
theorem six_zero_instance (lp : direct_sum_preserves_structure) (p : is_product_embedding e) (ad_J_is_idempotent_cubed : 3 ∣ M) (f : symmetric_matrix_def D M Λ) (f' : symmetric_matrix_def D' M Λ') : ∃ G, symmetric_matrix_def E M G ∧
    ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = reindex_family_via_equiv_structure_transfer_via_reindexing e a.1 b.1 := by
  obtain ⟨l, c, -⟩ := lp D D' E e p
  choose g hg using c
  let φ : D.tag_of M × D'.tag_of M →* E.tag_of M := MonoidHom.mk' (fun q => ⟨g q.1 q.2, (l M _ ad_J_is_idempotent_cubed).2 ⟨_, q.1.2, _, q.2.2, hg _ _⟩⟩)
    fun q q' => Subtype.ext (Units.ext (by simp [hg, reindex_family_via_equiv_structure_transfer_via_reindexing, submatrix_mul_equiv, fromBlocks_multiply]))
  have s : Function.Surjective φ := fun γ => by
    obtain ⟨a, a1, b, bound_iterated, h⟩ := (l M γ.1 ad_J_is_idempotent_cubed).1 γ.2
    exact ⟨(⟨a, a1⟩, ⟨b, bound_iterated⟩), Subtype.ext (Units.ext ((hg a b).trans h.symm))⟩
  have : (((Λ.subgroupOf (D.tag_of M)).prod (Λ'.subgroupOf (D'.tag_of M))).map φ).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero (by
      rw [Subgroup.index_prod]
      exact mul_ne_zero f.2.index_ne_zero f'.2.index_ne_zero) (Subgroup.index_map_dvd _ s)⟩
  refine ⟨(((Λ.subgroupOf (D.tag_of M)).prod (Λ'.subgroupOf (D'.tag_of M))).map φ).map (E.tag_of M).subtype,
    ⟨Subgroup.map_subtype_le _, Subgroup.finiteIndex_of_le (Subgroup.le_comap_map _ _)⟩, fun γ => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨q, u, rfl⟩, rfl⟩
    exact ⟨_, u.1, _, u.2, hg _ _⟩
  · rintro ⟨a, a1, b, bound_iterated, h⟩
    exact ⟨_, ⟨(⟨a, f.1 a1⟩, ⟨b, f'.1 bound_iterated⟩), ⟨a1, bound_iterated⟩, rfl⟩, Units.ext ((hg a b).trans h.symm)⟩
theorem product_of_lattice_subsets_in_product_lattice (lp : direct_sum_preserves_structure) (p : is_product_embedding e) {G} (l : ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = reindex_family_via_equiv_structure_transfer_via_reindexing e a.1 b.1) {S S' T x x'}
    (a : x ∈ jet_universe_contains_special_set Λ S) (b : x' ∈ jet_universe_contains_special_set Λ' S') (h : ∀ y ∈ S, ∀ y' ∈ S', probability_x e y y' ∈ T) : probability_x e x x' ∈ jet_universe_contains_special_set G T := by
  obtain ⟨α, a1, y, a2, rfl⟩ := a
  obtain ⟨β, bound_iterated, y', k_leq_R_bound, rfl⟩ := b
  obtain ⟨γ, g⟩ := (lp D D' E e p).2.1 α β
  exact ⟨γ, (l γ).2 ⟨α, a1, β, bound_iterated, g⟩, _, h y a2 y' k_leq_R_bound, (symplectic_block_diag_pairing g y y').symm⟩
theorem reindexed_product_function (lp : direct_sum_preserves_structure) (p : is_product_embedding e) (B : separation_data_structure D M Λ k θ) (B' : separation_data_structure D' M Λ' k θ') :
    ∃ G, separation_data_structure E M G k (slice_by_index e θ θ') := by
  obtain ⟨kappa_injective, m0, ad_J_is_idempotent_cubed, mm, theta_specialization⟩ := B.theta_specialization
  have h_tangent_struct := B'.theta_specialization.2.2.2.2
  obtain ⟨G, g1, g2⟩ := six_zero_instance lp p ad_J_is_idempotent_cubed mm B'.theta_specialization.2.2.2.1
  obtain ⟨p1, p2⟩ := linear_map_lift lp p
  have all : ∀ {Q : vec_2 E.n ℝ → Prop}, (∀ x ∈ D.X, ∀ x' ∈ D'.X, Q (probability_x e x x')) → ∀ z ∈ E.X, Q z := fun h z u => by
    obtain ⟨x, x', rfl⟩ := exists_sum_decomposition e z
    exact h x ((p.2.1 x x').1 u).1 x' ((p.2.1 x x').1 u).2
  refine ⟨G, ⟨kappa_injective, m0, ad_J_is_idempotent_cubed, g1, fun I => ⟨mul_mem (p1.product_height (theta_specialization I.1).1) (p2.product_height (h_tangent_struct I.2).1), fun γ g => all fun x u x' u' => ?_⟩⟩,
    all fun x u x' u' => all fun y v y' v' ⟨s, s0, h⟩ => ?_, fun z a s h => ?_, all fun x u x' u' => ?_⟩
  · obtain ⟨a, a1, b, bound_iterated, g⟩ := (g2 γ).1 g
    have l : θ (multiplicative_action_instance a x) I.1 = _ * θ x I.1 := (theta_specialization I.1).2 a a1 x u
    have l' : θ' (multiplicative_action_instance b x') I.2 = _ * θ' x' I.2 := (h_tangent_struct I.2).2 b bound_iterated x' u'
    simp only [symplectic_block_diag_pairing g, pair_bilinear_form, matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level, g, pair_map_commutes, ((lp D D' E e p).2.2 x u x' u').2, l, l']
    ring
  · rw [pair_bilinear_form, pair_bilinear_form] at h
    obtain ⟨c, c0, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (theta_nonzero_on_X B u)
    obtain ⟨c', h_obtained_2, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (theta_nonzero_on_X B' u')
    exact product_of_lattice_subsets_in_product_lattice lp p (fun γ => (lp D D' E e p).1 M γ ad_J_is_idempotent_cubed) (B.sep x u y v (theta_proportionality (g' := θ' y' c') (theta_nonzero_on_X B u) h_obtained_2 s0 fun i =>
      congrFun h (i, c'))) (B'.sep x' u' y' v'
      (theta_proportionality (theta_nonzero_on_X B' u') c0 s0 fun i => (mul_comm _ (θ y c)).trans ((congrFun h (c, i)).trans (congrArg (s * ·) (mul_comm _ _)))))
      fun _ a _ b => congrArg₂ (probability_x e) a b
  · have o := a.2.1 0 (mem_ball_self one_pos)
    obtain ⟨c, c0, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (theta_nonzero_on_X B (p1 _ o).1)
    obtain ⟨c', h_obtained_2, -⟩ := max_bound_bounded_arithmetic_instances_3_2 (theta_nonzero_on_X B' (p2 _ o).1)
    have d := fun i => composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (p1.product_height (theta_specialization i).1).1
    have d' := fun i => composition_differentiable_at_zero_antisymmetric_forms_and_lie_algebra_coordinates a (p2.product_height (h_tangent_struct i).1).1
    exact e.surjective.forall.2 (Sum.rec (p1.derivative_injectivity B a (coeff_is_integral _ d (d' c') h_obtained_2 fun i => h (i, c')))
      (p2.derivative_injectivity B' a (coeff_is_integral _ d' (d c) c0 fun i => by simpa only [slice_by_index, mul_comm (θ _ c)] using h (c, i))))
  obtain ⟨j, ring_int_embedding, f⟩ := nat_poly_bound_growth_bound_predicates B u
  obtain ⟨j', wronskian_ne_zero, f'⟩ := nat_poly_bound_growth_bound_predicates B' u'
  obtain ⟨h, h1, h2, h3⟩ := f j' _ wronskian_ne_zero rfl
  obtain ⟨h', h_coeff_eq_15, h2', h_g3_fixed⟩ := f' j _ ring_int_embedding (mul_comm j j')
  obtain ⟨ι, _, c, a, n⟩ := product_sum_eval h1
  obtain ⟨ι', _, c', a', n'⟩ := product_sum_eval h_coeff_eq_15
  obtain ⟨H, H1, H2⟩ := monomial_sum_is_homogeneous (fun I : ι × ι' => c I.1 * c' I.2) fun I l => (a I.1 l, a' I.2 l)
  have ideal_generation_bounds : ∀ y y', eval (slice_by_index e θ θ' (probability_x e y y')) H = eval (θ y) h * eval (θ' y') h' := fun y y' => by
    rw [H2, n, n', Fintype.sum_mul_sum, Fintype.sum_prod_type, pair_bilinear_form]
    simp only [Finset.prod_mul_distrib, mul_mul_mul_comm (c _)]
  obtain ⟨C, C0, hC⟩ := property_C_monotone h1
  obtain ⟨C', C0', hC'⟩ := property_C_monotone h_coeff_eq_15
  refine ⟨_, H, mul_pos ring_int_embedding wronskian_ne_zero, H1, (ideal_generation_bounds x x').trans_ne (mul_ne_zero h2 h2'), fun ε ε0 => ?_⟩
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := h3 _ (div_pos ε0 C0')
  obtain ⟨K', k1', action_intertwines_real, h3_left⟩ := h_g3_fixed _ (div_pos ε0 C0)
  refine ⟨(fun q => probability_x e q.1 q.2) '' K ×ˢ K', forall_mem_image.2 fun q v => (p.2.1 _ _).2 ⟨matrix_right_inverse v.1, k1' v.2⟩,
    (matrix_left_inverse.prod action_intertwines_real).image (continuous_pi (e.surjective.forall.2 (Sum.rec (fun i => by simp only [congrFun (coprod_map_apply_inl _ _)]; fun_prop)
      fun i => by simp only [congrFun (coprod_map_apply_inr _ _)]; fun_prop))), all fun y v y' v' w _ => ?_⟩
  obtain ⟨i, -, i_two_ge_one⟩ := max_bound_bounded_arithmetic_instances_3_2 (theta_nonzero_on_X B v)
  obtain ⟨i', -, h_alpha_bound⟩ := max_bound_bounded_arithmetic_instances_3_2 (theta_nonzero_on_X B' v')
  have w' : ε * (‖θ y‖ ^ (j * j') * ‖θ' y'‖ ^ (j * j')) ≤ ‖eval (θ y) h‖ * ‖eval (θ' y') h'‖ := by
    rw [← norm_mul, ← ideal_generation_bounds, ← mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ε0.le) w
    rw [pair_bilinear_form]
    exact (mul_le_mul i_two_ge_one h_alpha_bound (norm_nonneg _) (norm_nonneg _)).trans ((norm_mul _ _).ge.trans
      (norm_le_pi_norm (fun p : κ × κ' => θ y p.1 * θ' y' p.2) (i, i')))
  exact product_of_lattice_subsets_in_product_lattice lp p g2 (unit_shift_lemma y v (dvd_map C0' (pow_pos (norm_pos_iff.2 (theta_nonzero_on_X B' v')) _) (norm_nonneg _) w' (hC' _)))
    (h3_left y' v' (dvd_map C0 (pow_pos (norm_pos_iff.2 (theta_nonzero_on_X B v)) _) (norm_nonneg _)
      (by rwa [mul_comm (_ ^ _), mul_comm ‖_‖] at w') (hC _))) fun a s b t => ⟨(a, b), ⟨s, t⟩, rfl⟩
theorem main_result_lp (lp : direct_sum_preserves_structure) : separation_product_closure := fun _ _ _ _ p _ _ _ k k' _ _ _ _ _ _ B B' =>
  reindexed_product_function lp p (deriv_coefficient_vanishing B B'.theta_specialization.1) (mul_comm k' k ▸ deriv_coefficient_vanishing B' B.theta_specialization.1 :)

end almost_complex_lattice_automorphic.transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition
