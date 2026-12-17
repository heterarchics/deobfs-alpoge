import Proofs.valuation_integrality_conditions
import Proofs.ackermann_valuation_transfer
import Proofs.valuation_arithmetic_laws

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.analytic_relation_lift_and_torus
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift Matrix MvPolynomial tower_exp_and_integral_bounds K
open matrix_degree_bounded (multiplier_structure transpose_2)
open K.P (bound_A_monotone iterate_R_ge_two)
open scoped Classical
variable {R R' : ℕ} {κ κ' ρ ρ' Φ Φ' : Type}

def projection_pair_data (ι : Φ → ρ → κ) (w : κ → ℂ) (p : ρ → ℂ) : Prop := ∀ f k l, w (ι f k) * p l = w (ι f l) * p k
theorem boundedness_monotone_in_radius {α β : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] {a : α} {b : β} (h : triangular_group_structure ℂ R a b) (l : R ≤ R') : triangular_group_structure ℂ R' a b :=
  fun j => (h j).imp fun _ h => ⟨mv_poly_height_bound_mono h.1 l, h.2⟩

theorem A_monotone_in_degree {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem relation_component_wise {α : Type} [derivation_basis_structure ℂ α] [Fintype κ] {a : α} {w : κ → ℂ} (h : triangular_group_structure ℂ R a w) (i : κ) : triangular_group_structure ℂ R a (w i) := fun _ => h (i, ())
theorem pairwise_approximation_of_pair {α : Type} [derivation_basis_structure ℂ α] [Fintype κ] {a : α} {u v : κ → ℂ} (h : ∀ i, triangular_group_structure ℂ R a (u i)) (h' : ∀ i, triangular_group_structure ℂ R a (v i)) :
    triangular_group_structure ℂ R a fun i => (u i, v i) := by
  rintro ⟨i, _ | _⟩
  exacts [h i (), h' i ()]

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem last_active_index [Fintype κ] [Fintype κ'] {F : ℕ → ℕ} (r1 : closure_under_transitivity F) (b : growth_param_conditions R) (l : A 1 R ≤ R') {n k : ℕ} (n1 : Fintype.card κ ≤ R)
    (shift_two : Fintype.card κ' ≤ R) (degree_triple : n ≤ R) (square_cubic_bound : k ≤ R) {P : MvPolynomial κ ℂ} {P' : MvPolynomial κ' ℂ} (p : analytic_path_structure R P) (p' : analytic_path_structure R P')
    {w : κ → ℂ} {w' : κ' → ℂ} {δ c : ℂ} (h : triangular_group_structure ℂ R' w w') (h' : triangular_group_structure ℂ R' w δ) (i : κ) (j : κ') (z : eval w' P' * w i ^ (k * (n + 1)) ≠ 0)
    (e : c * (eval w' P' * w i ^ (k * (n + 1))) = δ * eval w P * w' j) : triangular_group_structure ℂ (F R') w c := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n1⟩
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ') 0 := ⟨shift_two⟩
  have : sc_reaches_class (iterated_ack_right_bound b) n 0 := ⟨degree_triple⟩
  have : sc_reaches_class (iterated_ack_right_bound b) k 0 := ⟨square_cubic_bound⟩
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound b) p
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound b) p'
  have q : hermitian_complex_structure ℂ ((iterated_ack_right_bound b).tower_10_pow_100 50) fun a : ((κ → ℂ) × (κ' → ℂ) × ℂ) × ℂ => a.2 * (eval a.1.2.1 P' * a.1.1 i ^ (k * (n + 1))) -
      a.1.2.2 * eval a.1.1 P * a.1.2.1 j := filter_add_step (iterated_ack_right_bound b) 50
  exact r1 _ ((κ' → ℂ) × ℂ) _ (le_trans b ((bound_A_monotone 1 R).trans l)) ((ackermann_bound_index_leq_A1 b _).trans l) ((ackermann_bound_index_leq_A1 b _).trans l) w (w', δ) c (Sum.rec h h')
    (bounded_polynomial_root_bound (K.P.mono q ((iterated_ack_right_bound_bounded_by_A1 b 50).trans l)) (sub_eq_zero.2 e) ⟨c + 1, by simpa only [← e, add_mul, one_mul, add_sub_cancel_left] using z⟩)

section
variable [Fintype κ] [Fintype κ'] [Fintype ρ] [Fintype ρ'] {G : (ρ → ℂ) × (ρ' → ℂ) → Prop} {Y : (κ' → ℂ) → Prop} {ι' : Φ' → ρ' → κ'}
  {l : κ'} {w' : κ' → ℂ} (b : growth_param_conditions R) (shift_two : Fintype.card κ' ≤ R) (degree_triple : Fintype.card ρ ≤ R) (square_cubic_bound : Fintype.card ρ' ≤ R) (g : complex_invariance R G) (y : complex_invariance R Y)
include b shift_two degree_triple square_cubic_bound g y

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mem_open_map_mul (n1 : Fintype.card κ ≤ R) {ι : Φ → ρ → κ} {w : κ → ℂ} (h : Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ projection_pair_data ι w p.1 ∧ projection_pair_data ι' w' p.2)
    (c : {w' | Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ projection_pair_data ι w p.1 ∧ projection_pair_data ι' w' p.2}.Countable) : triangular_group_structure ℂ (A 3 R) w w' := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n1⟩
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ') 0 := ⟨shift_two⟩
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card ρ) 0 := ⟨degree_triple⟩
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card ρ') 0 := ⟨square_cubic_bound⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) g).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) y).comp
  have d : complex_invariance (A 1 R) fun q : (κ → ℂ) × (κ' → ℂ) => Y q.2 ∧ q.2 l = 1 ∧ ∃ p, G p ∧ projection_pair_data ι q.1 p.1 ∧ projection_pair_data ι' q.2 p.2 := by
    unfold projection_pair_data
    exact valuation_bound_implies_coverage b
  exact ((holds_free_lattice_evaluation.main_K_tensor_ranking_instance _ _ (A 1 R) (le_trans b (bound_A_monotone 1 R)) (ackermann_bound_index_leq_A1 b _) (ackermann_bound_index_leq_A1 b _) _ d () w w' h).2 c).1

theorem uniqueness_implies_approximation {θ : ρ' → ℂ} (g_at_base : ∃ p, G (p, θ)) (g1 : ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • θ) (h : Y w' ∧ w' l = 1 ∧ projection_pair_data ι' w' θ)
    (u : ∀ w (s : ℂ), s ≠ 0 → Y w → w l = 1 → projection_pair_data ι' w (s • θ) → w = w') : coordinate_integrality ℂ (A 4 R) w' := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ') 0 := ⟨shift_two⟩
  obtain ⟨p, g_at_base⟩ := g_at_base
  refine holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 (Empty → ℂ) _ (A 3 R) (le_trans b (bound_A_monotone 3 R)) ((ackermann_bound_index_leq_A1 b _).trans (A_monotone_in_degree (by omega) R))
    ((ackermann_bound_index_leq_A1 b _).trans (A_monotone_in_degree (by omega) R)) 0 w' (fun j => j.1.elim) (mem_open_map_mul b shift_two degree_triple square_cubic_bound g y (ι' := ι') (l := l) (Φ := Empty)
      (ι := fun f _ => f) (by simp) ⟨h.1, h.2.1, _, g_at_base, fun f => f.elim, h.2.2⟩ ((Set.countable_singleton w').mono ?_))
  rintro w ⟨a, a', p, k, -, r⟩
  obtain ⟨s, s0, e⟩ := g1 p k
  exact u w s s0 a a' (e ▸ r)
end

section
variable {T : structure_equiv_lift} {m m' : T.main_structure_graded_algebra_evaluation_complex} {f : T.R}
theorem monotone_in_ring_extension (h : galois_analytic_division_framework m R) (l : R ≤ R') : galois_analytic_division_framework m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, P.approx_relation_monotone_approximation_and_algebraic_transfer h.2.2.2.2.2 l⟩
theorem property_monotone_in_R_weight_approximation_proportionality_3 (h : bounded_integral_matrix m R) (l : R ≤ R') : bounded_integral_matrix m R' := ⟨monotone_in_ring_extension h.1 l, fun I => (h.2 I).imp fun _ k => ⟨mv_poly_height_bound_mono k.1 l, k.2⟩⟩
theorem property_monotone_in_R_weight_approximation_proportionality_4 (h : bounded_moment_condition m R f) (l : R ≤ R') : bounded_moment_condition m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨mv_poly_height_bound_mono k.1 l, k.2⟩, h.2.2.2⟩
theorem evaluation_equivariance (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g⁻¹ f, inv_smul_smul]
theorem coordinate_scales_linearly (m : T.main_structure_graded_algebra_evaluation_complex) (t : ℂˣ) (x : T.X) (i : m.κ) : variable_radius_two m (t • x) i = t * variable_radius_two m x i := (m.integer_matrix_one i t x).trans (by rw [pow_one, variable_radius_two])
theorem proj_first_component (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) : ∃ I, variable_radius_two m x (I 0) ≠ 0 ∧ T.ev x (m.J I) ≠ 0 :=
  (m.derivative_injectivity x).imp fun _ h => mul_ne_zero_iff.1 ((map_mul (T.ev x) _ _).symm.trans_ne h.1)
theorem p_adic_norm_formula {x : T.X} {l : m.κ} (h : variable_radius_two m x l ≠ 0) : variable_radius_two m ((Units.mk0 _ h)⁻¹ • x) = fun i => variable_radius_two m x i / variable_radius_two m x l :=
  funext fun i => by rw [coordinate_scales_linearly, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
theorem normalize_eigenvalue {x : T.X} {l : m.κ} (t : ℂˣ) (h : variable_radius_two m x l = 1) : variable_radius_two m x = fun i => variable_radius_two m (t • x) i / variable_radius_two m (t • x) l :=
  funext fun i => by rw [coordinate_scales_linearly, coordinate_scales_linearly, h, mul_div_mul_left _ _ t.ne_zero, div_one]
theorem mv_to_univariate_eval_pointwise (h : multiplicative_submultiplicative m R f) : ∃ P : MvPolynomial m.κ ℂ, analytic_path_structure R P ∧ ∀ x, T.ev x f = eval (variable_radius_two m x) P := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨map (algebraMap algebraic_closure_Q_in_C ℂ) P, ⟨le_trans (Finset.sup_mono (support_map_subset _ P)) p.1, fun μ => ?_⟩, fun x => ?_⟩
  · rw [coeff_map]; exact K.P.algebraic_element_preserved_forward _ (p.2 μ)
  · rw [eval_map, ← aeval_def]; exact comp_aeval_apply _ _ P
theorem jet_universe_contains_special_set {x x' : T.X} (h : variable_radius_two m x' = variable_radius_two m x) : ∃ γ : T.G, x' = γ • x :=
  (m.sep m.Γ m.op.1 le_rfl x x' fun f k => Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x') (T.ev x))
    (by rintro _ ⟨i, rfl⟩; exact congrFun h i) ((m.full f).1 k)).imp fun _ h => h.2

theorem extract_pl_or_u {θ : T.X → ρ → ℂ} {a : ℕ} (e : m.κ ≃ (Fin (a + 1) → ρ)) (h : ∀ x, ∃ s : ℂ, ∀ i, variable_radius_two m x i = s * ∏ j, θ x (e i j)) :
    ∃ ι : (Fin a → ρ) → ρ → m.κ, (∀ x, projection_pair_data ι (variable_radius_two m x) (θ x)) ∧
      ∀ x x' (s : ℂ), s ≠ 0 → projection_pair_data ι (variable_radius_two m x) (s • θ x') → ∃ t : ℂˣ, variable_radius_two m (t • x) = variable_radius_two m x' := by
  choose s h using h
  refine ⟨fun f k => e.symm (Fin.cons k f), fun x f k l => ?_, fun x x' c c0 r => ?_⟩
  · simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  obtain ⟨I, i0, -⟩ := proj_first_component m x
  obtain ⟨I', i_two_ge_one, -⟩ := proj_first_component m x'
  simp only [h x, Fin.prod_univ_succ, mul_ne_zero_iff] at i0
  obtain ⟨s0, t0, p0⟩ := i0
  have k : ∀ k, θ x' k = θ x' (e (I 0) 0) / θ x (e (I 0) 0) * θ x k := fun k => by
    have := r (fun j => e (I 0) j.succ) k (e (I 0) 0)
    simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff t0]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s0 p0) c0) (by linear_combination -this)
  generalize θ x' (e (I 0) 0) / θ x (e (I 0) 0) = μ at k
  have q : ∀ i, variable_radius_two m x' i = s x' * μ ^ (a + 1) / s x * variable_radius_two m x i := fun i => by
    simp only [h, k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  exact ⟨.mk0 _ (left_ne_zero_of_mul (q _ ▸ i_two_ge_one)), funext fun i => (coordinate_scales_linearly ..).trans (q i).symm⟩

variable {F : ℕ → ℕ} (g : fast_growing_structure F)
include g
theorem bound_A_by_F (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (A_monotone_in_degree h x).trans (g.le x)
theorem of_lb_and (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ iterate_99 F R := Function.monotone_iterate_of_id_le (bound_A_by_F g 0) h R

theorem scaling (r1 : closure_under_transitivity F) (de : ring_homomorphism_transfer F) (can : T.galois_invariance_graded_algebra_evaluation_complex) (h : bounded_integral_matrix m R) (h' : bounded_integral_matrix m' R) {ξ : T.X} (ge : field_data ξ) (γ : T.G)
    (scaling_factor_existence : ∀ l, variable_radius_two m' (γ • ξ) l ≠ 0 → triangular_group_structure ℂ R (variable_radius_two m ξ) fun i => variable_radius_two m' (γ • ξ) i / variable_radius_two m' (γ • ξ) l) (j : m'.κ) :
    triangular_group_structure ℂ (F (F (F R))) (variable_radius_two m ξ) (variable_radius_two m' (γ • ξ) j) := by
  have b := h.1.1
  obtain ⟨I, i0, ring_int_embedding⟩ := proj_first_component m ξ
  obtain ⟨I', i_two_ge_one, delta_x_expansion_sum⟩ := proj_first_component m' (γ • ξ)
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f :=
    ⟨IsFractionRing.lift (g := (T.ev ξ : T.R →+* ℂ)) ge, IsFractionRing.lift_algebraMap _⟩
  have block_embed : ∀ f, T.ext (T.ρ γ⁻¹).toRingEquiv (T.ι f) = T.ι (T.ρ γ⁻¹ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
  choose t ht using fun b : Fin T.n => (T.range_characterization_of_embedding _).2 ⟨1, _, _, m.integer_matrix_one (I b.succ), m.integer_matrix_one (I 0), rfl⟩
  choose t' ht' using fun b : Fin T.n => (T.range_characterization_of_embedding _).2 ⟨1, _, _, m'.integer_matrix_one (I' b.succ), m'.integer_matrix_one (I' 0), rfl⟩
  choose u hu using fun b : Fin T.n => show T.ι (T.ρ γ⁻¹ _) / T.ι (T.ρ γ⁻¹ _) ∈ T.φ.range from
    (T.range_characterization_of_embedding _).2 ⟨1, _, _, (can γ⁻¹).2.1 _ _ (m'.integer_matrix_one (I' b.succ)), (can γ⁻¹).2.1 _ _ (m'.integer_matrix_one (I' 0)), rfl⟩
  have e1 : T.ev ξ (m.J I) = variable_radius_two m ξ (I 0) ^ (T.k * (T.n + 1)) * e (T.atom_2 t) := by
    rw [← he, m.jac I t ht, map_mul, map_pow, he, variable_radius_two]
  have e2 : T.ev (γ • ξ) (m'.J I') = variable_radius_two m' (γ • ξ) (I' 0) ^ (T.k * (T.n + 1)) * e (T.atom_2 u) := by
    rw [← evaluation_equivariance, ← he, ← block_embed, m'.jac I' t' ht', (can γ⁻¹).2.2 t' u fun b => by rw [hu, ht', map_div₀, block_embed, block_embed], map_mul, map_pow, block_embed,
      map_mul, map_pow, he, evaluation_equivariance, variable_radius_two]
  obtain ⟨P, p1, p2⟩ := mv_to_univariate_eval_pointwise (h.2 I)
  obtain ⟨P', q_bracket_bound, pm_identity⟩ := mv_to_univariate_eval_pointwise (h'.2 I')
  have g_inverse_lipschitz := (pm_identity _).symm.trans (derivations_valuations_frobenius.P.val_monomial_degree I' (Units.mk0 _ i_two_ge_one)⁻¹ (γ • ξ))
  rw [p_adic_norm_formula i_two_ge_one, Units.val_inv_eq_inv_val, Units.val_mk0] at g_inverse_lipschitz
  have l1 : R ≤ F R := bound_A_by_F g 0 R
  have choice_q_H_pi_bound : F R ≤ F (F R) := bound_A_by_F g 0 _
  have d := de T m (F R) (monotone_in_ring_extension h.1 l1) ξ e t u ge he (pairwise_approximation_of_pair
    (fun b' => boundedness_monotone_in_radius (single_generator_satisfies_condition b h.1.2.1 (variable_satisfies (iterate_R_ge_two b) (I b'.succ)) (variable_satisfies (iterate_R_ge_two b) (I 0))
      (by rwa [eval_X]) (by rw [eval_X, eval_X, ht, map_div₀, he, he]; exact div_mul_cancel₀ _ i0)) (bound_A_by_F g 1 R))
    fun b' => by rw [hu, map_div₀, he, he, evaluation_equivariance, evaluation_equivariance]; exact relation_component_wise (boundedness_monotone_in_radius (scaling_factor_existence _ i_two_ge_one) l1) (I' b'.succ))
  have v0 : e (T.atom_2 t) ≠ 0 := right_ne_zero_of_mul (e1 ▸ ring_int_embedding)
  refine last_active_index r1 b ((bound_A_by_F g 1 R).trans choice_q_H_pi_bound) h.1.2.1 h'.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2.1 p1 q_bracket_bound (boundedness_monotone_in_radius (scaling_factor_existence _ i_two_ge_one) (l1.trans choice_q_H_pi_bound)) d (I 0) j
    (mul_ne_zero (g_inverse_lipschitz.trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero i_two_ge_one)) delta_x_expansion_sum)) (pow_ne_zero _ i0)) ?_
  simp only [g_inverse_lipschitz, ← p2, e1, e2, map_div₀, pow_succ _ (T.k * _), inv_pow]
  field_simp
end

section
variable {D D' D'' : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D''.n) (Fin D'.n) ℚ}
theorem hom_composition_action (y : vec_2 D.n ℝ) : transpose_2 (β * α) y = transpose_2 β (transpose_2 α y) := by
  rw [transpose_2, transpose_2, transpose_2, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem hom_identity_action (y : vec_2 D.n ℝ) : transpose_2 (D' := D) 1 y = y := by simp [transpose_2]
theorem hom_compose (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun x => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y k => Set.mem_of_eq_of_mem (hom_composition_action y) (h'.2 _ (h.2 y k))⟩
theorem base_case_zero_index (h : D.Hom D' α) : compatible_embedding_structure D D' α 0 := by
  refine ⟨h.1, ⟨by ext i j; simp [ad, Matrix.mul_apply], le_bot_iff.1 (Submodule.span_le.2 ?_)⟩, fun y k => Set.mem_of_eq_of_mem (add_zero _) (h.2 y k)⟩
  rintro _ ⟨x, -, y, h, rfl⟩
  have k : ∀ x, ∀ z ∈ (⊥ : nat_le_mul_class D'.n), ad D'.L ℚ x *ᵥ z ∈ (⊥ : nat_le_mul_class D'.n) := fun x z u => by
    rw [(Submodule.mem_bot ℚ).1 u, mulVec_zero]; exact zero_mem _
  exact k x y ((show D'.minimal_sub_object 0 ≤ ⊥ from sInf_le ⟨fun x _ => k x, zero_mem _⟩) h)
theorem surj_onto_image {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) {d : ℕ} (h : multiplier_structure D D' d α) {y : vec_2 D'.n ℝ} (k : y ∈ D'.X) : ∃ x, transpose_2 α (o.pr x) = y := by
  obtain ⟨-, -, β, bound_iterated, -, k_leq_R_bound, -⟩ := h
  obtain ⟨x, e⟩ := o.im.1.ge (bound_iterated.2 y k)
  exact ⟨x, by rw [e]; exact (hom_composition_action y).symm.trans (k_leq_R_bound ▸ hom_identity_action y)⟩
theorem pr_scalar_invariant {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
end

abbrev zero_pos_def : data_bundle_almost_complex_lattice_automorphic := ⟨0, ⟨0, (·.elim0), (·.elim0)⟩, 0, Subsingleton.elim _ _, (congrArg PosDef (Matrix.ext (·.elim0))).mp PosDef.one⟩
theorem zero_is_weight_approximation_proportionality (b : growth_param_conditions R) : bounded_integral_element_bounded_integrality zero_pos_def R := ⟨b, ⟨Nat.zero_le _, (·.elim0)⟩, (·.1.elim0)⟩

variable {F : ℕ → ℕ} {S : zeta_measure_structure}
theorem scaled_y0 (N : uniform_filtration_lift_structure F S) {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {y : vec_2 D.n ℝ} (s : bounded_integral_element_bounded_integrality D R) (l : OpSubgroupStructure M R) (c : D.matrix_entrywise_bounded_analytic y) (a : coordinate_integrality ℝ R y) :
    ∃ G : (Fin ((S.C zero_pos_def).r M) → ℂ) × (Fin ((S.C D).r M) → ℂ) → Prop, complex_invariance (F R) G ∧ (∃ p, G (p, (S.C D).θ M y)) ∧
      ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • (S.C D).θ M y := by
  have e : ∀ u : vec_2 zero_pos_def.n ℝ, map_to_real_x (0 : Matrix (Fin D.n) (Fin zero_pos_def.n) ℚ) *ᵥ u + y = y := fun u => by simp [map_to_real_x]
  refine ⟨_, N.to_onnf_abbrev zero_pos_def D 0 y M M R (zero_is_weight_approximation_proportionality s.1) s l l (fun _ j => j.elim0) a ⟨fun _ => Matrix.ext fun _ j => j.elim0,
    ⟨Matrix.ext fun _ j => j.elim0, c.2⟩, fun u _ => Set.mem_of_eq_of_mem (e u) c.1⟩,
    ⟨_, _, mem_connectedComponentIn zero_pos_def.mem, 1, 1, one_ne_zero, one_ne_zero, by simp only [e, one_smul]; rfl⟩, ?_⟩
  rintro _ ⟨u, -, -, s, -, s0, rfl⟩
  exact ⟨s, s0, by simp only [e]⟩

theorem from_weight_approximation_proportionality (g : fast_growing_structure F) (N : uniform_filtration_lift_structure F S) : ratio_valuation_condition (iterate_99 F) S := fun D M R y s l c a i j => by
  have b : growth_param_conditions (F R) := le_trans s.1 (bound_A_by_F g 0 R)
  obtain z | z := eq_or_ne ((S.C D).θ M y j) 0
  · rw [z, div_zero]; exact zero_bounded_tower_exp_and_integral_bounds ((iterate_R_ge_two b).trans (of_lb_and g 1))
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := scaled_y0 N s l c a
  have n := (Fintype.card_fin _).trans_le (N.nm D M R s l).r
  refine denominator_monotone (uniqueness_implies_approximation b n ((Fintype.card_fin _).trans_le (N.nm zero_pos_def M R (zero_is_weight_approximation_proportionality s.1) l).r) n g1 (Y := fun _ => True) (fun _ _ _ _ _ => id)
    (ι' := fun (_ : Unit) k => k) (l := j) (w' := fun i => (S.C D).θ M y i / (S.C D).θ M y j) g2 eta2_over_eta3_cubed
    ⟨trivial, div_self z, fun _ k l => by ring⟩ (fun w t t0 _ w_of_EE_identity r => funext fun k => ?_) (i, ())) ((bound_A_by_F g 4 _).trans (of_lb_and g 2))
  have := r () k j
  simp only [w_of_EE_identity, Pi.smul_apply, smul_eq_mul] at this
  exact eq_div_of_mul_eq z (mul_left_cancel₀ t0 (by linear_combination this))

theorem homomorphism_lift_via_surjection (g : fast_growing_structure F) (N : uniform_filtration_lift_structure F S) (r1 : closure_under_transitivity F) (no : h_prime_avoidance_finite_basis F) (en : main_conclusion_algebraic_characterization F) (de : ring_homomorphism_transfer F) : unit_action_preservation (iterate_99 F) S := by
  intro R T D D' o α M m h
  obtain ⟨-, s', lv, ms, d, hk⟩ := h.sz
  obtain ⟨a, e, v, -⟩ := h.is.deriv_coefficient_vanishing
  obtain ⟨ι, v1, v2⟩ := extract_pl_or_u (θ := fun x => (S.C D').θ M (transpose_2 α (o.pr x))) e v
  have l1 : R ≤ F R := bound_A_by_F g 0 R
  have b : growth_param_conditions (F R) := le_trans s'.1 l1
  have n := (Fintype.card_fin _).trans_le (N.nm D' M R s' lv).r
  refine ⟨fun D'' β M' m' γ η h' sq eq j => ?_, fun y c al => ?_⟩
  · obtain ⟨-, s'', step_function_half, ms', d', hk'⟩ := h'.sz
    obtain ⟨a', e', v', -⟩ := h'.is.deriv_coefficient_vanishing
    obtain ⟨ι', w_of_EE_identity, w_of_WEx_identity⟩ := extract_pl_or_u (θ := fun x => (S.C D'').θ M' (transpose_2 β (o.pr x))) e' v'
    obtain ⟨ξ, ge⟩ := (no T m R ms.1).2.1
    have ho : D'.Hom D'' η := by
      obtain ⟨-, -, α', bound_iterated, -, k_leq_R_bound, -⟩ := hk
      obtain ⟨_, -, k, -⟩ := (o.inj.2 _).1 ⟨γ, rfl⟩
      have := hom_compose bound_iterated (eq ▸ hom_compose k hk'.2.1)
      rwa [Matrix.mul_assoc, k_leq_R_bound, Matrix.mul_one] at this
    have mv : ∀ x, map_to_real_x η *ᵥ transpose_2 α (o.pr x) + 0 = transpose_2 β (o.pr (γ • x)) := fun x => by
      rw [add_zero, o.eqv, ← hom_composition_action, ← eq, hom_composition_action]; rfl
    have : Countable T.G := o.inj.1.countable (β := Fin D.n → Fin D.n → ℚ)
    have choice_q_H_pi_bound : ∀ j, R ≤ F^[j] R := fun j => Function.id_le_iterate_of_id_le (bound_A_by_F g 0) j R
    refine property_monotone_in_R_weight_approximation_proportionality_4 ((en T m (F^[5] R) (monotone_in_ring_extension ms.1 (choice_q_H_pi_bound 5)) _).1 ξ ge ?_) (of_lb_and g 6)
    rw [evaluation_equivariance]
    refine scaling g r1 de o.can.1 (property_monotone_in_R_weight_approximation_proportionality_3 ms (choice_q_H_pi_bound 2)) (property_monotone_in_R_weight_approximation_proportionality_3 ms' (choice_q_H_pi_bound 2)) ge γ (fun l p_adic_prime_nonzero => boundedness_monotone_in_radius
      (mem_open_map_mul b (ms'.1.2.1.trans l1) n ((Fintype.card_fin _).trans_le (N.nm D'' M' R s'' step_function_half).r)
        (N.to_onnf_abbrev D' D'' η 0 M M' R s' s'' lv step_function_half sq (fun _ => zero_bounded_tower_exp_and_integral_bounds (iterate_R_ge_two s'.1)) (base_case_zero_index ho)) (monotone_in_ring_extension ms'.1 l1).2.2.2.2.2 (ι' := ι') (l := l)
        (ms.1.2.1.trans l1) (ι := ι) ⟨⟨_, p_adic_norm_formula p_adic_prime_nonzero⟩, div_self p_adic_prime_nonzero, _, ⟨_, hk.2.1.2 _ (o.im.1.le ⟨ξ, rfl⟩), 1, 1, one_ne_zero, one_ne_zero, rfl⟩,
          ?_, ?_⟩ ((Set.countable_range fun (δ : T.G) i => variable_radius_two m' (γ • δ • ξ) i / variable_radius_two m' (γ • δ • ξ) l).mono ?_)) (bound_A_by_F g 3 _)) j
    · simp only [one_smul]
      exact v1 ξ
    · have := w_of_EE_identity ((Units.mk0 _ p_adic_prime_nonzero)⁻¹ • γ • ξ)
      rw [p_adic_norm_formula p_adic_prime_nonzero, pr_scalar_invariant, ← mv] at this
      simp only [one_smul]
      exact this
    · rintro _ ⟨⟨x', rfl⟩, x1, _, ⟨y, hy, s, s', s0, s1, rfl⟩, k, k'⟩
      obtain ⟨x, rfl⟩ := surj_onto_image o hk hy
      simp only [mv] at k'
      obtain ⟨t, ht⟩ := v2 ξ x s s0 k
      obtain ⟨t', ht'⟩ := w_of_WEx_identity x' _ s' s1 k'
      obtain ⟨δ, rfl⟩ := jet_universe_contains_special_set ht.symm
      refine ⟨δ, ((normalize_eigenvalue t' x1).trans (funext fun i => ?_)).symm⟩
      rw [ht', T.mapped_G_satisfies_condition, T.mapped_G_satisfies_condition, coordinate_scales_linearly, coordinate_scales_linearly, mul_div_mul_left _ _ t.ne_zero]
  · obtain ⟨x, rfl⟩ := surj_onto_image o hk c.1
    obtain ⟨I, i0, -⟩ := proj_first_component m x
    obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := scaled_y0 N s' lv c al
    refine ⟨(Units.mk0 _ i0)⁻¹ • x, by rw [pr_scalar_invariant], fun j => denominator_monotone (uniqueness_implies_approximation b (ms.1.2.1.trans l1)
      ((Fintype.card_fin _).trans_le (N.nm zero_pos_def M R (zero_is_weight_approximation_proportionality s'.1) lv).r) n g1 (monotone_in_ring_extension ms.1 l1).2.2.2.2.2 (ι' := ι) (l := I 0) g2 eta2_over_eta3_cubed
      ⟨⟨_, rfl⟩, (congrFun (p_adic_norm_formula i0) _).trans (div_self i0), by simpa only [pr_scalar_invariant] using v1 ((Units.mk0 _ i0)⁻¹ • x)⟩ ?_ j)
      ((bound_A_by_F g 4 _).trans (of_lb_and g 2))⟩
    rintro _ s s0 ⟨x', rfl⟩ x1 k
    obtain ⟨t, ht⟩ := v2 x' x s s0 k
    rw [p_adic_norm_formula i0, normalize_eigenvalue t x1, ht]

end fast_growing_bounds_algebraic.M.analytic_relation_lift_and_torus
