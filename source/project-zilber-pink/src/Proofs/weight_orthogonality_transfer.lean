import Proofs.valuation_subring_lifting
import Proofs.special_vector_subgroup
import Proofs.matrix_group_closure_generators
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' : Fin l → ℤ} {Λ : lie_algebra_basis_structure l}

theorem weight_pair_condition.weight_orthogonality_transfer (c : weight_pair_condition H i j m ν) (c' : weight_pair_condition H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 0) : H.wt i ⬝ᵥ ν' = 0 := by
  have a := c.root_string_dot_product_identity ν'
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, c'.root_string_dot_product_identity, h, mul_zero] at a
  exact (mul_eq_zero.1 a.symm).resolve_left c.to_nat_primrec.ne'
theorem Std.theta_proportionality (σ : Std H) (c : weight_pair_condition H i j m ν) (c' : weight_pair_condition H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 2) (h' : H.wt i ⬝ᵥ ν' = 2) : i' = i := by
  obtain ⟨a, e⟩ := (σ.sl2_weight_integer c ⟨i', rfl⟩ (by omega)).1
  refine H.one _ _ (sub_eq_zero.1 (e ▸ by_contra fun z => ?_)) c'.hi_expand
  obtain ⟨_, _, η, d⟩ := σ.sub_module_action_property z
  have := d.two
  rw [e, sub_dotProduct, c.weight_orthogonality_transfer d (by rw [e, sub_dotProduct, h, c.two, sub_self]),
    c'.weight_orthogonality_transfer d (by rw [e, sub_dotProduct, h', c'.two, sub_self])] at this
  omega
theorem Std.algebraic_fixed_point (σ : Std H) (hi : H.wt i ≠ 0) : ∃ η, H.wt i ⬝ᵥ η = 1 := by
  have r := differential_order.all_ones_satisfies_weight_condition (Λ := ⊤) σ
  have nn : ∀ {a}, transcendence_setup_transcendence_approximation_main H 1 ⊤ (H.wt a) → 0 ≤ H.wt a := fun {a} h =>
    (σ.base.2 a).resolve_right fun c => h.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
  have k := fun v => σ.induction_2 r (v := v) (p := fun v => ∃ η, v ⬝ᵥ η = 1) (fun v s => by
    obtain ⟨a, rfl⟩ := s.1.1
    obtain ⟨_, _, η, d⟩ := σ.sub_module_action_property s.1.spectrum_ncard
    obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => 0) (g := fun t => H.wt a t * η t) (s := Finset.univ)
      (by rw [Finset.sum_const_zero]; exact two_pos.trans_eq d.two.symm)
    have h1 := pos_of_mul_pos_left ht
    have h2 := pos_of_mul_pos_right ht (nn s.1 t)
    refine ⟨Pi.single t 1, by_contra fun z => s.2 (Pi.single t 1) (-(Pi.single t 1 - H.wt a)) ⟨σ.base.1 t, trivial, by simp⟩
      ⟨σ.std_neg_preserves_range (σ.sl2_weight_integer d (σ.base.1 t) (by simpa using h2)).1, trivial, differential_order.nonneg_nonzero_dot_one_positive (fun u => ?_) fun e => z (by
        simp [← sub_eq_zero.1 (neg_eq_zero.1 e)])⟩ (by abel)⟩
    by_cases f : u = t
    · simpa [f] using Int.add_one_le_of_lt (h1 h2.le)
    · simpa [f] using nn s.1 u) fun i j m ν c _ v _ ⟨η, h⟩ => (additive_map_on_field_extension (zeta_norm_bounds (H.wt i) ν) η).imp fun _ e => by rw [← e, c.threshold_count, h]
  exact (σ.three_way_shifted_sum r ⟨i, rfl⟩ trivial hi).elim (k _) fun a => let ⟨η, h⟩ := k _ a; ⟨-η, by simpa using h⟩
theorem x_action_on_single (i) (a : R) : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by
  simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, ad_single_i_single_i_zero, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem submonoid_inverse_closure {M : Type} [Monoid M] [Finite M] {S : Submonoid M} {a b : M} (h : a ∈ S) (e : a * b = 1) (e' : b * a = 1) : b ∈ S :=
  (Submonoid.powers_le (P := S.comap (Units.coeHom M)) (n := ⟨a, b, e, e'⟩)).2 h
    (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers _)))
variable (i j) in
def matrix_update_algebra_hom (r : R) (h : vec_2 n R) (M : sq_matrix 2 R) : vec_2 n R := M 0 1 • Pi.single i 1 + (M 1 0 * r) • Pi.single j 1 + (M 0 0 - M 1 1) • h
variable (i j) in
def respects_quadratic_scaling (r : R) (h : vec_2 n R) : Submonoid (GL (Fin 2) R × sq_matrix n R) where
  carrier := {a | ∀ M, a.2 *ᵥ matrix_update_algebra_hom i j r h M = matrix_update_algebra_hom i j r h (a.1.1 * M * a.1⁻¹.1)}
  one_mem' := fun M => by simp
  mul_mem' := fun a b M => by simp [← mulVec_mulVec, a _, b _, mul_assoc]
variable {F k : Type} [Field F] [Field k] {g : sq_matrix n F} (γ : unit_separated_ring H F) (δ : graded_hopf_algebra_structure H F) (c : weight_pair_condition H i j m ν)
  (hΛ : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ Λ ↔ a = i ∨ a = j))
include γ δ c hΛ
theorem unit_separated_ring.product_sum_eval (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) : ∃ t ∈ T H ⊤, ∃ a, g = t * x H i a := by
  have embed_to_r_vector : ∀ {a}, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → a = i := fun {a} p q =>
    ((hΛ a (differential_order.wt_dot_nu_ne_zero_implies_wt_ne_zero q.ne')).1 p).resolve_right fun f => by rw [f, c.delta_eq_difference] at q; omega
  have r : PerfectoidData H Λ ν := fun a p q => ((hΛ a p).1 q).elim (fun f => by rw [f, c.two]; omega) fun f => by rw [f, c.delta_eq_difference]; omega
  have up : ∀ {u : sq_matrix n F}, u ∈ p_adic_field_data H Λ ⊤ ν → ∃ a, u = x H i a := differential_order.induction_on_U (P := fun u => ∃ a, u = x H i a) ⟨0, (x_at_zero_is_one i).symm⟩
    (fun a _ p b _ => ⟨b, by rw [embed_to_r_vector p.1 p.2]⟩) (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, γ.x_function_additive_in_second_arg c.hi_expand a b⟩)
  obtain ⟨u, u1, s, ⟨s1, w, s2, cancellation_mod_three⟩, v, v1, f⟩ := γ.bruhat_decomposition_gauss r r hg
  obtain ⟨a, rfl⟩ := up u1
  obtain ⟨b, rfl⟩ := up v1
  obtain ⟨s', -, existence_bound_nat_param, -⟩ := γ.G_has_inverses s1
  have h1 := congrArg (x H i (-a) *ᵥ ·) (differential_order.vec_single_of_vanishing e)
  simp only [mulVec_smul, x_action_on_single] at h1
  rw [mulVec_mulVec, show x H i (-a) * g = s * x H i b by
    rw [f, ← mul_assoc, ← mul_assoc, γ.x_function_additive_in_second_arg c.hi_expand, neg_add_cancel, x_at_zero_is_one, one_mul], ← mulVec_mulVec, x_action_on_single] at h1
  obtain ⟨z, hz⟩ := differential_order.invertible_matrix_nonzero_column existence_bound_nat_param i
  obtain rfl : z = i := by_contra fun q => hz (by simpa [q] using congrFun h1 z)
  have w_of_EE_identity := γ.constant_direction_field.omega_trivial_if_preserves_predicate r cancellation_mod_three fun v p => by
    obtain ⟨y, rfl⟩ := p.1
    obtain rfl := embed_to_r_vector p.2.1 p.2.2
    exact (not_not.1 (mt (s2 y y) hz) : _ = eval_grid_pair w _) ▸ p
  obtain ⟨y, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 (δ.tor (A := ⊤) (γ.group_G_le_weight_submonoid s1).1 existence_bound_nat_param
    (fun p q t => s2 p q fun o => t (sub_eq_zero.2 (o.trans (LinearMap.congr_fun w_of_EE_identity _)))) fun _ => trivial)
  exact ⟨_, differential_order.diagonal_in_full_torus y, _, by rw [f, differential_order.root_elem_times_diagonal, mul_assoc, γ.x_function_additive_in_second_arg c.hi_expand]⟩
theorem unit_separated_ring.ev (χ : F →+* k) (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) {v : vec_2 n k} {z : k} (v0 : v ≠ 0) (h : χ.mapMatrix g *ᵥ v = z • v) :
    ∃ y : Fˣ, χ y = z := by
  obtain ⟨_, t, a, rfl⟩ := γ.product_sum_eval δ c hΛ hg e
  obtain ⟨y, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 t
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := Set.exists_min_image {b | v b ≠ 0} (fun b => H.wt b ⬝ᵥ ν) (Set.toFinite _) (Function.ne_iff.1 v0)
  have := mulVec_composite_vanishing (S'' := {u | H.wt b ⬝ᵥ ν < u ⬝ᵥ ν}) (S' := {u | H.wt b ⬝ᵥ ν ≤ u ⬝ᵥ ν}) (y := v) (root_element_minus_one_mem_unipotent (S := positive_dot_set ν) (i := i) (by simp [positive_dot_set, c.two])
    (by simp [positive_dot_set, c.two]) (χ a)) (fun p q => by_contra fun f => q (k_leq_R_bound p f))
    (fun p s q f => (lt_add_of_pos_of_le s f).trans_eq (add_dotProduct p q ν).symm) b (lt_irrefl (H.wt b ⬝ᵥ ν))
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_eq_zero] at this
  rw [map_mul, map_x_component _ γ.two, ← mulVec_mulVec, differential_order.diagonal_torus_element_root_group_frobenius, RingHom.mapMatrix_apply, diagonal_map (map_zero χ)] at h
  have h' := congrFun h b
  rw [mulVec_diagonal, this] at h'
  exact ⟨_, mul_right_cancel₀ bound_iterated h'⟩
omit δ hΛ in
theorem unit_separated_ring.nat_literal_bound : ∃ (r : F) (h : vec_2 n F), r ≠ 0 ∧ h i = 0 ∧ (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, a; 0, 1] ∧ (A, x H i a) ∈ respects_quadratic_scaling i j r h) ∧
    (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, 0; a, 1] ∧ A⁻¹.1 = !![1, 0; -a, 1] ∧ (A, x H j (a * r)) ∈ respects_quadratic_scaling i j r h) ∧
    ∀ (u : Fin l → Fˣ) (A : GL (Fin 2) F), A.1.IsDiag → A.1 0 0 = differential_order.prod_pow_units u (H.wt i) * A.1 1 1 → (A, differential_order.diagonal_torus_element_root_group_frobenius H u) ∈ respects_quadratic_scaling i j r h := by
  obtain ⟨p, hp, up⟩ := γ.unit_factor_of_two (γ.matrix_block_embedding c)
  have p0 := up.ne_zero
  have t0 := γ.two.ne_zero
  have q : ∀ s, ad H.L F (Pi.single s 1) *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : F) * p) • (Pi.single s 1 : vec_2 n F)) := fun s => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, differential_order.ad_double_root_element c γ.two hp, differential_order.diagonal_mul_single_eq_smul]
  have q_bracket_bound := q i
  have pm_identity := q j
  have ev_negation_identity := ad_antisymmetric_simultaneous_diagonalization_lie (L := H.L) (R := F) (Pi.single j 1) (Pi.single i 1)
  have four_arg_typed_product : ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ∈ vanishing_submodule_algebraic_group_decomposition H F {0} := mulVec_composite_vanishing (ad_single_in_weight_support (S := {H.wt i}) rfl) (single_in_vanishing (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; exact c.weight_inverse_exists)
  rw [c.two] at q_bracket_bound
  rw [c.delta_eq_difference] at pm_identity
  refine ⟨p⁻¹, (2 * p)⁻¹ • ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1, inv_ne_zero p0, by rw [Pi.smul_apply, four_arg_typed_product i c.hi_expand, smul_zero],
    fun a => ⟨⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, fun M => ?_⟩,
    fun a => ⟨⟨!![1, 0; a, 1], !![1, 0; -a, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, rfl, fun M => ?_⟩, fun u A d e M => ?_⟩
  iterate 2
    simp only [matrix_update_algebra_hom, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_neg, ad_single_i_single_i_zero, q_bracket_bound, pm_identity, ev_negation_identity,
      mulVec_zero, Units.inv_mk, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Ring.inverse_eq_inv']
    match_scalars <;> field_simp <;> ring
  have a1 := d (show (0 : Fin 2) ≠ 1 by decide)
  have a2 := d (show (1 : Fin 2) ≠ 0 by decide)
  have a3 := A.det_ne_zero
  have a_le_t_minus_invR_times_J_with_Q : differential_order.prod_pow_units u (H.wt j) = (differential_order.prod_pow_units u (H.wt i))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← differential_order.prod_pow_units_add, c.weight_inverse_exists, differential_order.prod_pow_units_at_zero_equals_one])
  have ackermann_bound_by_A := (differential_order.prod_pow_units u (H.wt i)).ne_zero
  rw [det_fin_two, a1, zero_mul, sub_zero] at a3
  have iterate_ack_four_le_ack_six := right_ne_zero_of_mul a3
  simp only [matrix_update_algebra_hom, mulVec_add, mulVec_smul, show differential_order.diagonal_torus_element_root_group_frobenius H u *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 from funext fun a => by
    by_cases f : H.wt a = 0 <;> simp [differential_order.diagonal_torus_element_root_group_frobenius, mulVec_diagonal, f, differential_order.prod_pow_units_at_zero_equals_one, four_arg_typed_product a, -mulVec_single, -mulVec_mulVec]]
  simp only [differential_order.diagonal_torus_element_root_group_frobenius, differential_order.diagonal_mul_single_eq_smul, coe_units_inv, inv_def, adjugate_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, a1, a2, e, a_le_t_minus_invR_times_J_with_Q, Units.val_inv_eq_inv_val, Ring.inverse_eq_inv', smul_eq_mul, mul_zero, sub_zero]
  match_scalars <;> field_simp <;> ring
omit γ δ c hΛ
variable {r : F} {h : vec_2 n F} {A : GL (Fin 2) F}
theorem upper_triangular_forces_zero_column (b : (A, g) ∈ respects_quadratic_scaling i j r h) (e : A.1 1 0 = 0) (a) (f : a ≠ i) : g a i = 0 := by
  simpa [matrix_update_algebra_hom, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f] using congrFun (b !![0, 1; 0, 0]) a
theorem excluded_index (height_zero_real : r ≠ 0) (b : (A, g) ∈ respects_quadratic_scaling i j r h) (e : A.1 0 1 = 0) (a) (f : a ≠ j) : g a j = 0 := by
  simpa [matrix_update_algebra_hom, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f, height_zero_real, mulVec_smul] using congrFun (b !![0, 0; 1, 0]) a
theorem Q_to_B (nat_log_eval : i ≠ j) (h0 : h i = 0) (b : (A, g) ∈ respects_quadratic_scaling i j r h) (e : A.1 = !![1, 1; 0, 1]) (f : g i j = 0) : r = 0 := by
  simpa [matrix_update_algebra_hom, e, inv_def, adjugate_fin_two, det_fin_two, mulVec_smul, nat_log_eval, h0, f] using congrFun (b !![0, 0; 1, 0]) i
theorem conjugation_zeros_lower_entry {M : sq_matrix 2 F} {s : F} (e : (M - s • (1 : sq_matrix 2 F)).det = 0) (f : M 0 1 ≠ 0) :
    (!![1, 0; -((s - M 0 0) / M 0 1), 1] * M * !![1, 0; (s - M 0 0) / M 0 1, 1]) 1 0 = 0 := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  norm_num at e
  field_simp
  linear_combination -e
variable (F) in
def diag_generated_subgroup_is_full : Prop := ∀ G : Subgroup (GL (Fin 2) F), (∀ g : GL (Fin 2) F, g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : F, (h.1 - a • (1 : sq_matrix 2 F)).det ≠ 0) → G = ⊤
include γ δ c hΛ
theorem bilinear_rank [Finite F] (shifted_finsupp_construction : diag_generated_subgroup_is_full F) {S : Submonoid (sq_matrix n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (χ : F →+* k) (hg : g ∈ S) {v : vec_2 n k} {z : k}
    (v0 : v ≠ 0) (boolean_component_weight : χ.mapMatrix g *ᵥ v = z • v) (no : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  obtain ⟨r, h, height_zero_real, h0, a1, a2, a3⟩ := γ.nat_literal_bound c
  obtain ⟨η, hη⟩ := γ.constant_direction_field.algebraic_fixed_point c.hi_expand
  have nat_log_eval : i ≠ j := fun e => by have := c.delta_eq_difference; rw [← e, c.two] at this; omega
  have first_component_6 : ¬∃ y : Fˣ, χ y = z := fun ⟨y, e⟩ => no ⟨y ^ 2, by simp [e]⟩
  have weight_div_mul_left : ∀ {A B g g'}, (A, g) ∈ respects_quadratic_scaling i j r h → (B, g') ∈ respects_quadratic_scaling i j r h → (A * B, g * g') ∈ respects_quadratic_scaling i j r h := fun a b => mul_mem a b
  obtain ⟨A, hA⟩ := differential_order.induction_on_G (P := fun g => ∃ A, (A, g) ∈ respects_quadratic_scaling i j r h)
    (fun u _ => ((isUnit_iff_isUnit_det (diagonal ![(differential_order.prod_pow_units u (H.wt i)).1, 1])).2 (by simp)).imp fun A e =>
      a3 u A (by rw [e]; exact isDiag_diagonal _) (by simp [e]))
    (fun b p q s _ => ((hΛ b p).1 q).elim (fun e => by rw [e]; exact (a1 s).imp fun _ f => f.2) fun e => by
      rw [e, ← div_mul_cancel₀ s height_zero_real]; exact (a2 (s / r)).imp fun _ f => f.2.2)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, weight_div_mul_left p q⟩) (h1 hg)
  obtain ⟨S', hS⟩ : ∃ S' : Subgroup (GL (Fin 2) F), ∀ B, B ∈ S' ↔ ∃ y ∈ S, (B, y) ∈ respects_quadratic_scaling i j r h :=
    ⟨⟨⟨⟨{B | ∃ y ∈ S, (B, y) ∈ respects_quadratic_scaling i j r h}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, weight_div_mul_left b d⟩⟩, 1, one_mem _, one_mem _⟩,
      fun {B} b => submonoid_inverse_closure b (mul_inv_cancel B) (inv_mul_cancel B)⟩, fun _ => .rfl⟩
  have g1 : ∀ B : GL (Fin 2) F, B.1.IsDiag → B ∈ S' := fun B d => by
    have a_le_t_minus_invR_times_J_with_Q := B.det_ne_zero
    rw [det_fin_two, d (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at a_le_t_minus_invR_times_J_with_Q
    exact (hS B).2 ⟨_, h2 (differential_order.diagonal_in_full_torus _), a3 (fun s => Units.mk0 _ (div_ne_zero (left_ne_zero_of_mul a_le_t_minus_invR_times_J_with_Q) (right_ne_zero_of_mul a_le_t_minus_invR_times_J_with_Q)) ^ η s) B d
      (by rw [differential_order.prod_pow_const_eq_dot, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ (right_ne_zero_of_mul a_le_t_minus_invR_times_J_with_Q)])⟩
  have g2 : A.1.trace ≠ 0 := fun e => no (γ.ev δ c hΛ χ (h1 (mul_mem hg hg)) (upper_triangular_forces_zero_column (weight_div_mul_left hA hA) (by
      rw [trace_fin_two] at e
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination A.1 1 0 * e)) v0 (by rw [map_mul, ← mulVec_mulVec, boolean_component_weight, mulVec_smul, boolean_component_weight, smul_smul, pow_two]))
  have eta2_over_eta3_cubed : ∀ s : F, (A.1 - s • (1 : sq_matrix 2 F)).det ≠ 0 := fun s e => first_component_6 (by
    by_cases f : A.1 0 1 = 0
    · exact γ.ev δ c.symm (fun a b => (hΛ a b).trans or_comm) χ (h1 hg) (excluded_index height_zero_real hA f) v0 boolean_component_weight
    have t := conjugation_zeros_lower_entry e f
    generalize (s - A.1 0 0) / A.1 0 1 = s at t
    obtain ⟨C, c1, -, c2⟩ := a2 s
    obtain ⟨D, d1, -, d2⟩ := a2 (-s)
    have k := (hΛ j c.weight_at_j_nonzero).2 (Or.inr rfl)
    have e1 := differential_order.x_mul_neg_x_eq_one γ.tohypothesis_structure_nonzero_weights c.weight_at_j_nonzero (s * r)
    rw [← neg_mul] at e1
    exact γ.ev δ c hΛ χ (mul_mem (mul_mem (root_elem_in_group_G c.weight_at_j_nonzero k trivial) (h1 hg)) (root_elem_in_group_G c.weight_at_j_nonzero k trivial))
      (upper_triangular_forces_zero_column (weight_div_mul_left (weight_div_mul_left d2 hA) c2) (by rwa [Units.val_mul, Units.val_mul, c1, d1])) (v := χ.mapMatrix (x H j (-s * r)) *ᵥ v)
      (fun o => v0 (by rw [← one_mulVec v, ← map_one χ.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, o, mulVec_zero]))
      (by rw [mulVec_mulVec, ← map_mul, mul_assoc, e1, mul_one, map_mul, ← mulVec_mulVec, boolean_component_weight, mulVec_smul]))
  obtain ⟨B, bound_iterated, -⟩ := a1 1
  obtain ⟨y, y2, one_le_y_x⟩ := (hS B).1 ((shifted_finsupp_construction S' g1 ⟨A, (hS A).2 ⟨g, hg, hA⟩, g2, eta2_over_eta3_cubed⟩).ge (Subgroup.mem_top B))
  obtain ⟨t, t1, b, rfl⟩ := γ.product_sum_eval δ c hΛ (h1 y2) (upper_triangular_forces_zero_column one_le_y_x (by simp [bound_iterated]))
  obtain ⟨t', t2, -, sum_bounded_by_next_growth⟩ := T_has_inverses t1
  have k_leq_R_bound := mul_mem (h2 t2) y2
  have index_three : b ≠ 0 := fun e => by
    obtain ⟨d, rfl⟩ := torus_element_is_diagonal t1
    exact height_zero_real (Q_to_B nat_log_eval h0 one_le_y_x bound_iterated (by rw [e, x_at_zero_is_one, mul_one, diagonal_apply_ne _ nat_log_eval]))
  rw [← mul_assoc, sum_bounded_by_next_growth, one_mul] at k_leq_R_bound
  by_cases a0 : a = 0
  · rw [a0, x_at_zero_is_one]; exact one_mem _
  have := mul_mem (mul_mem (h2 (differential_order.mem_T η (Units.mk0 _ (div_ne_zero a0 index_three)))) k_leq_R_bound) (h2 (differential_order.mem_T (-η) (Units.mk0 _ (div_ne_zero a0 index_three))))
  rwa [group_element_root_vector_commutation, mul_assoc, differential_order.mul_inverse_eq_one, mul_one, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ index_three] at this

end almost_complex_lattice_automorphic.algebraic_group_decomposition
