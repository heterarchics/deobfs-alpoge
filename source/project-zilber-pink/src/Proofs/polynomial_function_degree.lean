import Proofs.inductive_nonsingular_independence
import Proofs.polynomial_approximation
import Proofs.idempotent_existence
import Proofs.analytic_jacobian_determinant

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.polynomial_function_degree_bounds
open Matrix Complex MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.Z.weight_diagonal_matrix
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up image_density_property)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
section
variable {N d d' : ℕ} {f g : (Fin N → ℂ) → ℂ} {κ : Type} [Fintype κ] [DecidableEq κ] {M M' : (Fin N → ℂ) → Matrix κ κ ℂ}
def subspace_data_structure (d : ℕ) (f : (Fin N → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial (Fin N) ℂ, P.totalDegree ≤ d ∧ ∀ v, f v = eval v P
theorem subspace_data_structure.const (a : ℂ) : subspace_data_structure (N := N) d fun _ => a := ⟨C a, (totalDegree_C a).trans_le d.zero_le, fun _ => (eval_C _).symm⟩
theorem subspace_data_structure.projection_2 (j : Fin N) : subspace_data_structure 1 fun v => v j := ⟨X j, (totalDegree_X j).le, fun _ => (eval_X _).symm⟩
theorem subspace_data_structure.mono (h : subspace_data_structure d f) (l : d ≤ d') : subspace_data_structure d' f := h.imp fun _ a => ⟨a.1.trans l, a.2⟩
theorem subspace_data_structure.add : subspace_data_structure d f → subspace_data_structure d g → subspace_data_structure d fun v => f v + g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P + Q, (totalDegree_add _ _).trans (max_le a a'), fun v => by rw [map_add, ← b, ← b']⟩
theorem subspace_data_structure.mul : subspace_data_structure d f → subspace_data_structure d' g → subspace_data_structure (d + d') fun v => f v * g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add a a'), fun v => by rw [map_mul, ← b, ← b']⟩
theorem subspace_data_structure.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, subspace_data_structure d (f j)) : subspace_data_structure d fun v => ∑ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 0
  | cons a T n ih => simpa only [Finset.sum_cons] using (h a).add ih
theorem subspace_data_structure.height_prod_le {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, subspace_data_structure d (f j)) :
    subspace_data_structure (T.card * d) fun v => ∏ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 1
  | cons a T n ih => simpa only [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm] using (h a).mul ih
def main_structure_graded_algebra_evaluation_complex (d : ℕ) (M : (Fin N → ℂ) → Matrix κ κ ℂ) : Prop := ∀ i j, subspace_data_structure d fun v => M v i j
omit [Fintype κ] [DecidableEq κ] in
theorem main_structure_graded_algebra_evaluation_complex.const (a : Matrix κ κ ℂ) : main_structure_graded_algebra_evaluation_complex (N := N) d fun _ => a := fun _ _ => .const _
omit [Fintype κ] [DecidableEq κ] in
theorem main_structure_graded_algebra_evaluation_complex.add (h : main_structure_graded_algebra_evaluation_complex d M) (h' : main_structure_graded_algebra_evaluation_complex d M') : main_structure_graded_algebra_evaluation_complex d fun v => M v + M' v := fun i j => (h i j).add (h' i j)
omit [DecidableEq κ] in
theorem main_structure_graded_algebra_evaluation_complex.mul (h : main_structure_graded_algebra_evaluation_complex d M) (h' : main_structure_graded_algebra_evaluation_complex d' M') : main_structure_graded_algebra_evaluation_complex (d + d') fun v => M v * M' v := fun i j => .height_sum_le_bounded_arithmetic_instances_3 _ fun k => (h i k).mul (h' k j)
theorem main_structure_graded_algebra_evaluation_complex.det (h : main_structure_graded_algebra_evaluation_complex d M) : subspace_data_structure (Fintype.card κ * d) fun v => (M v).det := by
  simp only [det_apply']
  exact .height_sum_le_bounded_arithmetic_instances_3 _ fun σ => ((subspace_data_structure.const (d := 0) _).mul (.height_prod_le _ fun k => h (σ k) k)).mono (zero_add _).le
theorem subspace_data_structure.lift_zero_mem (h : subspace_data_structure d f) {W : Type} (c : W → Fin N → ℂ) :
    f ∘ c ∈ Submodule.span ℂ (Set.range fun (μ : Fin N → Fin (d + 1)) x => ∏ j, c x j ^ (μ j : ℕ)) := by
  obtain ⟨P, a, b⟩ := h
  rw [show f ∘ c = ∑ m ∈ P.support, P.coeff m • fun x => ∏ j, c x j ^ m j from funext fun x =>
    (b _).trans ((eval_eq' _ _).trans (by rw [Finset.sum_apply]; rfl))]
  exact Submodule.sum_mem _ fun m e => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => ⟨m j, Nat.lt_succ_of_le
    (((monomial_le_degreeOf j e).trans (degreeOf_le_totalDegree P j)).trans a)⟩, rfl⟩)
theorem nat_exp_growth_bound {W : Type} (c : W → Fin N → ℂ) {ρ : ℕ} {f : Fin ρ → W → ℂ} (l : LinearIndependent ℂ f)
    (h : ∀ a, ∃ g, subspace_data_structure d g ∧ f a = g ∘ c) : ρ ≤ (d + 1) ^ N := by
  classical
  have := linearIndependent_le_span' _ l _ (Set.range_subset_iff.2 fun a => let ⟨_, p, e⟩ := h a; e ▸ p.lift_zero_mem c)
  rw [Cardinal.mk_fin, Nat.cast_le] at this
  exact this.trans ((Fintype.card_range_le _).trans_eq (by simp))
theorem double_exp_le_ackermann {a x : ℕ} (h : a ≤ 2 ^ (2 * (x + 2) ^ 2)) : a ≤ ack 6 x := by
  have k : 2 * (x + 2) ^ 2 + 2 ≤ 2 ^ (x + 1 + 3) := by
    clear h
    induction x with
    | zero => norm_num
    | succ x ih => rw [show 2 ^ (x + 1 + 1 + 3) = 2 ^ (x + 1 + 3) * 2 from pow_succ _ _]; generalize 2 ^ (x + 1 + 3) = y at ih; nlinarith [Nat.zero_le (x * x)]
  refine (((ack_ack_lt_ack_max_add_two 3 3 (x + 1)).le.trans (ack_succ_right_le_ack_succ_left 5 x)).trans' ?_)
  have := Nat.pow_le_pow_right two_pos k
  have p : 0 < 2 ^ (2 * (x + 2) ^ 2) := by positivity
  have q : 0 < (x + 2) ^ 2 := by positivity
  rw [pow_add] at this
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)]
  omega
end

theorem cell_dimension_bound {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem evaluation_degree_factorization {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) (g : sq_matrix D.n ℂ) : ∃ f, subspace_data_structure (D.n * 2) f ∧ ∀ y ∈ D.X, D.twisted_determinant g y = f (c.cd y) := by
  have a : main_structure_graded_algebra_evaluation_complex 1 fun v => ad D.L ℂ (c.B *ᵥ v) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact .height_sum_le_bounded_arithmetic_instances_3 _ fun k => subspace_data_structure.mul (d := 1) (d' := 0) (.height_sum_le_bounded_arithmetic_instances_3 _ fun l => subspace_data_structure.mul (d := 0) (d' := 1) (.const _) (.projection_2 l)) (.const _)
  have b : main_structure_graded_algebra_evaluation_complex 2 fun v => D.e2 (c.B *ᵥ v) := ((main_structure_graded_algebra_evaluation_complex.const 1).add fun i j => (a i j).mono one_le_two).add fun i j => by
    simp only [sq]
    exact subspace_data_structure.mul (d := 0) (d' := 2) (.const _) (a.mul a i j)
  exact ⟨_, ((((main_structure_graded_algebra_evaluation_complex.const (d := 0) (D.filter_add_step D.y₀ * g)).mul b).mul (main_structure_graded_algebra_evaluation_complex.const (d := 0) (D.filter_add_step D.y₀))).add
    (.const (1 - D.filter_add_step D.y₀))).det.mono (by rw [Fintype.card_fin]), fun y hy => by rw [(c.bij.2 y hy).2.2]; rfl⟩
theorem independent_evaluations_bound {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) {W : Set (vec_2 D.n ℝ)} (h : W ⊆ D.X) {ρ : ℕ} {g : Fin ρ → sq_matrix D.n ℂ}
    (i : ∀ b : Fin ρ → ℂ, (∀ x ∈ W, ∑ a, b a * D.twisted_determinant (g a) x = 0) → b = 0) : ρ ≤ A 1 D.n := by
  have l : LinearIndependent ℂ fun a (x : W) => D.twisted_determinant (g a) x := Fintype.linearIndependent_iff.2 fun b z =>
    congrFun (i b fun x m => (Finset.sum_apply (⟨x, m⟩ : W) _ fun a => b a • fun x : W => D.twisted_determinant (g a) x).symm.trans (congrFun z _))
  have n := cell_dimension_bound c
  refine double_exp_le_ackermann ((nat_exp_growth_bound (fun x : W => c.cd x) l fun a => (evaluation_degree_factorization c (g a)).imp fun f p =>
    ⟨p.1, funext fun x => p.2 x (h x.2)⟩).trans ?_)
  exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
theorem iterate_composed_bound (N i : ℕ) : ∀ b, main_result_step_two N i b ≤ 4 ^ i * (N + i + b + 2) := by
  induction i with
  | zero => exact fun b => by rw [main_result_step_two]; omega
  | succ i ih =>
    intro b
    have := ih (2 * b + 2)
    have := Nat.le_mul_of_pos_left (N + i + b) (Nat.pow_pos (n := i) four_pos)
    rw [main_result_step_two, pow_succ]
    generalize 4 ^ i = y at *
    nlinarith [Nat.zero_le (y * N), Nat.zero_le (y * i), Nat.zero_le (y * b)]
theorem analytic_composition_derivative_bound (i N : ℕ) : ∃ c ≤ 4 ^ i * (N + i + 1 + 2), ∀ s (A : algebraic_element s → Fin s → algebraic_element s) p (z : algebraic_element s → algebraic_element N) (r B x : ℝ),
    AnalyticAt ℂ A p → AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x → ∀ F : algebraic_element N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) →
      (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) → (∀ j, iterated_derivative_norm_bound A i (fun w => z w j - z p j) p x) →
        iterated_derivative_norm_bound A i (fun w => F (z w)) p ((2 * B * x / r) ^ c) := ⟨_, iterate_composed_bound N i 1, fun s A p z r B x hA hz height_zero_real r1 germ_valuation_axioms x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ height_zero_real.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) height_zero_real r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact fun F a b c => (poly_q_is hK hA hz height_zero_real a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).2⟩
theorem extract_witness_from_existential_bounded_field_degree_framework {N n s i c : ℕ} (h : N ≤ n) (l : c ≤ 4 ^ i * (N + i + 1 + 2)) : c * Fintype.card (matrix_entries_in_subring_factorization_bound_matrix_iterates s i) * 2 ≤ A 2 (s + i + n) := by
  refine (double_exp_le_ackermann ?_).trans (lt_ack_right 6 _).le
  have k : Fintype.card (matrix_entries_in_subring_factorization_bound_matrix_iterates s i) ≤ (i + 1) ^ s := (Fintype.card_subtype_le _).trans_eq (by simp)
  calc _ ≤ (2 ^ 2) ^ i * 2 ^ (N + i + 1 + 2) * (2 ^ i) ^ s * 2 ^ 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (l.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
        (k.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)
theorem move {D : data_bundle_almost_complex_lattice_automorphic} {U y₁ y₂} (h : D.compatible_tau_lie U y₁) (m : y₂ ∈ D.shifted_set U y₁) : D.compatible_tau_lie U y₂ ∧ D.shifted_set U y₁ = D.shifted_set U y₂ :=
  ⟨⟨m.1, h.2.1, fun x e => by
    rw [← sub_add_cancel y₂ y₁, L.ad_additive_adjoint_structure_constants, add_mulVec]
    exact add_mem (L.sub_implies_lie_sub h.2.1 _ m.2 _ (L.coe_mem_real_span e)) (h.2.2 x e)⟩, Set.ext fun y => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel y y₂ y₁]; exact (real_span_lie U).add_mem_iff_left m.2⟩

set_option maxHeartbeats 400000 in
theorem filtration_decomposition_implies_local_coordinate_bound (cn : image_density_property) : local_coordinate_bound_statement := fun D c U y₀ hU₀ => by
  obtain ⟨d, Q, hQ⟩ := exists_bounded_degree_polynomial_approximation c
  obtain ⟨ρ, g, g1, g2⟩ := finite_span_on_subset c (W := D.shifted_set U y₀) fun _ => And.left
  refine ⟨ρ, independent_evaluations_bound c (fun _ => And.left) g1, g, g1, fun y₁ m₁ s i ρ' σ P => ?_⟩
  obtain ⟨hU, S_maps_basis_into_U⟩ := move hU₀ m₁
  rw [S_maps_basis_into_U] at g1 g2 ⊢
  have jet_implies := ultraproduct_germs_and_hyperfilter.analytic_det_one_holds
  obtain ⟨c1, -, -, -, _, _, c2, -⟩ := cn D
  obtain ⟨n, hn, symplectic_block_from_XZ⟩ := analytic_composition_derivative_bound i c.N
  have pa : ∀ (P : is_mvpolynomial_family c.N) v, AnalyticAt ℂ (eval · P) v := fun P v => AnalyticOnNhd.eval_mvPolynomial P v trivial
  obtain ⟨r, height_zero_real, r1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ ball (c.cd y₁) r ⊆ c.Ω := by
    obtain ⟨r, a, b⟩ := isOpen_iff.1 c.op.1 _ (c.bij.2 _ hU.1).1
    exact ⟨min r 1, lt_min a one_pos, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans b⟩
  obtain ⟨B, germ_valuation_axioms, hB⟩ : ∃ B ≥ 1, ∀ v ∈ c.Ω, ∀ j, ‖eval v (Sum.elim (fun a => Q (g a)) P j)‖ ≤ B := by
    obtain ⟨B, h⟩ := c.op.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun j v _ => (pa (Sum.elim (fun a => Q (g a)) P j) v).continuousAt.continuousWithinAt)
    exact ⟨max B 1, le_max_right _ _, fun v m j => le_max_of_le_left ((norm_le_pi_norm _ j).trans (h v (subset_closure m)))⟩
  have etale_lifting : B ≤ 2 ^ d * B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have hb := extract_witness_from_existential_bounded_field_degree_framework (cell_dimension_bound c) hn (s := s)
  generalize hk : Fintype.card (matrix_entries_in_subring_factorization_bound_matrix_iterates s i) = k at hb
  refine ⟨(k.factorial * (2 * (2 ^ d * B) / r) ^ (n * k)) ^ 2 / inner_product_of_Z_up D y₁ ^ ρ, n * k * 2, hb, fun y hy => ?_⟩
  obtain ⟨t, submonoid_element_is_nonsingular, tt, rfl, iterated_power_tower_bounded_height_finiteness⟩ := ultraproduct_germs_and_hyperfilter.mid D U y₁ hU y hy
  refine ⟨t, submonoid_element_is_nonsingular, tt, rfl, fun z w A x hz hA e ev x1 hj => ?_⟩
  have t2 : ∀ x, t *ᵥ t *ᵥ x = x := fun x => by rw [mulVec_mulVec, tt, one_mulVec]
  have co := fun x hx => c1 _ (ultraproduct_germs_and_hyperfilter.map_ofReal_preserves submonoid_element_is_nonsingular.1) x hx _ (ultraproduct_germs_and_hyperfilter.map_ofReal_preserves_action submonoid_element_is_nonsingular hx)
  choose M hM using fun a => g2 (g a * t.map ofReal)
  have M2 : of M * of M = 1 := Matrix.ext fun a => congrFun (sub_eq_zero.1 (g1 ((of M * of M) a - (1 : sq_matrix ρ ℂ) a) fun x hx => by
    have := (co x hx.1).2.1 (g a * t.map ofReal)
    rw [mul_assoc, ultraproduct_germs_and_hyperfilter.map_ofReal_inverse tt, mul_one, hM a _ (iterated_power_tower_bounded_height_finiteness x hx), Finset.sum_mul] at this
    simp only [mul_assoc, ← (co x hx.1).2.1, hM _ x hx, Finset.mul_sum] at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, of_apply, Finset.sum_mul, mul_assoc, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (Finset.sum_comm.trans this.symm)))
  have good_point_struct : ‖(of M).det‖ ^ 2 = 1 := by rw [sq, ← norm_mul, ← det_mul, M2, det_one, norm_one]
  obtain ⟨ring_int_embedding, -, delta_x_expansion_sum⟩ := co y₁ hU.1
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
    inv_eq_right_inv (ultraproduct_germs_and_hyperfilter.map_ofReal_inverse tt), ultraproduct_germs_and_hyperfilter.map_ofReal_inverse tt, mul_one] at delta_x_expansion_sum
  have product_triple_homomorphism : ρ ≠ 0 := by
    rintro rfl
    exact (g2 _).elim fun b h => ring_int_embedding (h y₁ ⟨hU.1, by simp⟩)
  have h_cover_eq := e ▸ (c.bij.2 _ hy.1).1
  have boolean_component_weight := (jet_implies D c t submonoid_element_is_nonsingular _ h_cover_eq).1.fun_comp hz
  have v0 : c.cd (t *ᵥ c.pt (z w)) = c.cd y₁ := by rw [e, (c.bij.2 _ hy.1).2.1, t2]
  have h_eventually := hz.continuousAt.eventually (c.op.1.mem_nhds h_cover_eq)
  have q0 := (hQ (t.map ofReal)).2
  generalize hκ : D.twisted_determinant (t.map ofReal) y₁ = κ at ring_int_embedding delta_x_expansion_sum
  obtain ⟨G, h_main_conjunction, G2⟩ : ∃ G : Fin ρ ⊕ Fin ρ' → algebraic_element c.N → ℂ, (∀ a, G (.inl a) = (eval · (Q (g a)))) ∧ ∀ b, G (.inr b) = fun v =>
    eval v (Q (t.map ofReal)) / κ * eval (c.cd (t *ᵥ c.pt v)) (P b) := ⟨Sum.elim _ _, fun _ => rfl, fun _ => rfl⟩
  have apply_martingale_transform : ∀ j, ∀ v ∈ ball (c.cd y₁) r, AnalyticAt ℂ (G j) v ∧ ‖G j v‖ ≤ 2 ^ d * B := by
    rintro (a | b) v m
    · exact h_main_conjunction a ▸ ⟨pa _ _, (hB v (hr m) (.inl a)).trans etale_lifting⟩
    rw [G2]
    refine ⟨(pa _ _).div_const.fun_mul ((pa _ _).fun_comp (jet_implies D c t submonoid_element_is_nonsingular v (hr m)).1), norm_mul_le_of_le ?_
      (hB _ (c.bij.2 _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 v (hr m)).1)).1 (.inr b))⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 ring_int_embedding), ← hκ, q0 _ hU.1]
    exact of_card_le_r (hQ _).1 (fun u m => by
      rw [← (c.bij.1 u (hr m)).2, ← q0 _ (c.bij.1 u (hr m)).1]; exact (co _ (c.bij.1 u (hr m)).1).1) m
  rw [← v0] at apply_martingale_transform hj
  have := analytic_linear_system_norm_bound (h := fun w' => eval (c.cd (t *ᵥ c.pt (z w'))) (Q (t.map ofReal)) / κ) (f := row_at_label c g P σ z)
    (g := fun μ w' => G (σ μ) (c.cd (t *ᵥ c.pt (z w')))) (M := (fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1).submatrix σ σ) hA
    ((pa _ _).fun_comp boolean_component_weight).div_const (by rw [v0, ← q0 _ hU.1, hκ, div_self ring_int_embedding]) (fun μ => by
      rw [row_at_label]
      rcases σ μ with a | b
      · exact ((pa (Q (g a)) _).fun_comp hz).congr (h_eventually.mono fun u m => by
          rw [Sum.elim_inl, (hQ _).2 _ (c.bij.1 _ m).1, (c.bij.1 _ m).2])
      · exact (pa _ _).fun_comp hz) (fun μ => ((apply_martingale_transform (σ μ) _ (mem_ball_self height_zero_real)).1.comp_of_eq boolean_component_weight rfl :)) ((ev.and h_eventually).mono fun u m μ => by
      have a1 := iterated_power_tower_bounded_height_finiteness _ m.1
      refine .trans ?_ (σ.sum_comp fun l => fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1 l (σ μ) * G l (c.cd (t *ᵥ c.pt (z u)))).symm
      rw [row_at_label, Fintype.sum_sum_type]
      simp only [h_main_conjunction, G2, (c.bij.2 _ a1.1).2.1, t2, (c.bij.1 _ m.2).2, ← (hQ _).2 _ a1.1]
      rcases σ μ with a | b
      · have := ((co _ a1.1).2.1 (g a)).symm.trans (hM a _ a1)
        rw [t2] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this]
        ring
      · simp [Matrix.one_apply]) fun μ => (symplectic_block_from_XZ s A w _ r _ x hA boolean_component_weight height_zero_real r1 (etale_lifting.trans' germ_valuation_axioms) x1) _ (fun v m => (apply_martingale_transform _ v m).1)
        (fun v m => (apply_martingale_transform _ v m).2) hj
  rw [hk, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_transpose, Fintype.card_fin, norm_mul,
    norm_pow, norm_inv, ← pow_mul] at this
  exact fin (norm_nonneg _) this good_point_struct delta_x_expansion_sum (c2 _ hy.1).1 (c2 _ hy.1).2.1 (norm_pos_iff.2 ring_int_embedding) product_triple_homomorphism

end fast_growing_bounds_algebraic.Z.polynomial_function_degree_bounds
