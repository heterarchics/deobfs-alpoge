import Proofs.polynomial_degree_tower
import Proofs.jacobian_height_bounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.C.jacobian_nonvanishing_height_bounds
open MvPolynomial hiding funext
open Module height_chain_conjectures.approximation_germ_main
open Matrix hiding map
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation)
noncomputable section

theorem norm_compatible_with_embedding {L ι : Type} [Field L] [NumberField L] [Fintype ι] (j : L →+* dual_algebraic_closure_Q) (x : ι → L) : weighted_sum_sieve_parameters_and_approximation (j ∘ x) = height_chain_conjectures.log_house x :=
  height_chain_conjectures.X.height_of_composed_vector j x
theorem norm_dominated_by_generator {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → dual_algebraic_closure_Q} {y : κ → dual_algebraic_closure_Q}
    (a : ∀ a, y a = 0 ∨ ∃ b, y a = x b ∨ y a = -x b) : weighted_sum_sieve_parameters_and_approximation y ≤ weighted_sum_sieve_parameters_and_approximation x := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := height_chain_conjectures.X.lifts_to_number_field x y
  rw [norm_compatible_with_embedding, norm_compatible_with_embedding]
  exact height_chain_conjectures.normalized_log_height_dominated_le fun b => (a b).imp (map_eq_zero j).1 fun ⟨c, u⟩ =>
    ⟨c, u.imp (fun v => j.injective v) fun v => j.injective (v.trans (map_neg j _).symm)⟩
theorem homogeneous_coeff_reconstruction {L : Type} [Field L] {m : ℕ} {P : Fin 3 → height_chain_conjectures.embedding_data_multivariate_system_framework L 1} (b : ∀ i, (P i).IsHomogeneous m) :
    height_chain_conjectures.T.main_result_134 (fun p : height_chain_conjectures.T.extended_index_type_sieve_bilinear_intersection_axioms m => (P p.1).coeff (Finsupp.equivFunOnFinite.symm fun i => p.2 i)) = P := funext fun i => by
  unfold height_chain_conjectures.T.main_result_134 height_chain_conjectures.extended_model
  exact dehomogenization (σ := Fin (1 + 1)) (b i)
theorem ht : height_axiom_structure (k := dual_algebraic_closure_Q) @weighted_sum_sieve_parameters_and_approximation where
  sub := norm_dominated_by_generator
  mul := height_chain_conjectures.X.height_mul_le_add_homogeneous_ideal_membership_4
  lin := fun {ι κ _ _} A x => by
    obtain ⟨L, _, _, j, A, x, rfl, rfl⟩ := height_chain_conjectures.X.lifts_to_number_field A x
    rw [show (fun l => ∑ i, (j ∘ A) (l, i) * (j ∘ x) i) = j ∘ fun l => ∑ i, A (l, i) * x i from funext fun l => by simp,
      norm_compatible_with_embedding, norm_compatible_with_embedding, norm_compatible_with_embedding]
    cases isEmpty_or_nonempty κ
    · exact (height_chain_conjectures.normalized_log_height_dominated_le fun _ => .inl (Fintype.sum_empty _)).trans
        (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (height_chain_conjectures.height_nonneg_height_bounds_and_polynomial_evaluation _)))
    · exact height_chain_conjectures.normalized_log_height_linear_combination_le A x
  smul := fun x _ => reduction_valuation_roth.height_smul_invariant_reduction_valuation_roth x
  one := reduction_valuation_roth.height_const_zero 1
  mono := height_chain_conjectures.X.height_eval_monomial_bound_homogeneous_ideal_membership_4
  small := fun {ρ κ _} R J eisenstein_lambert_series a v v0 z => by
    obtain ⟨β, s, -, e, i⟩ := exists_linearIndependent' dual_algebraic_closure_Q R
    have := i.finite_of_isNoetherian
    have := Fintype.ofFinite β
    obtain ⟨L, _, _, j, A, v, u, rfl⟩ := height_chain_conjectures.X.lifts_to_number_field (fun p : β × κ => R (s p.1) p.2) v
    have r : ∀ b, R (s b) = j ∘ fun c => A (b, c) := fun b => funext fun c => congrFun u (b, c)
    have d : ∀ b w, R (s b) ⬝ᵥ j ∘ w = j ((fun c => A (b, c)) ⬝ᵥ w) := fun b w => by rw [r, j.map_dotProduct]
    obtain ⟨w, kronecker_delta_index, period_matrix_col0, period_matrix_col1⟩ := height_chain_conjectures.small (fun b c => A (b, c)) eisenstein_lambert_series (fun b => (norm_compatible_with_embedding j _).ge.trans (r b ▸ a (s b))) LinearMap.id
      ⟨v, fun x => v0 (funext fun c => (map_eq_zero j).2 (congrFun x c)), fun b => (map_eq_zero j).1 ((d b v).symm.trans (z _))⟩
    refine ⟨j ∘ w, fun x => kronecker_delta_index (funext fun c => (map_eq_zero j).1 (congrFun x c)), fun l => ?_, (norm_compatible_with_embedding j w).trans_le period_matrix_col1⟩
    have : R l ∈ Submodule.span dual_algebraic_closure_Q (Set.range (R ∘ s)) := e ▸ Submodule.subset_span ⟨l, rfl⟩
    generalize R l = y at this
    induction this using Submodule.span_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact (d b w).trans ((map_eq_zero j).2 (period_matrix_col0 b))
    | zero => exact zero_dotProduct _
    | add x y _ _ p q => rw [add_dotProduct, p, q, add_zero]
    | smul c x _ p => rw [smul_dotProduct, p, smul_zero]
  root := fun {q P e m} a b n t z => by
    have u := homogeneous_coeff_reconstruction b
    refine (height_chain_conjectures.T.eval_root_degree_bound a _ (u.symm ▸ n) (u.symm ▸ z)).trans (add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (norm_dominated_by_generator fun p => or_iff_not_imp_left.2 fun w => ?_) e.cast_nonneg) _) _)
    exact ⟨⟨p.1, _, mem_support_iff.2 w⟩, .inl rfl⟩
variable {ι : Type} [Fintype ι] {N e m D : ℕ} {S : ℝ}
omit [Fintype ι] in
theorem nonvanishing_of_condition {P : ι → exponential_map_posdef N} (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : P ≠ 0 := fun z => one_ne_zero (n 1 fun i => by simp [z])
theorem D_orthogonal_to_basis {P : ι → exponential_map_posdef N} (g : ∀ i, (P i).IsHomogeneous e) (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) : proportional_homogeneous_family e P := fun G h c => by
  obtain ⟨r, q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := E291425.nullstellensatz_homogeneous P e g n
  have a : ∀ i j, X i ^ (r + e) * G j = (∑ l, q i l * G l) * P j := fun i j => by
    rw [← existence_of_t_and_pi, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (nonvanishing_of_condition n)
  obtain ⟨t, u⟩ := (height_chain_conjectures.homogeneous_injective_system.power_sum_product_bound dual_algebraic_closure_Q N (r + e)).ae_proportional (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (field_extension_valuation_closure i l).mul (h l)) fun i l => mul_right_cancel₀ hj (by
      rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (r + e) (X_ne_zero 0)) (by rw [a, u, ← mul_assoc, mul_comm _ (C t)]; rfl)⟩
theorem height_bound_for_homogeneous_polys {P : ι → exponential_map_posdef 1} (c : Fintype.card ι ≤ 3) (m0 : 0 < m) (d : m ≤ D) (g : ∀ i, (P i).IsHomogeneous m)
    (n : ∀ y, (∀ i, eval y (P i) = 0) → y = 0) {Y : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower 1)} (det_nonzero_adjoin : height_chain_conjectures.field_data (2 * D) Y) (s : 1 ≤ S)
    (b : ∀ x ∈ Y, weighted_sum_sieve_parameters_and_approximation x + weighted_sum_sieve_parameters_and_approximation (fun i => eval x (P i)) ≤ S) :
    ratio_le_sum_cross @weighted_sum_sieve_parameters_and_approximation P ≤ (156 * D ^ 4 : ℕ) * S ∧ ∀ t, jacobian_rank_deficient P t → weighted_sum_sieve_parameters_and_approximation t ≤ (352 * D ^ 4 : ℕ) * S := by
  have d1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (m0.trans_le d)
  have d2 : (m : ℝ) ≤ D := Nat.cast_le.2 d
  have a := ht.height_bound_from_homogeneous_system g (nonvanishing_of_condition n) (D_orthogonal_to_basis g n) (fun G u => height_chain_conjectures.spanning_set_iff_vanishing.1 det_nonzero_adjoin G _ u (by omega)) (J := D * S) (by positivity) (fun x y => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b x y) D.cast_nonneg)
    rw [mul_add, add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right d2 (reduction_valuation_roth.abs_log_height_nonneg _)) (le_mul_of_one_le_left (reduction_valuation_roth.abs_log_height_nonneg _) d1))
    (c := 12 * D ^ 2) (by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul c (Nat.pow_le_pow_left (show m + 1 ≤ 2 * D by omega) _)).trans_eq (by ring))
  have r := zmod4_eval_ring_hom (a := 12) (j := 1) d1 s
  push_cast at a r ⊢
  refine ⟨by linarith, fun t u => ?_⟩
  have := ht.height_bound_two_variable m0 g (D_orthogonal_to_basis g n) (not_forall.1 fun z => one_ne_zero (congrFun (n _ z) 0)) u
  have : (m : ℝ) ^ 2 ≤ D ^ 4 * S := ((pow_le_pow_left₀ m.cast_nonneg d2 2).trans (pow_le_pow_right₀ d1 (by norm_num))).trans
    (le_mul_of_one_le_right (by positivity) s)
  linarith
theorem exists_factor_with_nonvanishing_composition (φ : ℕ → monomial_map_structure 1) (k : ℕ) {t} (u : jacobian_rank_deficient (comp φ k).F t) : ∃ i < k, jacobian_rank_deficient (φ i).F ((comp φ i).primrec_fst_of_tuple t) := by
  induction k with
  | zero => exact (jacobian_of_variables_full_rank u).elim
  | succ k ih => exact (jacobian_rank_deficient.comp u).elim (fun v => let ⟨i, a, b⟩ := ih v; ⟨i, by omega, b⟩) fun v => ⟨k, by omega, v⟩

structure full_setup_structure (f : monomial_map_structure 2) (J : ℕ) extends auxiliary_sequence_data f (3 * J) where
  (D C₀ : ℕ)
  (U τ : ℝ)
  X : ℕ → Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower 1)
  two : 2 ≤ f.d
  one : 1 ≤ τ ∧ 1 ≤ U
  le : ∀ j ≤ 3 * J, m j ≤ D
  gen : ∀ j ≤ 3 * J, height_chain_conjectures.field_data (2 * (f.d ^ 2 * D ^ 2)) (X j)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, weighted_sum_sieve_parameters_and_approximation t ≤ τ ∧ weighted_sum_sieve_parameters_and_approximation (scaled_y0 (ι j) t) ≤ U
  mapped_sub : ∀ j < 3 * J, ∀ t ∈ X j, weighted_sum_sieve_parameters_and_approximation ((φ j).primrec_fst_of_tuple t) ≤ τ
  ge : ∀ j < 3 * J, ∀ z, (φ j).d * weighted_sum_sieve_parameters_and_approximation z ≤ weighted_sum_sieve_parameters_and_approximation ((φ j).primrec_fst_of_tuple z) + C₀ * (τ + 1)
namespace full_setup_structure
variable {f : monomial_map_structure 2} {J j k : ℕ} (c : full_setup_structure f J) {t : affine_space_over_algebraic_closure_polynomial_degree_height_tower 1}
def W : ℝ := c.τ + c.U / f.d ^ J
def Φ (j k : ℕ) : monomial_map_structure 1 := comp (fun i => c.φ (j + i)) k
def θ (u : ℕ) : ℝ := ((2 * c.C₀ + (u + 704 * f.d ^ 8)) * c.D ^ 7 : ℕ) * c.W
theorem D_at_least_one : 1 ≤ c.D := (c.pr 0).to_nat_primrec.trans_le (c.le 0 (Nat.zero_le _))
theorem tau_le_W : c.τ ≤ c.W := le_add_of_nonneg_right (div_nonneg (zero_le_one.trans c.one.2) (by positivity))
theorem valuation_matrix_bounds : 1 ≤ c.τ + c.U := by linarith [c.one.1, c.one.2]
theorem integral_dependence_pred : c.τ + c.U ≤ f.d ^ J * c.W := real_inequality_convexity (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)) (zero_le_one.trans c.one.1)
theorem lift_2 (a : j + k ≤ 3 * J) {B n u : ℕ} (b : weighted_sum_sieve_parameters_and_approximation ((c.Φ j k).primrec_fst_of_tuple t) ≤ B * (f.d ^ k * c.W)) (n1 : 1 ≤ n)
    (e : B ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : weighted_sum_sieve_parameters_and_approximation t ≤ n * c.θ u := by
  have sc_inv_lam_pow_le_one := c.one.1
  have : ∀ k, j + k ≤ 3 * J → (f.d : ℝ) ^ k * (c.m j * weighted_sum_sieve_parameters_and_approximation t - c.D * (c.C₀ * (c.τ + 1))) ≤
      c.m (j + k) * weighted_sum_sieve_parameters_and_approximation ((c.Φ j k).primrec_fst_of_tuple t) - c.D * (c.C₀ * (c.τ + 1)) := fun k => by
    induction k with
    | zero => exact fun _ => by rw [pow_zero, one_mul, show (c.Φ j 0).primrec_fst_of_tuple t = t from funext fun i => aeval_X _ _]; rfl
    | succ k ih =>
      intro a
      rw [pow_succ, show (c.Φ j (k + 1)).primrec_fst_of_tuple t = (c.φ (j + k)).primrec_fst_of_tuple ((c.Φ j k).primrec_fst_of_tuple t) from E291425.homogeneous_injective_system.compose_eval_morphism_pullback_composition _ _ _]
      exact valuation_map_eq_val (ih (by omega)) (by exact_mod_cast (c.step (j + k) a).1) (c.ge _ a _) (Nat.cast_nonneg _)
        (Nat.cast_le.2 (c.le _ a)) (by exact_mod_cast c.two) (by positivity)
  refine (valuation_map_unique (this k a) (pow_pos (Nat.cast_pos.2 f.d_pos) _) (Nat.one_le_cast.2 (c.pr j).to_nat_primrec) (Nat.cast_le.2 (c.le _ a))
    (Nat.cast_nonneg _) (reduction_valuation_roth.abs_log_height_nonneg _) (reduction_valuation_roth.abs_log_height_nonneg _) (Nat.cast_nonneg _) b sc_inv_lam_pow_le_one c.tau_le_W).trans ?_
  rw [θ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast jacobian_nonvanishing_height_bounds.poly_g_bound c.D_at_least_one n1 e) (zero_le_one.trans (sc_inv_lam_pow_le_one.trans c.tau_le_W))
theorem height_bound_for (a : j ≤ 3 * J) : ratio_le_sum_cross @weighted_sum_sieve_parameters_and_approximation (c.ι j) ≤ (156 * c.D ^ 4 : ℕ) * (c.τ + c.U) ∧
    ∀ t, jacobian_rank_deficient (c.ι j) t → weighted_sum_sieve_parameters_and_approximation t ≤ (352 * c.D ^ 4 : ℕ) * (c.τ + c.U) :=
  height_bound_for_homogeneous_polys (Fintype.card_fin 3).le (c.pr j).to_nat_primrec (c.le j a) (c.pr j).hom.1 (c.pr j).nz ((c.gen j a).mono (Nat.mul_le_mul_left _
    ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)))) subset_rfl) c.valuation_matrix_bounds
    fun x y => add_le_add (c.low j a x y).1 (c.low j a x y).2
theorem pull (a : j + k ≤ 3 * J) {V : exponential_map_posdef 2} (v : V.IsHomogeneous e) : ∃ x : dual_algebraic_closure_Q, x ≠ 0 ∧
    (c.Φ j k).pull (bind₁ (c.ι (j + k)) V) = C x * bind₁ (c.ι j) ((f.pow k).pull V) :=
  let ⟨x, x0, w⟩ := (swap_sum_components f _ c.toauxiliary_sequence_data j k a).2
  ⟨x ^ e, pow_ne_zero _ x0, (bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · V) (funext w)).trans (E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 v (C x) _)).trans
    (congrArg₂ _ (map_pow C x e).symm (bind₁_bind₁ _ _ _).symm))⟩
theorem R_zero_function (a : j ≤ 2 * J) {V : exponential_map_posdef 2} (v : V.IsHomogeneous e) (eval2_hom_from_base : e ≤ k) {H n u : ℕ} (h : poly_norm V ≤ H * (c.τ + c.U))
    (q : ¬ c.q (j + J) ∣ V) (z : eval (scaled_y0 (c.ι j) t) ((f.pow J).pull V) = 0) (n1 : 1 ≤ n)
    (l : (k + 2) ^ 3 * c.D ^ 2 + (H + k * (156 * c.D ^ 4)) ≤ n * ((u + 704 * f.d ^ 8) * c.D ^ 6)) : weighted_sum_sieve_parameters_and_approximation t ≤ n * c.θ u := by
  have b : j + J ≤ 3 * J := by omega
  obtain ⟨x, -, w⟩ := c.pull b v
  refine c.lift_2 b ((ht.root v (c.pr _).hom.1 (mt (bind1_eq_zero_iff_dvd (c.pr _) v).1 q) _ (((c.Φ j J).pull_aeval_commute t _).symm.trans (by
    rw [w, map_mul]; exact mul_eq_zero_of_right _ ((eval_substitution_bind _ _ _).symm.trans z)))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left c.integral_dependence_pred (Nat.cast_nonneg _)))) n1 l
  conv_rhs => rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul k, add_mul, add_mul, mul_assoc]
  exact add_le_add ((Nat.cast_le.2 (term_nat_zero c.D_at_least_one (c.le _ b) eval2_hom_from_base)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) c.valuation_matrix_bounds))
    (add_le_add h (mul_le_mul (Nat.cast_le.2 eval2_hom_from_base) (c.height_bound_for b).1 (reduction_valuation_roth.abs_log_height_nonneg _) (Nat.cast_nonneg _)))
theorem analytic_one (a : j ≤ 2 * J) {V : exponential_map_posdef 2} (v : irreducible_bounded_degree k V) {u : ℕ} (h : poly_norm V ≤ k * (u * c.U)) (q : ¬ c.q (j + J) ∣ V)
    (z : eval (scaled_y0 (c.ι j) t) ((f.pow J).pull V) = 0) : weighted_sum_sieve_parameters_and_approximation t ≤ (k + 2) ^ 3 * c.θ u := by
  exact_mod_cast c.R_zero_function a v.1.2 v.2 (H := k * u) (h.trans (by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one.trans c.one.1)) (Nat.cast_nonneg _))) q z
    (Nat.pow_pos (Nat.succ_pos _)) (real_combined_power_bound c.D_at_least_one (Nat.pow_pos f.d_pos))
theorem two_nat_definable {i : ℕ} (a : i ≤ 2 * J) (b : j ≤ 2 * J) (n : i ≠ j) (u : ℕ) (z : eval (scaled_y0 (c.ι j) t) (c.q i) = 0) : weighted_sum_sieve_parameters_and_approximation t ≤ c.θ u := by
  have l : i + J ≤ 3 * J := by omega
  have p := c.pr (i + J)
  have d := c.le _ l
  have d1 := c.D_at_least_one
  have s := c.valuation_matrix_bounds
  obtain ⟨G, germ_at_zero, ideal_dimension_formula, G2, field_torsion_bound⟩ := ht.exists_homogeneous_auxiliary_bound (P := fun _ : Unit => c.q (i + J)) (fun _ => p.hom.2)
    (fun x => p.prime.ne_zero (congrFun x ())) (fun (_ : c.X (i + J)) _ => 1) (fun x => scaled_y0 (c.ι (i + J)) x.1)
    (J := c.D * (c.τ + c.U)) (by positivity) (fun x => by
      rw [reduction_valuation_roth.height_const_zero, zero_add]
      exact mul_le_mul (Nat.cast_le.2 d) ((c.low _ l _ x.2).2.trans (le_add_of_nonneg_left (zero_le_one.trans c.one.1)))
        (reduction_valuation_roth.abs_log_height_nonneg _) (Nat.cast_nonneg _)) (fun x => by simp [eval_substitution_bind, p.on]) (c := 8 * c.D ^ 3) (by
      rw [Fintype.card_fin, Fintype.card_unit, one_mul]
      exact (Nat.pow_le_pow_left (show c.m (i + J) + 1 ≤ 2 * c.D by omega) _).trans_eq (by ring))
  have g : bind₁ (c.ι (i + J)) (G ()) = 0 := height_chain_conjectures.spanning_set_iff_vanishing.1 (c.gen _ l) _ _ ((ideal_dimension_formula ()).aeval _ p.hom.1)
    (((Nat.mul_le_mul d d).trans_eq (sq _).symm).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos f.d_pos)).trans
      (Nat.le_mul_of_pos_left _ two_pos))) fun x y => by simpa [eval_substitution_bind] using G2 ⟨x, y⟩
  obtain ⟨x, x0, w⟩ := c.pull l (ideal_dimension_formula ())
  rw [g, map_zero, eq_comm, mul_eq_zero_iff_left (C_ne_zero.2 x0), bind1_eq_zero_iff_dvd (c.pr i) ((f.pow J).pull_preserves_homogeneity (ideal_dimension_formula ()))] at w
  have r := zmod4_eval_ring_hom (a := 8) (j := 2) (Nat.one_le_cast.2 d1) s
  simpa using c.R_zero_function b (ideal_dimension_formula ()) d (H := 72 * c.D ^ 6) ((ht.entropy_coefficient_bound (P := G) (y := fun α : (G ()).support => (G ()).coeff α) fun α => .inr ⟨(), α.1, .inl rfl⟩).trans (by
    push_cast at field_torsion_bound r ⊢; linarith)) (fun v => by
      have := (c.norm_finset_sum_le_padic_norm_bounds_and_embeddings (S := {i + J, j + J}) (fun y => germ_at_zero (funext fun _ => y)) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨⟨l, (bind1_eq_zero_iff_dvd p (ideal_dimension_formula ())).1 g⟩, by omega, v⟩)).trans (ideal_dimension_formula ()).totalDegree_le
      rw [Finset.sum_pair (by omega)] at this
      have := (c.pr (j + J)).to_nat_primrec
      omega) (zero_dvd_iff.1 (z ▸ map_dvd (eval _) w)) le_rfl (degree_triple (u := u) d1 (Nat.pow_pos f.d_pos))
theorem bound_on_bind_one_pow_height_bound_parameters (a : j ≤ 2 * J) (b : k ≤ J) (u : ℕ) (z : cone_data_approximation_admissibility (fun i => bind₁ (c.ι j) ((f.pow k).F i)) t) : weighted_sum_sieve_parameters_and_approximation t ≤ c.θ u := by
  have l : j + J ≤ 3 * J := by omega
  have d1 := c.D_at_least_one
  have d2 : 0 < f.d ^ 8 := Nat.pow_pos f.d_pos
  have sc_inv_lam_pow_le_one := c.one.1
  obtain ⟨x, -, w⟩ := (swap_sum_components f _ c.toauxiliary_sequence_data j J l).2
  have y := (jacobian_rank_deficient.post z (f.pow (J - k)).F).smul x
  rw [show (fun i => C x * bind₁ (fun i => bind₁ (c.ι j) ((f.pow k).F i)) ((f.pow (J - k)).F i)) =
    fun i => bind₁ (c.Φ j J).F (c.ι (j + J) i) from funext fun i => ((w i).trans (by
      rw [show f.pow J = _ from (congrArg _ (Nat.add_sub_cancel' b).symm).trans (f.pow_add_morphism_pullback_composition k (J - k))]
      exact congrArg _ (bind₁_bind₁ _ _ _))).symm] at y
  refine le_of_le_of_eq ?_ (show (1 : ℕ) * c.θ u = _ by rw [Nat.cast_one, one_mul])
  rcases y.comp with y | y
  · obtain ⟨i, choice_I2_lower_bound, y⟩ := exists_factor_with_nonvanishing_composition _ _ y
    have s : j + i < 3 * J := by omega
    refine c.lift_2 s.le (((height_bound_for_homogeneous_polys (by simp) (c.φ _).d_pos (c.step _ s).2.1 (c.φ _).hom (c.φ _).factorial_from_nonvanishing ((c.gen _ s.le).mono
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))) subset_rfl) (by linarith)
      fun x y => add_le_add (c.low _ s.le x y).1 (c.mapped_sub _ s x y)).2 _ y).trans ?_) le_rfl (B := 704 * f.d ^ 8)
      (((Nat.le_add_left _ u).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos d1))).trans_eq (one_mul _).symm)
    refine le_of_eq_of_le (by push_cast; ring) (mul_le_mul_of_nonneg_left (c.tau_le_W.trans (le_mul_of_one_le_left
      (zero_le_one.trans (sc_inv_lam_pow_le_one.trans c.tau_le_W)) (one_le_pow₀ (Nat.one_le_cast.2 f.d_pos)))) (Nat.cast_nonneg _))
  · exact c.lift_2 l (((c.height_bound_for l).2 _ y).trans (mul_le_mul_of_nonneg_left c.integral_dependence_pred (Nat.cast_nonneg _))) le_rfl
      ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right d1 (by norm_num))).trans_eq (one_mul _).symm)
end full_setup_structure

end
end hilbert_function_degree_bounds.C.jacobian_nonvanishing_height_bounds
