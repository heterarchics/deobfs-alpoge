import Proofs.spectral_operator_sl2
import Proofs.completion_operator_adjoints
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open operator_data_spectral_sl2_analytic
namespace matrix_lift_to_mv_polynomial
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : operator_data_spectral_sl2_analytic S} {P₀ : operator_data_spectral_sl2_analytic S₀}

theorem nilpotent_part_in_domain (P : operator_data_spectral_sl2_analytic S) : P.N ∈ P.adjoin_algebraic_of_algebraically_independent := Algebra.subset_adjoin (.inl rfl)

theorem limsup_ratio (h : P.hodge_structure_props) (u a z c : Completion S) (h1 : structure_good_function P.d u a) (h2 : structure_good_function P.d z c) : ⟪a, P.σ.completion z⟫_ℂ = -⟪u, P.σ.completion c⟫_ℂ :=
  h1.elim fun _ p => h2.elim fun _ q => greedy_orthogonal_outside P.σ P.d h.h_antisymmetry p.1 p.2 q.1 q.2

theorem eval_shift_hom {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : P.isomorphism_props P₀ e e') {y y' : S →L[ℂ] S} (a : ∀ u w, P.Q (y u) w = P.Q u (y' w)) (u w : S₀) :
    ⟪conjugate_operator e e' y u, P₀.σ w⟫_ℂ = ⟪u, P₀.σ (conjugate_operator e e' y' w)⟫_ℂ := by
  have p := h.Q (y (e' u)) (e' w)
  have q := h.Q (e' u) (y' (e' w))
  rw [h.right] at p q
  exact p.trans ((a _ _).trans q.symm)

theorem computable_tower_composition (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) {y : S →L[ℂ] S} {C a : ℝ} (h : ‖y‖ ≤ C * a) : ‖conjugate_operator e e' y‖ ≤ ‖e‖ * C * ‖e'‖ * a :=
  (e.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left ((y.opNorm_comp_le e').trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

theorem transformed_operator_additive (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y y' : S →L[ℂ] S) : conjugate_operator e e' (y + y') = conjugate_operator e e' y + conjugate_operator e e' y' :=
  ContinuousLinearMap.ext fun u => map_add e (y (e' u)) (y' (e' u))

theorem one_2 (G_i_w_is_eval : structural_identities_prop) (term_mul : basis_characterization_prop) (h : P.main_hypothesis_hodge_spectral_operators_and_structures) {r : ℕ} {b : Fin r → Completion S} (f : P.matrix_submodule_retraction b) :
    self_matrix_representation b P.T = self_matrix_representation b P.N + I • (self_matrix_representation b P.L - self_matrix_representation b P.Λ) ∧ star (self_matrix_representation b P.T) = self_matrix_representation b P.T ∧ self_matrix_representation b P.σ = (self_matrix_representation b P.σ)ᴴ ∧ self_matrix_representation b P.σ * self_matrix_representation b P.σ = 1 ∧
    Commute (self_matrix_representation b P.N) (self_matrix_representation b P.L - self_matrix_representation b P.Λ) ∧ (∀ y c, weight_data P.N y c → self_matrix_representation b P.N * self_matrix_representation b y - self_matrix_representation b y * self_matrix_representation b P.N = c • self_matrix_representation b y) ∧
    (∀ y y' : S →L[ℂ] S, (∀ u w, P.Q (y u) w = P.Q u (y' w)) → self_matrix_representation b y' = self_matrix_representation b P.σ * (self_matrix_representation b y)ᴴ * self_matrix_representation b P.σ) ∧
    ∃ y ∈ P.adjoin_algebraic_of_algebraically_independent, ∀ u w, P.Q (y u) w = P.Q u (P.N w) := by
  obtain ⟨-, m1, rho_inv_mul_eq_one, implication_chain_14, -⟩ := term_mul S P h r b f
  obtain ⟨-, -, -, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, -⟩ := G_i_w_is_eval S P h.1
  have e : self_matrix_representation b P.T = self_matrix_representation b P.N + I • (self_matrix_representation b P.L - self_matrix_representation b P.Λ) := by rw [operator_data_spectral_sl2_analytic.T, map_add, map_smul, map_sub]
  have d_tau_bound_inequality : ∀ w, P.σ (P.σ w) = w := fun w => congrArg (fun y : S →L[ℂ] S => y w) pair_two_eq_add
  have s2 : self_matrix_representation b P.σ * self_matrix_representation b P.σ = 1 := by rw [← ((rho_inv_mul_eq_one _ pair_three_eq_mul).1 P.σ).1, pair_two_eq_add, m1]
  have cm : ∀ y, Commute P.N y → Commute (self_matrix_representation b P.N) (self_matrix_representation b y) := fun y c => by
    show _ * _ = _ * _
    rw [← ((rho_inv_mul_eq_one _ (nilpotent_part_in_domain P)).1 y).1, ← ((rho_inv_mul_eq_one _ (nilpotent_part_in_domain P)).1 y).2, c.eq]
  refine ⟨e, ?_, implication_chain_14 _ _ nat_index_eq, s2, (cm _ h.1.commute_p_n_p_l).sub_right (cm _ h.1.commute_p_lambda), fun y c w => ?_, fun y y' a => mul_cancel_right_of_inv s2 ?_, P.σ * P.N * P.σ, mul_mem (mul_mem pair_three_eq_mul (nilpotent_part_in_domain P)) pair_three_eq_mul, fun u w => ?_⟩
  · rw [e]
    exact star_self_adjoint_expression (implication_chain_14 _ _ h.1.weight_split) (implication_chain_14 _ _ h.1.weight_split_data)
  · rw [← ((rho_inv_mul_eq_one _ (nilpotent_part_in_domain P)).1 y).1, ← ((rho_inv_mul_eq_one _ (nilpotent_part_in_domain P)).1 y).2, ← map_sub, show P.N * y - y * P.N = c • y from w, map_smul]
  · rw [← ((rho_inv_mul_eq_one _ pair_three_eq_mul).1 y').1, ← ((rho_inv_mul_eq_one _ pair_three_eq_mul).1 (P.σ * y')).2]
    refine implication_chain_14 _ _ fun u w => ?_
    have q : ⟪y u, P.σ (P.σ w)⟫_ℂ = ⟪u, P.σ (y' (P.σ w))⟫_ℂ := a u (P.σ w)
    rw [d_tau_bound_inequality] at q
    exact q
  · have field_extension_valuation_closure : ⟪P.σ (P.N (P.σ u)), P.σ w⟫_ℂ = ⟪P.N (P.σ u), P.σ (P.σ w)⟫_ℂ := nat_index_eq _ _
    have existence_of_t_and_pi : ⟪P.N (P.σ u), w⟫_ℂ = ⟪P.σ u, P.N w⟫_ℂ := h.1.weight_split _ _
    have ev_negation_identity : ⟪P.σ u, P.N w⟫_ℂ = ⟪u, P.σ (P.N w)⟫_ℂ := nat_index_eq _ _
    rw [d_tau_bound_inequality] at field_extension_valuation_closure
    exact field_extension_valuation_closure.trans (existence_of_t_and_pi.trans ev_negation_identity)
end matrix_lift_to_mv_polynomial
open matrix_lift_to_mv_polynomial

theorem main_implication_chain_spectral_sl2_analytic_10 : spectral_decomposition_axioms → structural_identities_prop → basis_characterization_prop → isomorphism_invariance_prop → basis_transfer_continuity_prop → connection_form_prop := by
  intro pl G_i_w_is_eval term_mul tr rc B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fb pair_zero_eq_eq θ hθ mollified_bound
  have A := fun t (h : t ∈ O) => one_2 G_i_w_is_eval term_mul (F.pack t h) (fb t h)
  have M := fun t (h : t ∈ O) => (term_mul (S t) (P t) (F.pack t h) r (b t) (fb t h)).2.2.2.2
  have T := fun t (h : t ∈ O) => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t h) F.hodge_spectral (F.iso t h) (fb t h) pair_zero_eq_eq).2
  have unit_ball_embedding := rc B S₀ P₀ O S P x x' e e' r b b₀ F fb pair_zero_eq_eq
  have hM : ∀ t ∈ O, matrix_representation_spectral_sl2_analytic_2 b₀ (b t) (e t) * (self_matrix_representation (b t) (P t).L - self_matrix_representation (b t) (P t).Λ) * matrix_representation_spectral_sl2_analytic_2 (b t) b₀ (e' t) = self_matrix_representation b₀ P₀.L - self_matrix_representation b₀ P₀.Λ := fun t h => by
    rw [Matrix.mul_sub, Matrix.sub_mul, ((T t h).2.2.2.2.2.2 (F.cls t h)).1, ((T t h).2.2.2.2.2.2 (F.cls t h)).2]
  have D : ∀ s ∈ O, ∀ i j, (fun t => (matrix_representation_spectral_sl2_analytic_2 b₀ (b t) (e t) * self_matrix_representation (b t) (P t).N * matrix_representation_spectral_sl2_analytic_2 (b t) b₀ (e' t) - matrix_representation_spectral_sl2_analytic_2 b₀ (b s) (e s) * self_matrix_representation (b s) (P s).N * matrix_representation_spectral_sl2_analytic_2 (b s) b₀ (e' s) -
      (2 : ℂ) • (matrix_representation_spectral_sl2_analytic_2 b₀ (b s) (e s) * (θ s (t - s) + self_matrix_representation (b s) (P s).σ * (θ s (t - s))ᴴ * self_matrix_representation (b s) (P s).σ) * matrix_representation_spectral_sl2_analytic_2 (b s) b₀ (e' s))) i j) =o[𝓝 s] fun t => t - s := fun s h => by
    obtain ⟨C, hC⟩ := mollified_bound s h
    obtain ⟨y, parameter_y_at_least_one, y2⟩ := (A s h).2.2.2.2.2.2.2
    refine invertible_matrix_little_o_inverse (one_2 G_i_w_is_eval term_mul F.hodge_spectral pair_zero_eq_eq).2.2.2.1 fun i j => (index_type_constructor s P₀.σ (fun t => conjugate_operator (e t) (e' t) (P t).N) (fun v => conjugate_operator (e s) (e' s) (x s v))
      (fun v => conjugate_operator (e s) (e' s) (x' s v)) (fun v => conjugate_operator (e s) (e' s) (x s v + x' s v)) (fun v => transformed_operator_additive _ _ _ _) (rep b₀ (b s) (e s) (e' s) i)
      (fun t => rep b₀ (b t) (e t) (e' t) j) ((unit_ball_embedding j).continuousAt (F.isOpen.mem_nhds h)) (F.deriv s h) (fun v => computable_tower_composition _ _ (hC v))
      fun v => eval_shift_hom (F.iso s h) (F.adj s h v)).congr' ?_ .rfl
    filter_upwards [F.isOpen.mem_nhds h] with t ht
    have e1 := (swap_flag P₀.σ.completion (limsup_ratio F.hodge_spectral.1) ((T s h).2.2.2.2.2.1 i).1 ((T t ht).2.2.2.2.2.1 i).1 (((T t ht).2.2.2.2.2.1 j).2 _ (nilpotent_part_in_domain _))).1
    have e2 := (swap_flag P₀.σ.completion (limsup_ratio F.hodge_spectral.1) ((T t ht).2.2.2.2.2.1 j).1 ((T s h).2.2.2.2.2.1 j).1 (((T s h).2.2.2.2.2.1 i).2 _ parameter_y_at_least_one)).2
    rw [completion_adjoint_preservation (eval_shift_hom (F.iso s h) y2), completion_adjoint_preservation (eval_shift_hom (F.iso s h) y2)] at e2
    rw [e1, e2, hθ s h, ← (A s h).2.2.2.2.2.2.1 _ _ (F.adj s h (t - s)), ← map_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.smul_apply, (T t ht).2.2.2.2.1, (T s h).2.2.2.2.1, (T s h).2.2.2.2.1, mu_smul, mu_smul, mu_smul, smul_eq_mul]
  have W : ∀ s ∈ O, ∀ v, weight_data (self_matrix_representation (b s) (P s).T) (θ s v) (-2) := fun s h v => by
    have c := commutant_of_basis_element (θ s) (M := self_matrix_representation (b s) (P s).L - self_matrix_representation (b s) (P s).Λ) (T s h).2.1 (by
      filter_upwards [F.isOpen.mem_nhds h] with t ht
      refine Commute.sub_right ?_ (commute_preserved_under_conjugation (T s h).2.1 (A s h).2.2.2.2.1)
      rw [hM s h, ← hM t ht]
      exact commute_preserved_under_conjugation (T t ht).2.1 (A t ht).2.2.2.2.1) (D s h) v
    rw [(A s h).1]
    refine wt ?_ c
    rw [hθ s h]
    exact (A s h).2.2.2.2.2.1 _ _ (F.wt s h v)
  have fl : ∀ t ∈ O, star (matrix_representation_spectral_sl2_analytic_2 (b t) b₀ (e' t)) * sign_of_bool P₀.n (self_matrix_representation (b t) (P t).T) * matrix_representation_spectral_sl2_analytic_2 (b t) b₀ (e' t) = self_matrix_representation b₀ P₀.σ := fun t h => by
    rw [← (F.iso t h).n_eq, ← (M t h).2.1]
    exact (T t h).2.2.1
  refine ⟨F.isOpen, fun t h => ⟨(F.iso t h).n_eq ▸ (M t h).1, (A t h).2.1⟩, W, fun t h => ⟨(T t h).1, (T t h).2.1⟩, fun s hs t ht => (fl t ht).trans (fl s hs).symm,
    fun s h i j => (D s h i j).congr' ?_ .rfl⟩
  filter_upwards [F.isOpen.mem_nhds h] with t ht
  have q := ((pl _ (P s).n (self_matrix_representation (b s) (P s).T)).2.2.1 (M s h).1).2.2.2.2.2.2.1 _ (W s h (t - s))
  rw [← (M s h).2.1] at q
  rw [int_neg_primrec (A s h).2.2.1 (A s h).2.2.2.1 q.2.2, (A t ht).1, (A s h).1, sum_product_algebra_identity (hM t ht), sum_product_algebra_identity (hM s h), add_sub_add_right_eq_sub]

end ideal_saturation_main_theorems.spectral_sl2_analytic
