import Proofs.matrix_norm_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.X
open Matrix Filter Topology
theorem action_preserves_membership {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] {κ : Type} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ A} {r : ℝ} (height_zero_real : 0 ≤ r) (r1 : r < 1) (h : seminorm_structure r (B - 1)) : ∃ B', B * B' = 1 ∧ seminorm_structure 1 B' := by
  have h' : seminorm_structure r (1 - B) := by simpa using neg_2 h
  have nat_poly_bound_growth_bound_predicates : ∀ n : ℕ, seminorm_structure (1 * r ^ n) ((1 - B) ^ n) := fun n => by
    induction n with
    | zero => simpa using one_2
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc]; exact mul (by positivity) height_zero_real ih h'
  obtain ⟨L, t⟩ := ultralimit (fun n => ∑ i ∈ Finset.range n, (1 - B) ^ i) r1 fun n => by
    rw [Finset.sum_range_succ, add_sub_cancel_left]; exact nat_poly_bound_growth_bound_predicates n
  refine ⟨L, (sub_eq_zero.1 (injectivity_outside_I fun ε e => mono (matrix_norm_bound_limit ((t.const_mul B).const_sub 1) (to_transfer_data (C := 1) height_zero_real r1)
    (.of_forall fun n => ?_)) e.le)).symm, matrix_norm_bound_limit t tendsto_const_nhds (.of_forall fun n => height_sum_le_bounded_arithmetic_instances_3 _ _ zero_le_one fun i _ =>
      mono (nat_poly_bound_growth_bound_predicates i) (by simpa using pow_le_one₀ height_zero_real r1.le))⟩
  have := mul_neg_geom_sum (1 - B) n
  rw [sub_sub_cancel] at this
  rw [this, sub_sub_cancel]; exact nat_poly_bound_growth_bound_predicates n
theorem existence_of_theta : chain_of_implications_p_adic_l_function_existence := by
  intro h_intro_var_7 HH HD bounded_at_level p _ S ζ A c T N hN
  obtain ⟨N', hN', l', t⟩ := h_intro_var_7 p S ζ A c T N hN
  obtain ⟨γ, hγ, c1, z0, submatrix_2⟩ := deep T hN' (ε := 1 / 2) (by norm_num)
  have h_l_apply := l' hγ
  have nN := (T.top_divides_y0 N hN).1
  have matrix_conjugate : ∀ g, ∀ h ∈ N ⊓ S.χ.ker, g⁻¹ * h * g ∈ N ⊓ S.χ.ker := fun g h hh => by
    simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem h hh g⁻¹
  have q0 := p_inv_positive (p := p)
  have q_bracket_bound := p_inv_lt_one (p := p)
  have p0 : (0 : ℝ) < p := inv_pos.1 q0
  have ql : ∀ n : ℕ, (p : ℝ)⁻¹ ^ (n + 1) < 1 := fun n => pow_lt_one₀ q0.le q_bracket_bound n.succ_ne_zero
  let F : Subring S.Λ :=
    { carrier := {x | S.symplectic_structure (N ⊓ S.χ.ker) x}
      mul_mem' := fun a b g hg => by rw [map_mul, a g hg, b g hg]
      one_mem' := fun g _ => map_one _
      add_mem' := fun a b g hg => by rw [map_add, a g hg, b g hg]
      zero_mem' := fun g _ => map_zero _
      neg_mem' := fun a g hg => by rw [map_neg, a g hg] }
  have cl : IsClosed (F : Set S.Λ) := by
    have : (F : Set S.Λ) = ⋂ g ∈ N ⊓ S.χ.ker, {x | S.a g x = x} := by ext x; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous continuous_id
  have : CompleteSpace F := cl.completeSpace_coe
  have st : ∀ x ∈ F, (S.a γ : S.Λ →+* S.Λ) x ∈ F := fun x hx g hg => by
    show S.a g (S.a γ x) = S.a γ x
    conv_rhs => rw [← hx _ (matrix_conjugate γ g hg)]
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; congr 2; group
  refine ⟨‖S.z γ‖⁻¹, fun κ _ _ ρ hc hm hr => ?_⟩
  have eventually_property_c_at_top : (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 := by
    rw [show (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 * ((p : ℝ)⁻¹ * p) ^ 15 by ring, inv_mul_cancel₀ p0.ne', one_pow, mul_one]
  have h_pow_split_6 : (p : ℝ)⁻¹ ^ 20 * p = (p : ℝ)⁻¹ ^ 19 := by field_simp
  obtain ⟨B₁, bound_iterated, k_leq_R_bound⟩ := HH p S ζ A c T κ ρ hc N hN _ hm (by positivity) (h_pow_split_6 ▸ ql 18) hr
  rw [h_pow_split_6] at bound_iterated
  have cocycle_property : ∀ (B : Matrix κ κ S.Λ), ∀ g ∈ N, ∀ g' ∈ N, S.up (ρ (g * g')) * B.map (S.a (g * g')) =
      S.up (ρ g) * (S.up (ρ g') * B.map (S.a g')).map (S.a g) := fun B g hg g' hg' => by
    simp only [map_mul_distrib, up_map_a_eq_up, map_map_comp_p_adic_norm_convergence, hm.2 g hg g' hg', up_mul_of_injective, Matrix.mul_assoc]
  have fiber_norm_scaling : ∀ (B B' : Matrix κ κ S.Λ) (g : S.G) (ε : ℝ), 0 ≤ ε → B * B' = 1 → seminorm_structure 1 B → seminorm_structure 1 B' → seminorm_structure ε (ρ g - 1) →
      seminorm_structure ε (B.map (S.a g) - B) → seminorm_structure ε (B' * (S.up (ρ g) * B.map (S.a g)) - 1) := fun B B' g ε e a x y u v => by
    have := matrix_entrywise_bound_mul_left_unit e y (add (matrix_entrywise_bound_mul_right_unit e (trace_of_norm_expansion S u) (map_preserves_approximation T g x)) v)
    rwa [up_sub, trivial_intersection, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, Matrix.mul_sub, mul_eq_one_comm.1 a] at this
  obtain ⟨B₁', i_two_ge_one, inv_gamma_mul_eq_one⟩ := action_preserves_membership (by positivity) (ql 18) bound_iterated
  have block_determinant_construction : ∀ i j, (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))) i j ∈ F := fun i j g hg => by
    have a : B₁'.map (S.a g) = B₁' * S.up (ρ g) := by
      calc _ = B₁' * (S.up (ρ g) * B₁.map (S.a g)) * B₁'.map (S.a g) := by rw [k_leq_R_bound g hg, mul_eq_one_comm.1 i_two_ge_one, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul_distrib, i_two_ge_one, map_a_one_matrix_id, Matrix.mul_one]
    have : (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))).map (S.a g) = B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) := by
      rw [map_mul_distrib, a, Matrix.mul_assoc, ← cocycle_property B₁ g hg.1 γ h_l_apply, show g * γ = γ * (γ⁻¹ * g * γ) by group,
        cocycle_property B₁ γ h_l_apply _ (matrix_conjugate γ g hg).1, k_leq_R_bound _ (matrix_conjugate γ g hg)]
    exact congrFun (congrFun this i) j
  have base_u_squared : seminorm_structure ((p : ℝ)⁻¹ ^ 19) (B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) - 1) :=
    fiber_norm_scaling _ _ _ _ (by positivity) i_two_ge_one (Z_satisfies_relation (ql 18).le bound_iterated) inv_gamma_mul_eq_one (mono (hr γ h_l_apply) (pow_le_pow_of_le_one q0.le q_bracket_bound.le (by norm_num))) (by
      have := sub_2 (map_preserves_approximation T γ bound_iterated) bound_iterated
      rwa [map_sub_distrib, map_a_one_matrix_id, sub_sub_sub_cancel_right] at this)
  have m1 : ∀ X : Matrix κ κ F, (X - 1).map F.subtype = X.map F.subtype - 1 := fun X => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨B₂, U', d1, d2, d3, D4_vec_mul_injective⟩ := HD F ((S.a γ : S.Λ →+* S.Λ).restrict F F st) (p ^ 5) ((p : ℝ)⁻¹ ^ 19)
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)) (by positivity)
    (lt_of_eq_of_lt eventually_property_c_at_top (ql 3)) (fun x => T.iso γ x) (fun x => by
      obtain ⟨x₀, y, a, b, d, e, f⟩ := (t γ hγ c1 x x.2).1
      refine ⟨⟨x₀, ?_⟩, ⟨y, a⟩, Subtype.ext b, Subtype.ext d, e, f⟩
      rw [eq_sub_of_add_eq d.symm]; exact F.sub_mem x.2 (F.sub_mem (st y a) a))
    κ (Matrix.of fun i j => ⟨_, block_determinant_construction i j⟩) fun i j => by
      have := congrFun (congrFun (m1 (Matrix.of fun i j => ⟨_, block_determinant_construction i j⟩)) i) j
      exact le_of_eq_of_le (congrArg (fun x : S.Λ => ‖x‖) this) (base_u_squared i j)
  rw [show (p : ℝ)⁻¹ ^ 19 * p ^ 5 = (p : ℝ)⁻¹ ^ 14 by field_simp] at d1 d2
  have valuation_ring_result_2 : seminorm_structure ((p : ℝ)⁻¹ ^ 14) (B₂.map F.subtype - 1) := m1 B₂ ▸ d1
  have n_k_plus_deriv_le_degree_bound : seminorm_structure ((p : ℝ)⁻¹ ^ 14) (U'.map F.subtype - 1) := m1 U' ▸ d2
  have h_matrix_eq_5 : B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) * (B₂.map F.subtype).map (S.a γ) = B₂.map F.subtype * U'.map F.subtype := by
    have := congrArg (fun X => X.map F.subtype) D4_vec_mul_injective
    simp only [Matrix.map_mul] at this
    exact this
  have fU : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → (U'.map F.subtype).map (S.a g) = U'.map F.subtype := fun g hg l => by
    ext i j; exact (t γ hγ c1 _ (U' i j).2).2.2 (congrArg Subtype.val (congrFun (congrFun d3 i) j)) g hg l
  have spec_inclusion_to_invertible_subalgebra : ∀ g ∈ N ⊓ S.χ.ker, (B₂.map F.subtype).map (S.a g) = B₂.map F.subtype := fun g hg => by ext i j; exact (B₂ i j).2 g hg
  generalize B₂.map F.subtype = D at *
  generalize U'.map F.subtype = U at *
  obtain ⟨D', delta_x_expansion_sum, delta_eq_difference⟩ := action_preserves_membership (by positivity) (ql 13) valuation_ring_result_2
  have exponential_growth_bounds_4 : seminorm_structure 1 (B₁ * D) := matrix_entrywise_bound_mul_left_unit zero_le_one (Z_satisfies_relation (ql 18).le bound_iterated) (Z_satisfies_relation (ql 13).le valuation_ring_result_2)
  have norm_sub_mul_eq : seminorm_structure 1 (D' * B₁') := matrix_entrywise_bound_mul_left_unit zero_le_one delta_eq_difference inv_gamma_mul_eq_one
  have identity_in_set : B₁ * D * (D' * B₁') = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, delta_x_expansion_sum, Matrix.one_mul, i_two_ge_one]
  have w_of_EE_identity : ∀ g ∈ N ⊓ S.χ.ker, S.up (ρ g) * (B₁ * D).map (S.a g) = B₁ * D := fun g hg => by
    rw [map_mul_distrib, spec_inclusion_to_invertible_subalgebra g hg, ← Matrix.mul_assoc, k_leq_R_bound g hg]
  have w_of_WEx_identity : S.up (ρ γ) * (B₁ * D).map (S.a γ) = B₁ * D * U := by
    rw [Matrix.mul_assoc B₁, ← h_matrix_eq_5, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i_two_ge_one, Matrix.one_mul, map_mul_distrib, Matrix.mul_assoc]
  generalize B₁ * D = B at *
  generalize D' * B₁' = B' at *
  have iB' := mul_eq_one_comm.1 identity_in_set
  have partial_sum_mul_element : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ k : ℕ, (U ^ k).map (S.a g) = U ^ k := fun g hg l k => by
    induction k with
    | zero => rw [pow_zero, map_a_one_matrix_id]
    | succ k ih => rw [pow_succ, map_mul_distrib, ih, fU g hg l]
  have W_cubed_zero : ∀ k : ℕ, S.up (ρ (γ ^ k)) * B.map (S.a (γ ^ k)) = B * U ^ k ∧ seminorm_structure 1 (U ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, hm.1, trivial_intersection, map_a_one_eq_id, Matrix.one_mul, Matrix.mul_one]; exact ⟨rfl, one_2⟩
    | succ k ih =>
      rw [pow_succ', cocycle_property B γ h_l_apply _ (N.pow_mem h_l_apply k), ih.1, map_mul_distrib, partial_sum_mul_element γ h_l_apply le_rfl, ← Matrix.mul_assoc, w_of_WEx_identity, pow_succ', Matrix.mul_assoc]
      exact ⟨rfl, matrix_entrywise_bound_mul_left_unit zero_le_one (Z_satisfies_relation (ql 13).le n_k_plus_deriv_le_degree_bound) ih.2⟩
  obtain ⟨⟨Θ, t1, t2⟩, sum_bounded_by_next_growth⟩ := bounded_at_level p S κ U ((S.χ γ : ℤ_[p]) : ℚ_[p]) c T.odd
    (mono n_k_plus_deriv_le_degree_bound (by simpa using pow_le_pow_of_le_one q0.le q_bracket_bound.le (by norm_num : 1 ≤ 14))) (submatrix_2.trans_lt (by norm_num))
    (sub_ne_zero.1 (norm_pos_iff.1 z0))
  have ap : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, seminorm_structure ε (B' * (S.up (ρ g) * B.map (S.a g)) - U ^ k) ∧
      ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ k - (S.χ g : ℤ_[p])‖ ≤ ε := fun g hg l ε e => by
    obtain ⟨transfer_property_hensel_lift_isometry_admissibility, ha, ha'⟩ := hc ε e
    obtain ⟨sc_reaches_class, hb, hb'⟩ := (T.top_divides_y0 N hN).2.2.1 transfer_property_hensel_lift_isometry_admissibility ha
    obtain ⟨M, hM, hM1, hM2⟩ := root_map_cont_diff T B e hb
    obtain ⟨η, eta_pos, hη⟩ := (T.top_divides_y0 M hM).2.2.2
    obtain ⟨k, hk⟩ := sum_bounded_by_next_growth _ (min ε η) l (lt_min e eta_pos)
    obtain ⟨g₁, h1, h2⟩ := hη (S.χ ((γ ^ k)⁻¹ * g)) (by
      have : (S.χ ((γ ^ k)⁻¹ * g)).1 - 1 = -(((S.χ γ ^ k)⁻¹).1 * ((S.χ γ).1 ^ k - (S.χ g).1)) := by
        rw [map_mul, map_inv, map_pow, mul_sub, ← Units.val_pow_eq_pow_val, Units.inv_mul, Units.val_mul, neg_sub]
      rw [this, norm_neg, norm_mul, PadicInt.norm_units, one_mul, PadicInt.norm_def]
      simpa using hk.trans (min_le_right _ _))
    have h_first_component_11 := (hb' (hM1 h1)).1
    have pair_four_eq_neg := N.pow_mem h_l_apply k
    have hh : (γ ^ k)⁻¹ * g * g₁⁻¹ ∈ N ⊓ S.χ.ker := ⟨N.mul_mem (N.mul_mem (N.inv_mem pair_four_eq_neg) hg) (N.inv_mem h_first_component_11), by
      show S.χ _ = 1
      rw [map_mul, ← h2, map_inv, mul_inv_cancel]⟩
    refine ⟨k, ?_, hk.trans (min_le_left _ _)⟩
    have x := fiber_norm_scaling B B' g₁ ε e.le identity_in_set exponential_growth_bounds_4 norm_sub_mul_eq (ha' _ (hb' (hM1 h1)).2) (hM2 _ h1)
    have y : S.up (ρ g₁) * B.map (S.a g₁) = B * (B' * (S.up (ρ g₁) * B.map (S.a g₁))) := by
      rw [← Matrix.mul_assoc B, identity_in_set, Matrix.one_mul]
    generalize B' * (S.up (ρ g₁) * B.map (S.a g₁)) = W at x y
    have := matrix_entrywise_bound_mul_left_unit e.le (W_cubed_zero k).2 (map_preserves_approximation T (γ ^ k) (map_preserves_approximation T ((γ ^ k)⁻¹ * g * g₁⁻¹) x))
    generalize hh' : (γ ^ k)⁻¹ * g * g₁⁻¹ = h at this hh
    have eg : g = γ ^ k * (h * g₁) := by rw [← hh']; group
    rw [eg, cocycle_property B _ pair_four_eq_neg _ (N.mul_mem hh.1 h_first_component_11), cocycle_property B _ hh.1 _ h_first_component_11, y, map_mul_distrib S h, ← Matrix.mul_assoc _ (B.map _), w_of_EE_identity h hh, map_mul_distrib,
      ← Matrix.mul_assoc _ (B.map _), (W_cubed_zero k).1, Matrix.mul_assoc B, ← Matrix.mul_assoc B', iB', Matrix.one_mul]
    rwa [map_sub_distrib, map_sub_distrib, map_a_one_matrix_id, map_a_one_matrix_id, Matrix.mul_sub, Matrix.mul_one] at this
  obtain ⟨is_constructible_curve, hc', lc⟩ := T.Z_F_family _ z0
  obtain ⟨M, hM, iterated_schwartz_lemma_alg_closed⟩ := (T.top_divides_y0 N hN).2.2.1 is_constructible_curve hc'
  refine ⟨B * Θ * B', ⟨B, B', (‖S.z γ‖ ^ 2)⁻¹, M, hM, identity_in_set, fun g hg => ⟨fun i j k hk => ?_, ?_⟩⟩,
    matrix_entrywise_bound_mul_right_unit (by positivity) (matrix_entrywise_bound_mul_left_unit (by positivity) exponential_growth_bounds_4 t1) norm_sub_mul_eq⟩
  · rw [Matrix.mul_assoc]
    suffices h : (B' * (S.up (ρ g) * B.map (S.a g))).map (S.a k) = B' * (S.up (ρ g) * B.map (S.a g)) from
      congrFun (congrFun h i) j
    refine sub_eq_zero.1 (injectivity_outside_I fun ε e => ?_)
    obtain ⟨n, a, -⟩ := ap g (iterated_schwartz_lemma_alg_closed hg).1 (lc g (iterated_schwartz_lemma_alg_closed hg).2) ε e
    have := sub_2 (map_preserves_approximation T k a) a
    rwa [map_sub_distrib, partial_sum_mul_element k (iterated_schwartz_lemma_alg_closed hk).1 (lc k (iterated_schwartz_lemma_alg_closed hk).2), sub_sub_sub_cancel_right] at this
  · have e : S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • (B * Θ * B') =
        B * (B' * (S.up (ρ g) * B.map (S.a g)) - 1 - S.z g • Θ) * B' := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, identity_in_set, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        Matrix.one_mul]
    rw [e]
    refine matrix_entrywise_bound_mul_right_unit (by positivity) (matrix_entrywise_bound_mul_left_unit (by positivity) exponential_growth_bounds_4 ?_) norm_sub_mul_eq
    rcases (norm_nonneg (S.z g)).eq_or_lt with z | z
    · have z' : S.z g = 0 := norm_eq_zero.1 z.symm
      have : S.χ g = 1 := Units.ext (Subtype.ext (sub_eq_zero.1 z'))
      rw [w_of_EE_identity g ⟨(iterated_schwartz_lemma_alg_closed hg).1, this⟩, iB', z']
      simpa using integrable_zero_2 (le_refl (0 : ℝ))
    obtain ⟨n, a, b⟩ := ap g (iterated_schwartz_lemma_alg_closed hg).1 (lc g (iterated_schwartz_lemma_alg_closed hg).2) (‖S.z g‖ ^ 2) (by positivity)
    have integer_matrix_one := (padic_unit_norm_conditions S g).2
    have i_two_ge_one : 1 ≤ ‖S.z γ‖⁻¹ := (one_le_inv₀ z0).2 (padic_unit_norm_conditions S γ).2
    have x : ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ n - 1‖ ≤ ‖S.z g‖ := by
      rw [← sub_add_sub_cancel _ ((S.χ g : ℤ_[p]) : ℚ_[p])]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b.trans (by nlinarith)) le_rfl)
    have := add (add (mono a (s := (‖S.z γ‖ ^ 2)⁻¹ * ‖S.z g‖ ^ 2) (le_mul_of_one_le_left (by positivity) (by
        rw [← inv_pow]; exact one_le_pow₀ i_two_ge_one)))
      (mono (t2 n) (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity))))
      (mono (q_triangle_inequalities b t1) (by
        rw [mul_comm, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ i_two_ge_one two_ne_zero) (by positivity)))
    convert this using 1
    simp only [full_setup_structure.z, sub_smul]; abel
end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.X
