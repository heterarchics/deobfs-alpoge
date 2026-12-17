import Proofs.poly_bind_homogeneity
set_option autoImplicit false

namespace transcendence_bounded_freeness.embedding_data_multivariate_system_framework
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425
noncomputable section
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth}

theorem variable_not_in_ideal_birational_change {D : enriched_data σ} (c : D.integral_span_condition) (j) : X j ∉ D.I := fun h => X_ne_zero j (c.1 _ h (isHomogeneous_X _ j))
theorem homogeneous_nonvanishing_eval {D : enriched_data σ} (c : D.integral_span_condition) (j) {G : tangent_space_structure D.M σ.Q} {e : ℕ} (g : G.IsHomogeneous e) (n : G ∉ D.I) :
    ∃ x ∈ D.P, x j = 1 ∧ eval x G ≠ 0 := by
  obtain ⟨x, hx, z⟩ := D.dense _ _ (g.mul (isHomogeneous_X _ j)) fun m => (D.prime.mem_or_mem m).elim n (variable_not_in_ideal_birational_change c j)
  rw [map_mul, eval_X, mul_ne_zero_iff] at z
  exact ⟨_, (normalize_nonzero_coordinate_birational_change _ hx z.2).1, (normalize_nonzero_coordinate_birational_change _ hx z.2).2, (aeval_smul_homogeneous_derivation_conductor_valuation_2 g _ x).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero z.2)) z.1)⟩
theorem exists_diophantine_approximation_extension (D : enriched_data σ) (c : D.integral_span_condition) (n : ℕ) :
    ∃ D' : enriched_data σ, D'.integral_span_condition ∧ D'.M = D.M ∧ ∀ j : Fin (D'.M + 1), j.1 < n → Pi.single j 1 ∈ D'.P := by
  induction n with
  | zero => exact ⟨D, c, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨D', c, m, ih⟩ := ih
    by_cases l : n < D'.M + 1
    swap
    · exact ⟨D', c, m, fun j _ => ih j (by omega)⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin (D'.M + 1), j.1 = n := ⟨⟨n, l⟩, rfl⟩
    obtain ⟨p, hp, p1, -⟩ := homogeneous_nonvanishing_eval c j (isHomogeneous_X _ j) (variable_not_in_ideal_birational_change c j)
    obtain ⟨s, hs⟩ : ∃ s : (Fin (D'.M + 1) → σ.Q) → Fin (D'.M + 1) → tangent_space_structure D'.M σ.Q, ∀ v l, s v l = X l + C (v l) * X j := ⟨_, fun _ _ => rfl⟩
    have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ l).add ((isHomogeneous_X _ j).C_mul _)
    have s2 : ∀ v l, v j = 0 → bind₁ (s (-v)) (s v l) = X l := fun v l e => by simp [hs, e]
    have main_theorem_chain_2_main_implication_chains : ∀ (v x : Fin (D'.M + 1) → σ.Q) l, term_app (s v) x l = x l + v l * x j := fun v x l => by simp [term_app, hs]
    obtain ⟨v, ratio_le_sum_cross⟩ : ∃ v, v = Function.update p j 0 := ⟨_, rfl⟩
    have v0 : v j = 0 := by simp [ratio_le_sum_cross]
    have r : ∀ l, poly_roots_set (v l) := fun l => by
      rw [ratio_le_sum_cross, Function.update_apply]
      split_ifs
      exacts [by simpa using rationals_satisfy_predicate 0, hp.2.2.1 l]
    obtain ⟨h, a, -⟩ := linear_map_preserves_reduction D' (s v) (s (-v)) (s1 _) (s1 _) (fun l => s2 v l v0) (fun l => by simpa using s2 (-v) l (by simp [v0]))
      (fun x k l => main_theorem_chain_2_main_implication_chains v x l ▸ predicate_closed_under_addition_birational_change (k l) (property_closed_under_mul (r l) (k j))) fun x k l => main_theorem_chain_2_main_implication_chains (-v) x l ▸ predicate_closed_under_addition_birational_change (k l) (property_closed_under_mul (predicate_closed_under_negation_birational_change (r l)) (k j))
    refine ⟨h.lifted_data, h.transfer_ideal_transfer c, m, fun (i : Fin (D'.M + 1)) hi => h.mem_2 (x := Pi.single i 1) ?_⟩
    rw [a]
    rcases eq_or_ne i j with rfl | e
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) hp
      rcases eq_or_ne l i with rfl | e
      · simp [main_theorem_chain_2_main_implication_chains, v0, p1]
      · simp [main_theorem_chain_2_main_implication_chains, ratio_le_sum_cross, e]
    · refine Set.mem_of_eq_of_mem (funext fun l => ?_) (ih i (by have := Fin.val_ne_of_ne e; omega))
      simp [main_theorem_chain_2_main_implication_chains, e.symm]
def dual_basis_structure_galois_valuation_descent (D : enriched_data σ) : Prop := D.integral_span_condition ∧ 1 ∈ D.P ∧ ∀ j, Pi.single j 1 ∈ D.P
theorem exists_diophantine_with_nonmembership (D : enriched_data σ) (c : D.integral_span_condition) : ∃ D' : enriched_data σ, dual_basis_structure_galois_valuation_descent D' ∧ D'.F 0 ∉ D'.I := by
  obtain ⟨D, c, m, e⟩ := exists_diophantine_approximation_extension D c (D.M + 1)
  replace e := fun j => e j (m ▸ j.2)
  have := D.prime
  obtain ⟨p, hp, z⟩ := D.dense (∏ j, X j) _ (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X _ j) fun m =>
    let ⟨j, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; variable_not_in_ideal_birational_change c j m
  replace z : ∀ j, p j ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using z
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun k => hp.1 (D.nd p hp.2.1 k)
  obtain ⟨t, t0, tt⟩ : ∃ t : Fin (D.M + 1) → Fin (D.M + 1), t 0 = j ∧ ∀ l, t (t l) = l :=
    ⟨Equiv.swap 0 j, Equiv.swap_apply_left _ _, Equiv.swap_apply_self _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : (Fin (D.M + 1) → σ.Q) → Fin (D.M + 1) → tangent_space_structure D.M σ.Q, ∀ v l, s v l = C (v l) * X (t l) := ⟨_, fun _ _ => rfl⟩
  have s1 : ∀ v l, (s v l).IsHomogeneous 1 := fun v l => hs v l ▸ (isHomogeneous_X _ _).C_mul _
  have s2 : ∀ v w l, v l * w (t l) = 1 → bind₁ (s w) (s v l) = X l := fun v w l e => by
    rw [hs, map_mul, bind₁_C_right, bind₁_X_right, hs, tt, ← mul_assoc, ← map_mul, e, map_one, one_mul]
  have main_theorem_chain_2_main_implication_chains : ∀ (v x : Fin (D.M + 1) → σ.Q) l, term_app (s v) x l = v l * x (t l) := fun v x l => by simp [term_app, hs]
  obtain ⟨h, a, b⟩ := linear_map_preserves_reduction D (s p) (s fun l => (p (t l))⁻¹) (s1 _) (s1 _) (fun l => s2 _ _ l (by rw [tt, mul_inv_cancel₀ (z l)]))
    (fun l => s2 _ _ l (inv_mul_cancel₀ (z _))) (fun x k l => main_theorem_chain_2_main_implication_chains _ x l ▸ property_closed_under_mul (hp.2.2.1 l) (k _))
    fun x k l => main_theorem_chain_2_main_implication_chains _ x l ▸ property_closed_under_mul (predicate_closed_under_inverse (hp.2.2.1 _)) (k _)
  refine ⟨h.lifted_data, ⟨h.transfer_ideal_transfer c, h.mem_2 (x := 1) ?_, fun i : Fin (D.M + 1) => h.mem_2 (x := Pi.single i 1) ?_⟩, fun k => ?_⟩
  · rw [a]
    exact (funext fun l => by simp [main_theorem_chain_2_main_implication_chains] : p = term_app (s p) 1) ▸ hp
  · rw [a]
    refine Set.mem_of_eq_of_mem (funext fun l => ?_) (scalar_multiple_preserves_set_membership _ (e (t i)) (z (t i)) (hp.2.2.1 _))
    rcases eq_or_ne l (t i) with rfl | n
    · simp [main_theorem_chain_2_main_implication_chains, tt]
    · have : t l ≠ i := fun y => n (by rw [← y, tt])
      simp [main_theorem_chain_2_main_implication_chains, n, this]
  · have := (congrFun (h.F_b_relation hp.2.1) 0).symm.trans (h.aeval_b_pullback hp.2.1 _ k)
    rw [b, Pi.smul_apply, main_theorem_chain_2_main_implication_chains, t0] at this
    exact mul_ne_zero h.c0 (mul_ne_zero (inv_ne_zero (z _)) hj) this
def S (D : enriched_data σ) : Set σ.Q := {u | ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ ∃ j, x j = u}
theorem frame_structure_instance (rel_iff_char_equiv : coefficient_field_descent) (D : enriched_data σ) (c : D.integral_span_condition) : ∃ D' : enriched_data σ, dual_basis_structure_galois_valuation_descent D' ∧ is_eigenform_under_fixing_subgroup (adjoin ℚ (S D')) D'.I D'.F := by
  obtain ⟨D, ⟨c, e⟩, n⟩ := exists_diophantine_with_nonmembership D c
  obtain ⟨a, F, a0, hF, d⟩ := rel_iff_char_equiv ℚ σ.Q (adjoin ℚ (S D)) D.M D.δ D.I D.F {x | (x ∈ D.P ∧ x 0 = 1) ∧ primrec_fst_of_tuple D.F x 0 ≠ 0} D.prime D.hom
    (map_field_element _) D.nd (fun G e g m => by
      obtain ⟨x, hx, x0, z⟩ := homogeneous_nonvanishing_eval c 0 (g.mul (map_field_element _ 0)) fun k => (D.prime.mem_or_mem k).elim m n
      rw [map_mul, mul_ne_zero_iff] at z
      exact ⟨x, ⟨⟨hx, x0⟩, z.2⟩, z.1⟩) fun x ⟨hx, z⟩ => ⟨hx.1.2.1, fun j => subset_adjoin _ _ ⟨x, hx, j, rfl⟩, by
      obtain ⟨a, ha⟩ := D.stab_u x hx.1
      have a0 : a ≠ 0 := fun k => ha.1 (by rw [k, zero_smul])
      have z : (a • primrec_fst_of_tuple D.F x) 0 ≠ 0 := mul_ne_zero a0 z
      exact ⟨_, mul_ne_zero (inv_ne_zero z) a0, fun j => subset_adjoin _ _ ⟨_, normalize_nonzero_coordinate_birational_change _ ha z, j, (mul_assoc _ _ _).symm⟩⟩⟩
  have i : ∀ x : Fin (D.M + 1) → σ.Q, term_app (R := σ.Q) X x = x := fun x => funext (aeval_X x)
  let h : birational_change_data D := ⟨X, X, F, isHomogeneous_X _, isHomogeneous_X _, bind₁_X_right _, bind₁_X_right _, fun x k => (i x).symm ▸ k,
    fun x k => (i x).symm ▸ k, D.I, fun G => by simp, fun j => (hF j).1, a, a0, fun j => by simpa using (hF j).2⟩
  have p : h.pre.P = D.P := Set.ext fun x => ⟨fun k => i x ▸ h.a_maps_pre_P_to_D_P k, fun k => i x ▸ h.b_maps_D_P_to_pre_P k⟩
  have q : S h.lifted_data = S D := Set.ext fun u => exists_congr fun x => and_congr_left' (and_congr_left' (Set.ext_iff.1 p x))
  exact ⟨h.lifted_data, ⟨h.transfer_ideal_transfer c, p.ge e.1, fun j => p.ge (e.2 j)⟩, q ▸ d⟩
theorem finite_generating_set_for_relation {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] {E : IntermediateField k Q} {I : Ideal (tangent_space_structure M Q)}
    {F : Fin (M + 1) → tangent_space_structure M Q} (h : is_eigenform_under_fixing_subgroup E I F) : ∃ T : Finset Q, (∀ a ∈ T, a ∈ E) ∧ ∀ E' : IntermediateField k Q, (∀ a ∈ T, a ∈ E') → is_eigenform_under_fixing_subgroup E' I F := by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := tangent_space_structure M Q) (MvPolynomial.map (algebraMap E Q) ''
    (I.comap (MvPolynomial.map (algebraMap E Q)) : Set (tangent_space_structure M E)))).1 (IsNoetherian.noetherian _)
  replace s2 : I = Submodule.span (tangent_space_structure M Q) s := h.2.symm.trans s2
  refine ⟨s.biUnion coeffs ∪ Finset.univ.biUnion fun j => (F j).coeffs, fun a ha => ?_, fun E' e => ⟨fun j α => ?_,
    le_antisymm Ideal.map_comap_le (s2.trans_le (Submodule.span_le.2 fun p hp => ?_))⟩⟩
  · rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.1 ha <;>
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    · obtain ⟨q, -, rfl⟩ := s1 hp
      rw [coeff_map]; exact (q.coeff α).2
    · exact h.1 p α
  · by_cases z : (F j).coeff α = 0
    · rw [z]; exact zero_mem _
    · exact e _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, mem_coeffs_iff.2 ⟨α, mem_support_iff.2 z, rfl⟩⟩))
  · obtain ⟨q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap E' Q) (x := p)).2 fun a ha =>
      ⟨⟨a, e a (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, ha⟩))⟩, rfl⟩
    exact Ideal.mem_map_of_mem _ (s2.ge (Submodule.subset_span hp))
theorem sigma_tendsto_at_top (D : enriched_data σ) (c : D.integral_span_condition) : ∃ x, (x ∈ D.P ∧ x 0 = 1) ∧ Tendsto (fun i => weighted_sum_sieve_parameters_and_approximation (germ_rep x i)) σ.U atTop := by
  have m : 0 < D.M := by
    have := D.dim.ge.trans ((trdeg_le_of_surjective _ (Ideal.Quotient.mkₐ_surjective σ.Q D.I)).trans_eq trdeg_of_isDomain)
    rw [Cardinal.lift_id, Cardinal.mk_fin, Nat.cast_le] at this
    have := D.pos
    omega
  obtain ⟨j, ring_int_embedding⟩ : ∃ j : Fin (D.M + 1), j ≠ 0 := ⟨Fin.last _, fun e => m.ne' (congrArg Fin.val e)⟩
  obtain ⟨V, hV⟩ := function_existence_transfer D.I
  have := D.prime
  obtain ⟨z, hz⟩ := σ.const_map_witt_vector_valuation_filtration_2 (fun n i (z : Fin (D.M + 1) → dual_algebraic_closure_Q) => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : dual_algebraic_closure_Q), m < n ∧ (primrec_fst_of_tuple (D.f i))^[n] z = c • (primrec_fst_of_tuple (D.f i))^[m] z) ∧ (n : ℝ) ≤ weighted_sum_sieve_parameters_and_approximation z)
    (fun n n' i z l h => ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩) fun n => by
      have l : ∀ a : σ.Q, (X j - C a * X 0 : tangent_space_structure D.M σ.Q).IsHomogeneous 1 := fun a =>
        (isHomogeneous_X _ j).sub ((isHomogeneous_X _ 0).C_mul a)
      obtain ⟨x, hx, x0, e⟩ := homogeneous_nonvanishing_eval c 0 (IsHomogeneous.prod (bounded_rationals_finite n).toFinset _ _ fun a _ => l (algebraMap dual_algebraic_closure_Q σ.Q a)) fun k => by
        obtain ⟨a, -, k⟩ := Ideal.IsPrime.prod_mem_iff.1 k
        simpa [ring_int_embedding.symm] using congrArg (eval (Pi.single j 1)) (c.1 _ k (l _))
      rw [map_prod, Finset.prod_ne_zero_iff] at e
      have e' : ∀ᶠ i in σ.U, ∀ a ∈ (bounded_rationals_finite n).toFinset, ¬ σ.rep (x j) i = a := (eventually_all_finset _).2 fun a ha =>
        Ultrafilter.eventually_not.2 fun k => e a ha (by
          have : x j = algebraMap dual_algebraic_closure_Q σ.Q a := σ.ultraproduct_eq_iff_ae.2 ((k.and (σ.pred_comp_constant a)).mono fun _ k => k.1.trans k.2.symm)
          simp [x0, this])
      filter_upwards [e', σ.rep_one_eventually, (hV x).1 hx.2.1, eventually_all.2 hx.2.2.1, hx.2.2.2] with i e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication
      have nonzero_weight_existence_main_implication_chains_2 : germ_rep x i 0 = 1 := by rw [germ_rep, x0, e2]
      refine ⟨germ_rep x i, ⟨nonzero_weight_existence_main_implication_chains_2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩, le_of_not_ge fun k => e1 _ ((Set.Finite.mem_toFinset _).2 ⟨bounded_rational_projection_from_linear_map j, ?_⟩) rfl⟩
      have h_weight_3 : ![1, σ.rep (x j) i] = germ_rep x i ∘ ![0, j] := funext (Fin.forall_fin_two.2 ⟨nonzero_weight_existence_main_implication_chains_2.symm, rfl⟩)
      exact (congrArg weighted_sum_sieve_parameters_and_approximation h_weight_3).trans_le ((composition_height_bound_birational_change (germ_rep x i) ![0, j]).trans k)
  obtain ⟨x, hx⟩ := lifting_projected_points z
  have k := fun n => ((hz n).and hx).mono fun i h => (congrArg (fun z => (z 0 = 1 ∧ z ∈ V i ∧ (∀ l, ∃ q : ℚ, z l = q) ∧
    ∃ (m n : ℕ) (c : dual_algebraic_closure_Q), m < n ∧ (primrec_fst_of_tuple (D.f i))^[n] z = c • (primrec_fst_of_tuple (D.f i))^[m] z) ∧ (n : ℝ) ≤ weighted_sum_sieve_parameters_and_approximation z) h.2).mpr h.1
  have x0 : x 0 = 1 := σ.ultraproduct_eq_iff_ae.2 (((k 0).and σ.rep_one_eventually).mono fun _ h => h.1.1.1.trans h.2.symm)
  exact ⟨x, ⟨⟨fun e => one_ne_zero (x0.symm.trans (congrFun e 0)), (hV x).2 ((k 0).mono fun _ h => h.1.2.1),
    fun l => (k 0).mono fun _ h => h.1.2.2.1 l, (k 0).mono fun _ h => h.1.2.2.2⟩, x0⟩,
    tendsto_atTop.2 fun r => (k ⌈r⌉₊).mono fun _ h => (Nat.le_ceil r).trans h.2⟩

theorem main_result_6_2 (rel_iff_char_equiv : coefficient_field_descent) : dense_implies_nonempty_extension := fun σ D c => by
  obtain ⟨D, ⟨c, e⟩, d⟩ := frame_structure_instance rel_iff_char_equiv D c
  obtain ⟨T, t1, t2⟩ := finite_generating_set_for_relation d
  obtain ⟨x, hx, t⟩ := sigma_tendsto_at_top D c
  choose W period_matrix_col0 period_matrix_col1 using fun a : T => exists_finset_of_mem_adjoin (t1 a.1 a.2)
  choose z term_one_x l total_scale using fun q : Σ a : T, W a => period_matrix_col0 q.1 q.2.2
  let g := Fintype.equivFin (Option (Σ a : T, W a))
  obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ : ∃ y : Fin _ → Fin (D.M + 1) → σ.Q, (∀ i, y i ∈ D.P ∧ y i 0 = 1) ∧ y (g none) = x ∧ ∀ q, y (g (some q)) = z q :=
    ⟨fun i => (g.symm i).elim x z, fun i => by
      beta_reduce
      cases g.symm i
      exacts [hx, term_one_x _], by simp, fun q => by simp⟩
  let σ' : ultrafilter_limit_structure_reduction_valuation_roth := ⟨σ.I, σ.U, fun i => weighted_sum_sieve_parameters_and_approximation (germ_rep y.uncurry i), tendsto_atTop_mono (fun i => by
    rw [← y2]; exact composition_height_bound_birational_change (germ_rep y.uncurry i) fun j => (g none, j)) t⟩
  have d : is_eigenform_under_fixing_subgroup (adjoin ℚ (Set.range y.uncurry)) D.I D.F := t2 _ fun a ha => adjoin.mono ℚ _ (Set.range y.uncurry) (fun u hu =>
    ⟨(g (some ⟨⟨a, ha⟩, u, hu⟩), l ⟨⟨a, ha⟩, u, hu⟩), (congrFun (h_zero_set_cover _) _).trans (total_scale _)⟩) (period_matrix_col1 ⟨a, ha⟩)
  exact ⟨σ', ⟨{
    M := D.M, δ := D.δ, two := D.two, f := D.f, is_homogeneous_7 := D.is_homogeneous_7, F := D.F, lim := D.lim, I := D.I, prime := D.prime, hom := D.hom
    maps := D.maps, nd := D.nd, κ := D.κ, pos := D.pos, dim := D.dim, stab_u := D.stab_u, dense := D.dense, transfer_ideal_transfer := c, frame := e
    s := _, y := y, mem := parameter_y_at_least_one, one := σ'.upper_density_J_eq_one, rel_iff_char_equiv := d }⟩⟩

end
end transcendence_bounded_freeness.embedding_data_multivariate_system_framework
