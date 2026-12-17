import Proofs.algebraic_independence_transfer_2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.finite_orbit_finiteness
open MvPolynomial IntermediateField E291425 Matrix height_chain_conjectures.approximation_germ_main height_chain_conjectures.W
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield reducible_to_good_system Lift torus_embedding_data derivative_integral_vanishing iterate_property_transfer)
noncomputable section
variable {κ Ω W L σ : Type} [Field κ] [Field Ω] [Field W] [Field L] [Algebra κ Ω] [Algebra κ W] [Algebra κ L]

theorem algebraic_independence_base_existence [IsAlgClosed κ] [CharZero κ] [Algebra Ω W] [IsScalarTower κ Ω W] {f : homogeneous_injective_system κ 2} {l m : ℕ} {ι : Fin 3 → hermitian_complex_structure Ω 1}
    (hm : ∀ i, (ι i).IsHomogeneous m) (m0 : 0 < m) {w : Fin 2 → W} (hw : AlgebraicIndependent Ω w) {Ψ : W →ₐ[κ] W}
    (hx : Ψ ∘ scaled_y0 ι w = (f.pow l).primrec_fst_of_tuple (scaled_y0 ι w)) {ψ : homogeneous_injective_system κ 1} {c : W} (hψ : ψ.primrec_fst_of_tuple w = c • Ψ ∘ w) (integral_operator_analytic : 0 < l) (d2 : 2 ≤ ψ.d)
    (base : ∀ y : Fin 3 → κ, Base (scaled_y0 ι w) (w 0 / w 1) ((f.pow l).primrec_fst_of_tuple y) → Base (scaled_y0 ι w) (w 0 / w 1) y) :
    ∃ R, forward_invariant_set_structure f l ψ R ∧ (∀ s : Fin 2 → Ω, isometry_structure R (scaled_y0 ι s) s) ∧ ∀ y : Fin 3 → κ, (∀ s, isometry_structure R y s) → Base (scaled_y0 ι w) (w 0 / w 1) y := by
  obtain ⟨R, r1, r2⟩ := coeff_invert_map (κ := κ) (scaled_y0 ι w) w
  have period_matrix_col0 := hw.ne_zero 1
  have sp : ∀ P : MvPolynomial zero_counting_open_domain κ, aeval (Sum.elim (scaled_y0 ι w) w) P = 0 → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra κ L]
      [IsScalarTower κ Ω L] (s : Fin 2 → L), aeval (Sum.elim (scaled_y0 ι s) s) P = 0 := fun P h => by
    have e : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra κ L] [IsScalarTower κ Ω L] (s : Fin 2 → L),
        aeval s (aeval (Sum.elim ι X) P : hermitian_complex_structure Ω 1) = aeval (Sum.elim (scaled_y0 ι s) s) P := fun L _ _ _ _ s =>
      (comp_aeval_apply _ ((aeval s : hermitian_complex_structure Ω 1 →ₐ[Ω] L).restrictScalars κ) P).trans (congrArg (aeval · P)
        (_root_.funext fun o => by cases o; exacts [rfl, aeval_X _ _]))
    intro L _ _ _ _ s
    rw [← e, hw.eq_zero_of_aeval_eq_zero _ ((e W w).trans h), map_zero]
  have al : ∀ (P : MvPolynomial zero_counting_open_domain κ) (y : Fin 3 → κ), (∀ s : Fin 2 → κ, aeval (Sum.elim y s) P = 0) ↔
      aeval (Sum.elim (fun i => algebraMap κ W (y i)) w) P = 0 := fun P y => by
    have e : ∀ (L : Type) [Field L] [Algebra κ L] (s : Fin 2 → L), aeval s (aeval (Sum.elim (fun i => C (y i)) X) P :
        MvPolynomial (Fin 2) κ) = aeval (Sum.elim (fun i => algebraMap κ L (y i)) s) P := fun L _ _ s =>
      (comp_aeval_apply _ _ P).trans (congrArg (aeval · P) (_root_.funext fun o => by cases o; exacts [aeval_C _ _, aeval_X _ _]))
    refine ⟨fun h => ?_, fun h s => (e κ s).symm.trans ?_⟩
    · rw [← e, cone_finite_set_vanishing (RingHom.id κ) fun s => (e κ s).trans (h s), map_zero]
    · rw [(hw.restrictScalars (algebraMap κ Ω).injective).eq_zero_of_aeval_eq_zero _ ((e W w).trans h), map_zero]
  have box_power : ∀ y : Fin 3 → κ, (∀ s, isometry_structure R y s) → Base (scaled_y0 ι w) (w 0 / w 1) y := fun y h P hP => by
    obtain ⟨P', p⟩ := house_bound_upgrade (Ω := κ) (σ := zero_counting_open_domain) (fun o : Option (Fin 3) => o.elim (X (.inr 0)) fun i => X (.inl i))
      (fun o => o.elim (X (.inr 1)) fun _ => 1) P
    have p' : ∀ (y : Fin 3 → W) (b : W), b ≠ 0 → (aeval (Sum.elim y (b • w)) P' = 0 ↔
        aeval (fun o : Option (Fin 3) => o.elim (w 0 / w 1) y) P = 0) := fun y b z =>
      (p W _ fun o => by cases o <;> simp [z, period_matrix_col0]).trans (Eq.congr_left (congrArg (aeval · P)
        (_root_.funext fun o => by cases o <;> simp [mul_div_mul_left _ _ z])))
    have p1 := fun y => p' y 1 one_ne_zero
    simp only [one_smul] at p1
    refine (p1 _).1 ((al P' y).1 fun s => r2 P' (fun a b => ?_) y s (h s))
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : κ) m0
    have := sp P' ((p1 _).2 hP) W (algebraMap κ W c • w)
    rw [show scaled_y0 ι (algebraMap κ W c • w) = algebraMap κ W c ^ m • scaled_y0 ι w from _root_.funext fun i => aeval_smul_homogeneous_valuation_ring_hom_properties_8 (hm i) _ _,
      ← map_pow, hc] at this
    exact (p' _ _ ((_root_.map_ne_zero _).2 b.ne_zero)).2 ((p' _ _ ((_root_.map_ne_zero _).2 fun z => a.ne_zero (by
      rw [← hc, z, zero_pow m0.ne']))).1 this)
  have box_scalar_multiple : ∀ y : Fin 3 → κ, Base (scaled_y0 ι w) (w 0 / w 1) y → ∀ s, isometry_structure R y s := fun y h s P hP => by
    obtain ⟨⟨e, he⟩, h0⟩ := r1 P hP
    have k : ∀ y : Fin 3 → W, aeval (Sum.elim y w) P = w 1 ^ e.2 * aeval (fun o : Option (Fin 3) => o.elim (w 0 / w 1) y)
        (aeval (Sum.elim (fun i => X (some i)) ![X none, 1]) P : MvPolynomial (Option (Fin 3)) κ) := fun y => by
      have := homogeneous_scaling_aeval he 1 (w 1) y ![w 0 / w 1, 1]
      rw [one_smul, one_pow, one_mul, show w 1 • ![w 0 / w 1, 1] = w from _root_.funext (Fin.forall_fin_two.2
        ⟨mul_div_cancel₀ _ period_matrix_col0, mul_one _⟩)] at this
      rw [this, comp_aeval_apply]
      exact congrArg (fun z => _ * aeval z P) (_root_.funext (Sum.forall.2 ⟨fun i => by simp,
        Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩))
    refine (al P y).2 ?_ s
    rw [k, h _ ((mul_eq_zero.1 ((k _).symm.trans h0)).resolve_left (pow_ne_zero _ period_matrix_col0)), mul_zero]
  refine ⟨R, ⟨⟨integral_operator_analytic, d2⟩, fun P h => (r1 P h).1, fun y s z P hP => ?_, fun y h => box_scalar_multiple y (base y (box_power _ h))⟩,
    fun s P hP => sp P (r1 P hP).2 Ω s, box_power⟩
  obtain ⟨⟨e, he⟩, h0⟩ := r1 P hP
  have k : ∀ (L : Type) [Field L] [Algebra κ L] (y : Fin 3 → L) (s : Fin 2 → L), aeval (Sum.elim y s) (aeval (Sum.elim
      (fun i => rename .inl ((f.pow l).F i)) fun i => rename .inr (ψ.F i)) P : MvPolynomial zero_counting_open_domain κ) =
      aeval (Sum.elim ((f.pow l).primrec_fst_of_tuple y) (ψ.primrec_fst_of_tuple s)) P := fun L _ _ y s =>
    (comp_aeval_apply _ _ P).trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> exact aeval_rename _ _ _))
  refine (k κ y s).symm.trans (r2 _ (fun a b => ?_) y s z)
  rw [k, homogeneous_injective_system.lin_map_smul, homogeneous_injective_system.lin_map_smul, ← hx, hψ, smul_smul, homogeneous_scaling_aeval he, ← Sum.comp_elim]
  exact mul_eq_zero_of_right _ ((comp_aeval_apply _ Ψ P).symm.trans ((congrArg Ψ h0).trans (map_zero Ψ)))

theorem transcendental_not_base_three [Infinite κ] {x : Fin 3 → W} {u : W} (t : Transcendental κ u) (a : u ∈ epsilon_closure κ (Set.range x)) :
    ¬ ∀ y : Fin 3 → κ, Base x u y := fun h =>
  (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun P hP => cone_finite_set_vanishing (RingHom.id κ) fun z => by
    obtain ⟨p, hp⟩ := option_var_univariate_reduction P (z ∘ some)
    obtain rfl := transcendental_iff.1 t p ((hp W u).trans (h _ P hP))
    exact Eq.trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> rfl)) ((hp κ (z none)).symm.trans (map_zero _)))).2
    (isAlgebraic_adjoin_iff.1 (mem_closure_iff_algebraic.1 a))

theorem base_iff_eval_eq_zero (j : L →ₐ[κ] W) {x : Fin 3 → L} {u : L} {y : Fin 3 → κ} : Base (j ∘ x) (j u) y ↔ Base x u y := by
  have e : ∀ (x : Fin 3 → L) (P : MvPolynomial (Option (Fin 3)) κ), aeval (fun o : Option (Fin 3) => o.elim (j u) fun i => j (x i)) P
      = 0 ↔ aeval (fun o : Option (Fin 3) => o.elim u x) P = 0 := fun x P => (Eq.congr_left ((comp_aeval_apply _ j P).trans
    (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> rfl))).symm).trans (map_eq_zero j)
  refine forall_congr' fun P => imp_congr (e x P) ?_
  rw [← e]
  simp only [AlgHom.commutes]

theorem pullback_algebra_hom (j : L →ₐ[κ] W) {kt : Subfield κ} {v : σ → L} (h : torus_embedding_data kt fun i => j (v i)) : torus_embedding_data kt v := fun P Q a b =>
  h P Q ((comp_aeval_apply _ j P).symm.trans ((map_eq_zero j).2 a))
    ((comp_aeval_apply _ j Q).symm.trans_ne ((_root_.map_ne_zero j).2 b))

theorem transition_invariant_iff (j : L →ₐ[κ] W) {s : Set L} {a : L} : j a ∈ epsilon_closure κ (j '' s) ↔ a ∈ epsilon_closure κ s := by
  rw [mem_closure_iff_algebraic, mem_closure_iff_algebraic, ← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (equivMap _ j) j j.injective (by ext; rfl)

theorem span_commutes_alg_hom (j : L →ₐ[κ] W) (x : σ → L) : j '' ratio_in_field x = ratio_in_field (j ∘ x) := Set.ext fun _ =>
  ⟨fun ⟨_, ⟨i, k, e⟩, h⟩ => ⟨i, k, h.symm.trans (e ▸ map_div₀ j _ _)⟩, fun ⟨i, k, e⟩ => ⟨_, ⟨i, k, rfl⟩, e ▸ map_div₀ j _ _⟩⟩

theorem aeval_in_over_ring {K : IntermediateField κ W} {y : σ → W} (h : ∀ i, y i ∈ K) (P : MvPolynomial σ κ) : aeval y P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact K.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (h i)

theorem scale_factor_decomposition {x : Fin 3 → W} (h : x 0 ≠ 0) : x = x 0 • fun i => x i / x 0 :=
  _root_.funext fun _ => (mul_div_cancel₀ _ h).symm

theorem group_action_span_subset_algebraic_closure (G : homogeneous_injective_system κ 2) {x : Fin 3 → W} (h : x 0 ≠ 0) : ratio_in_field (G.primrec_fst_of_tuple x) ⊆ epsilon_closure κ (ratio_in_field x) := by
  rintro _ ⟨i, j, rfl⟩
  have m := aeval_in_over_ring fun i => subset_adjoin κ (ratio_in_field x) ⟨i, 0, rfl⟩
  rw [(congrArg G.primrec_fst_of_tuple (scale_factor_decomposition h)).trans (G.lin_map_smul _ _)]
  exact adjoin_subset_integral_closure (Set.mem_of_eq_of_mem (mul_div_mul_left _ _ (pow_ne_zero _ h)) (div_mem (m _) (m _)))

theorem span_subset_algebraic_closure_range (x : σ → W) : ratio_in_field x ⊆ epsilon_closure κ (Set.range x) := fun _ ⟨i, j, e⟩ =>
  e ▸ adjoin_subset_integral_closure (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

theorem flatness_restrict [IsAlgClosed W] (G : homogeneous_injective_system κ 2) {x : Fin 3 → W} (ind : AlgebraicIndependent κ x) {Ψ : W →ₐ[κ] W}
    (hx : Ψ ∘ x = G.primrec_fst_of_tuple x) : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra κ L) (j : L →ₐ[κ] W)
      (x' : Fin 3 → L) (φ : L →ₐ[κ] L), j ∘ x' = x ∧ Lift G.F x' φ ∧ (∀ a, j (φ a) = Ψ (j a)) ∧
        epsilon_closure κ (Set.range x) ⊆ Set.range j := by
  obtain ⟨L, c, hL⟩ : ∃ L : IntermediateField κ W, IsAlgClosed L ∧ ∀ a, a ∈ L ↔ a ∈ epsilon_closure κ (Set.range x) :=
    ⟨(algebraicClosure (adjoin κ (Set.range x)) W).restrictScalars κ,
      (algebraicClosure.isAlgClosure (adjoin κ (Set.range x)) W).isAlgClosed, fun _ => mem_algebraicClosure_iff.trans mem_closure_iff_algebraic.symm⟩
  obtain ⟨x, rfl⟩ : ∃ x' : Fin 3 → L, L.val ∘ x' = x := ⟨fun i => ⟨x i, (hL _).2 (subset_alg_indep_closure _ ⟨i, rfl⟩)⟩, rfl⟩
  refine ⟨L, _, c, _, L.val, x, (Ψ.comp L.val).codRestrict L.toSubalgebra fun a => (hL _).2 (limit_height_le_a ?_
    ((transition_invariant_iff Ψ).2 ((hL _).1 a.2))), rfl, ⟨ind.of_comp _, fun a => mem_closure_iff_algebraic.1 ((transition_invariant_iff L.val).1 ?_), fun i => Subtype.ext
      ((congrFun hx i).trans (comp_aeval_apply _ L.val _).symm)⟩, fun _ => rfl, fun a h => ⟨⟨a, (hL a).2 h⟩, rfl⟩⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact adjoin_subset_integral_closure (Set.mem_of_eq_of_mem (congrFun hx i) (aeval_in_over_ring (fun i => subset_adjoin _ _ (Set.mem_range_self i)) _))
  · rw [← Set.range_comp]
    exact (hL _).1 a.2

variable [IsAlgClosed Ω] {k₀ : Subfield Ω}

theorem implies_alg_closed (h : algebraically_closed_in_subfield k₀) : IsAlgClosed k₀ := .of_exists_root _ fun p m i => by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p (Polynomial.degree_pos_of_irreducible i).ne'
  exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ Ω).injective
    ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩

omit [IsAlgClosed Ω] in
theorem quadratic_integral_bound [IsAlgClosed k₀] (Φ : homogeneous_injective_system Ω 1) (h : ∀ i, closure_under_ops_analytic_closure_operations k₀ (Φ.F i)) : ∃ Φ', Φ = mul_mem_pow_subgroup k₀.subtype Φ' := by
  choose G hG using fun i => (mem_range_map_iff_coeffs_subset (f := k₀.subtype) (x := Φ.F i)).2 fun c m =>
    let ⟨α, _, y⟩ := mem_coeffs_iff.1 m; ⟨⟨_, h i α⟩, y.symm⟩
  exact ⟨⟨G, Φ.d, Φ.d_pos, fun i => .of_map k₀.subtype.injective (hG i ▸ Φ.hom i), fun s e => _root_.funext fun j =>
    Subtype.ext (congrFun (Φ.factorial_from_nonvanishing (k₀.subtype ∘ s) fun i => by rw [← hG, eval_comp_ring_hom, e, map_zero]) j)⟩,
    homogeneous_injective_system.ext_of_F_and_d (_root_.funext fun i => (hG i).symm) rfl⟩

theorem commutator_set [Algebra Ω W] {w : Fin 2 → W} (hw : AlgebraicIndependent Ω w) : Transcendental Ω (w 0 / w 1) := fun h => by
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible h.isIntegral))
  have := congrArg (eval ![1, 0]) (hw.eq_zero_of_aeval_eq_zero (X 0 - C r * X 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, hr, div_mul_cancel₀ _ (hw.ne_zero 1), sub_self]))
  simp at this

end
end height_chain_conjectures.finite_orbit_finiteness
