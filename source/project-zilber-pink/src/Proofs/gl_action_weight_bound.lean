import Proofs.graded_weight_factorization
import Proofs.valuation_filtration_conjugation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
open Matrix basis_good_condition nat_le_mul_class
open L (parabolic_automorphism_structure ad_antisymmetric_simultaneous_diagonalization_lie ad_negation_simultaneous_diagonalization_lie)

theorem property_R_monotone_with_params {Γ α : Type} [Group Γ] (P : Subgroup Γ) (φ : Γ → α) {N : ℕ} (h : (Set.range φ).encard ≤ N)
    (q : ∀ g g', φ g = φ g' → g⁻¹ * g' ∈ P) : P.index ≠ 0 ∧ P.index ≤ N := by
  have f : Function.Injective fun x : Γ ⧸ P => (⟨φ x.out, _, rfl⟩ : Set.range φ) := fun x y e => by
    rw [← x.out_eq, ← y.out_eq]; exact QuotientGroup.eq.2 (q _ _ (congrArg Subtype.val e))
  have a := Set.finite_of_encard_le_coe h
  have := a.to_subtype
  have := Finite.of_injective _ f
  rw [← a.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq] at h
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans h⟩
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K} {a h x y : vec_2 n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : sq_matrix n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (vec_2 n K)}
theorem ad_action_preserves_lo (p : x ∈ lo L h 0) (q : y ∈ lo L h i) : ad L K x *ᵥ y ∈ lo L h i :=
  lo_le_of_wt_le ((lo L h i).comap (ad L K x).mulVecLin) (fun j l y q => show ad L K x *ᵥ y ∈ lo L h i by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie]
    exact neg_mem (lo_le_of_wt_le ((lo L h i).comap (ad L K y).mulVecLin) (fun k l' x p => wt_subset_lo (by omega) (pure_shimura_bounds_composite_structure.ad_eigenspace_add q p)) p)) q
theorem inv_apply_2 (g : GL (Fin n) K) (y : vec_2 n K) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]
theorem gl_inverse_right_action (g : GL (Fin n) K) (y : vec_2 n K) : g.1 *ᵥ g⁻¹.1 *ᵥ y = y := inv_apply_2 g⁻¹ y
theorem filter_mul_step (g u : GL (Fin n) K) (y : vec_2 n K) : (g * u).1 *ᵥ y = g.1 *ᵥ u.1 *ᵥ y := (mulVec_mulVec _ _ _).symm
theorem weight_preserved_under_group_action (m : g ∈ G L K) : g.1 *ᵥ y ∈ wt L (g.1 *ᵥ h) i ↔ y ∈ wt L h i :=
  ⟨fun p => by simpa only [inv_apply_2] using pure_shimura_bounds_composite_structure.intertwiner_preserves_weight_space ((pure_shimura_bounds_composite_structure.group_G_membership.1 (inv_mem m)).1 _) p, pure_shimura_bounds_composite_structure.intertwiner_preserves_weight_space ((pure_shimura_bounds_composite_structure.group_G_membership.1 m).1 h)⟩
theorem lower_bound_preserved_under_group_action (m : g ∈ G L K) : g.1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i :=
  ⟨fun p => by simpa only [inv_apply_2] using intertwiner_preserves_lo ((pure_shimura_bounds_composite_structure.group_G_membership.1 (inv_mem m)).1 _) p, intertwiner_preserves_lo ((pure_shimura_bounds_composite_structure.group_G_membership.1 m).1 h)⟩
theorem cone_stable_under_group_action (m : g ∈ G L K) (z : bounded_representation_data L c h) : bounded_representation_data L c (g.1 *ᵥ h) := top_unique fun y _ => gl_inverse_right_action g y ▸
  pure_shimura_bounds_composite_structure.weight_space_determination_of_homomorphism z (g.1 *ᵥ · ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i) (by simp) (fun x y p q => by
    simpa only [mulVec_add] using add_mem p q) (fun j l y p => le_biSup (wt L _) l ((weight_preserved_under_group_action m).2 p)) _
theorem cone_negation (z : bounded_representation_data L c h) : bounded_representation_data L c (-h) := top_unique fun y _ => pure_shimura_bounds_composite_structure.weight_space_determination_of_homomorphism z (· ∈ ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (-h) i)
  (zero_mem _) (fun _ _ => add_mem) (fun j l y p => le_biSup (wt L _) (show -j ∈ Set.Icc (-c : ℤ) c from ⟨neg_le_neg l.2, neg_le.1 l.1⟩)
    (mem_wt_iff_eigenvalue.2 (by rw [ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mem_wt_iff_eigenvalue.1 p, Int.cast_neg, neg_smul]))) y
theorem ball_membership_and_difference (p : 0 ≤ r) (m : g ∈ bounded_kernel_set L v r) {s : ℝ} (q : 0 ≤ s) (w : OpSubgroupStructure v s x) : OpSubgroupStructure v s (g.1 *ᵥ x) ∧ OpSubgroupStructure v (r * s) (x - g.1 *ᵥ x) := by
  obtain ⟨-, m1, double_poly_map⟩ := (valuation_filtration_and_conjugate_bounds.group_membership_valuation_characterization p).1 m
  refine ⟨one_mul s ▸ m1.1.fin_enum_to_poly_ring w one_pos.le q, ?_⟩
  have := (valuation_filtration_and_conjugate_bounds.valuation_rank_negation double_poly_map).fin_enum_to_poly_ring w p q
  rwa [neg_sub, sub_mulVec, one_mulVec] at this
def good_element_with_ideal_power (L : structure_alt_jac n) (V : Submodule K (vec_2 n K)) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | ∀ y ∈ V, g *ᵥ y ∈ V},
  fun a b y m => by rw [← mulVec_mulVec]; exact a _ (b y m)⟩, fun y m => by rwa [one_mulVec]⟩
variable [CharZero K]
theorem bound_iterated (ok : base_change_data L v c b) : 1 ≤ b ∧ (transpose_relation L K).det ≠ 0 ∧ ∀ k, base_change_data L v c (b ^ (k + 1)) := by
  have p := v.ν.nonneg ((2 * c).factorial * (transpose_relation L K).det)
  have : v.ν ((2 * c).factorial * (transpose_relation L K).det) ≤ 1 := pure_shimura_bounds_composite_structure.le_of_gen_le ((isIntegral_natCast _).mul
    (IsIntegral.det fun _ _ => isIntegral_intCast _))
  have o : 1 ≤ b := ok.2.trans (mul_le_of_le_one_right (le_of_not_gt fun w => by nlinarith [ok.2]) this)
  exact ⟨o, fun z => by have := ok.2; rw [z, mul_zero, map_zero, mul_zero] at this; exact this.not_gt one_pos, fun k =>
    ⟨ok.1, ok.2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ o k.succ_ne_zero) p)⟩⟩
theorem lower_bound_action_stability (p : submodule_extension_structure L v c V (-a) r u) (q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) : ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i := by
  obtain ⟨s, -, rfl, p⟩ := p
  refine List.prod_induction (fun u : GL (Fin n) K => ∀ y ∈ lo L h i, u.1 *ᵥ y ∈ lo L h i) (fun g u a b y m => by
    rw [filter_mul_step]; exact a _ (b y m)) (fun y m => by rwa [Units.val_one, one_mulVec]) fun g m y w => ?_
  obtain ⟨x, m, -, -, e⟩ := p g m
  rw [e, IsNilpotent.exp, sum_mulVec]
  have : ∀ k, (ad L K x ^ k) *ᵥ y ∈ lo L h i := fun k => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k t => rw [pow_succ', ← mulVec_mulVec]; exact ad_action_preserves_lo (q x m.1 (neg_neg a ▸ m.2)) t
  exact sum_mem fun k _ => by rw [smul_mulVec]; exact Submodule.smul_of_tower_mem _ _ (this k)

omit [CharZero K] in
theorem zero_implies_property (good_dim : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) (s : g ∈ good_element_with_ideal_power L V) (p : y ∈ V) (q : y ∈ wt L (g.1 *ᵥ a) 0) :
    ad L K (g.1 *ᵥ h) *ᵥ y = 0 := by
  rw [← gl_inverse_right_action g y, weight_preserved_under_group_action s.1] at q
  have := mem_wt_iff_eigenvalue.1 ((weight_preserved_under_group_action s.1).2 (good_dim (g⁻¹.1 *ᵥ y) (s.2.2 y p) q))
  rwa [gl_inverse_right_action, Int.cast_zero, zero_smul] at this
variable (L v V a h r) in
def factorization_condition_graded_factorization_step (u u' : GL (Fin n) K) : Prop := u ∈ bounded_kernel_set L v r ∧ u * u' ∈ good_element_with_ideal_power L V ∧ ∀ m ∈ good_element_with_ideal_power L V, m.1 *ᵥ a = a →
  ∀ i y, (u' * m).1 *ᵥ y ∈ lo L (m.1 *ᵥ h) i ↔ y ∈ lo L h i
theorem period_domain_implies_product_expansion (good_dim : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0) (p : submodule_extension_structure L v c V (-a) b u) (p' : submodule_extension_structure L v c V (-a) b u⁻¹) (s : g ∈ good_element_with_ideal_power L V)
    (f : g.1 *ᵥ a = a) : (u * g).1 *ᵥ y ∈ lo L (g.1 *ᵥ h) i ↔ y ∈ lo L h i := by
  have q : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L (g.1 *ᵥ h) 0 := fun y p q => by
    rw [← gl_inverse_right_action g y, ← f, lower_bound_preserved_under_group_action s.1] at q
    rw [← gl_inverse_right_action g y, lower_bound_preserved_under_group_action s.1]
    exact good_dim _ (s.2.2 y p) q
  rw [filter_mul_step, ← lower_bound_preserved_under_group_action (y := y) s.1]
  exact ⟨fun w => by simpa only [inv_apply_2] using lower_bound_action_stability p' q _ w, lower_bound_action_stability p q _⟩
theorem rel (fin : commuting_set_cardinality_bound) (d : (transpose_relation L K).det ≠ 0) (height_zero_real : 0 < r) (z : bounded_representation_data L c h) (hV : h ∈ V) (ha : h ∈ wt L a 0)
    (good_dim : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0) {𝒜 : Subgroup (GL (Fin n) K)} (is : 𝒜 ≤ bounded_kernel_set L v 1) (sV : 𝒜 ≤ good_element_with_ideal_power L V)
    (Q : ∀ g : 𝒜, ∃ u u', factorization_condition_graded_factorization_step L v a h r V u u' ∧ g.1.1 *ᵥ a = (u * u').1 *ᵥ a) :
    (peirce_condition L v h r).relIndex 𝒜 ≠ 0 ∧ (peirce_condition L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n := by
  choose w w' p q using Q
  have s : ∀ g : 𝒜, (w g * w' g)⁻¹ * g ∈ good_element_with_ideal_power L V ∧ ((w g * w' g)⁻¹ * g).1 *ᵥ a = a := fun g =>
    ⟨mul_mem (inv_mem (p g).2.1) (sV g.2), by rw [filter_mul_step, q, inv_apply_2]⟩
  have f : ∀ g g' : 𝒜, ((w g * w' g)⁻¹ * g).1 *ᵥ h = ((w g' * w' g')⁻¹ * g').1 *ᵥ h → lifting_condition_integrality_embedding_bounded v 1 (g.1⁻¹ * g').1 ∧ ∀ i, ∀ x ∈ lo L h i,
      ∀ s, 0 ≤ s → OpSubgroupStructure v s x → ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧ OpSubgroupStructure v (|r| * s) ((g.1⁻¹ * g').1 *ᵥ x - y) := fun g g' e =>
    ⟨(is (g⁻¹ * g').2).2.1.1, fun i x m t t0 l => by
      have a1 := ball_membership_and_difference height_zero_real.le (mul_mem (p g).1 (inv_mem (p g').1)) t0 (ball_membership_and_difference one_pos.le (is g'.2) t0 l).1
      have a2 := fun y t t0 l => (ball_membership_and_difference (x := y) (s := t) one_pos.le (is (inv_mem g.2)) t0 l).1
      refine ⟨_, ((p g).2.2 _ (s g).1 (s g).2 i _).1 ?_, a2 _ _ t0 a1.1, ?_⟩
      · rw [e, ← filter_mul_step, ← filter_mul_step, ← filter_mul_step, show w' g * ((w g * w' g)⁻¹ * g) * g.1⁻¹ * (w g * (w g')⁻¹) * g' =
          w' g' * ((w g' * w' g')⁻¹ * g') by group]
        exact ((p g').2.2 _ (s g').1 (s g').2 i _).2 m
      · rw [abs_of_pos height_zero_real, filter_mul_step, ← mulVec_sub]
        exact a2 _ _ (by positivity) a1.2⟩
  refine property_R_monotone_with_params _ (fun g : 𝒜 => ((w g * w' g)⁻¹ * g).1 *ᵥ h) (fin n L K c _ d ?_) fun g g' e => ⟨f g g' e, f g' g e.symm⟩
  rintro _ ⟨g, rfl⟩
  refine ⟨cone_stable_under_group_action (s g).1.1 z, ?_⟩
  rintro _ ⟨g', rfl⟩
  refine zero_implies_property good_dim (s g).1 ((s g').1.2.1 h hV) ?_
  rw [(s g).2]
  exact (congrArg (fun a => _ ∈ wt L a 0) (s g').2).mp ((weight_preserved_under_group_action (s g').1.1).2 ha)

theorem to_mvpolynomial (p1 : step_4_factorization_property) (dom : weight_inclusion) (un : filtered_lifting_statement) (fin : commuting_set_cardinality_bound) (combined_gauge_map : growth_bound_def) (surjectivity_onto_X : unipotent_surjection_statement) (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) : ranking_property := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, combined_gauge_map⟩ := combined_gauge_map n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, combined_gauge_map⟩ := combined_gauge_map c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, surjectivity_onto_X⟩ := surjectivity_onto_X c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨index_three, d, ok⟩ := bound_iterated pd.ok.1
  have nat_poly_bound_growth_bound_predicates : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ index_three
  obtain ⟨a, r, sp, height_zero_real, rc, ⟨a', chain_tails_property, Q⟩, integral_fixed_point_structure⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((nat_poly_bound_growth_bound_predicates (Nat.le_add_left _ _)).trans_lt l)
  have la := mem_filter_decreasing ((combined_gauge_map L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (nat_poly_bound_growth_bound_predicates (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace surjectivity_onto_X := (surjectivity_onto_X n L K v b pd.ok.1).1
  have submatrix_2 := pd.embed_to_r_vector.1.1
  obtain ⟨h, x, E, F, B, top_level_sigma_equals_base, good_dim⟩ := dom c (by omega) L K T R e μ a d submatrix_2 pd.embed_to_r_vector.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (mod_p_ring_hom n n' L L' K T' R' e e' ψ d (bound_iterated pd.ok.2).2.1 pd.embed_to_r_vector.1 pd.embed_to_r_vector.2.2).2.2
  replace hy : good_element_structure_graded_factorization_step R' e := ⟨submatrix_2, pd.embed_to_r_vector.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 combined_gauge_map dom
  have range_e_mulvec_iff_fixed : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, submatrix_2.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (range_e_mulvec_iff_fixed _).2 (commutator_x submatrix_2 ((range_e_mulvec_iff_fixed x).1 p) ((range_e_mulvec_iff_fixed y).1 q))
  have binomial_transform_element := (range_e_mulvec_iff_fixed a).2 sp.2.2.1
  have hV := (range_e_mulvec_iff_fixed h).2 top_level_sigma_equals_base.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have product_triple_homomorphism : 0 < ρ := by rw [hρ]; positivity
  have h_radius_2 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have product_triple_le : ρ ≤ 1 := by
    by_contra! w
    exact (h_radius_2.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (good_dim 0 y q ((range_e_mulvec_iff_fixed y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (range_e_mulvec_iff_fixed y).1 p ▸ lo_le_of_wt_le ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (good_dim k _ (pure_shimura_bounds_composite_structure.intertwiner_preserves_weight_space (submatrix_2.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, submatrix_2.1])).2 (by omega)) q
  have key : ∀ u u', submodule_extension_structure L v c V a r u → submodule_extension_structure L v c V (-a) (b ^ C₁) u' → factorization_condition_graded_factorization_step L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub binomial_transform_element height_zero_real.le ((le_mul_of_one_le_left height_zero_real.le (one_le_pow₀ (one_le_pow₀ index_three))).trans
      (hρ.ge.trans (product_triple_le.trans (one_le_pow₀ index_three))))).2
    have U' := (un (-a) _ (cone_negation sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem binomial_transform_element) (by positivity)
      (nat_poly_bound_growth_bound_predicates (k := C₁) (by omega))).2
    have w : ∀ u, submodule_extension_structure L v c V a r u → lifting_condition_integrality_embedding_bounded v 1 u.1 := fun u p => by
      simpa using (matrix_valuation_monotone_in_rank (U u p).2.1 (hρ.ge.trans product_triple_le)).add identity_matrix_degree_zero
    exact ⟨(valuation_filtration_and_conjugate_bounds.group_membership_valuation_characterization product_triple_homomorphism.le).2 ⟨surjectivity_onto_X (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨surjectivity_onto_X (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨surjectivity_onto_X (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => period_domain_implies_product_expansion d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := key u u' p p'
  replace unit_shift_lemma := unit_shift_lemma 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at unit_shift_lemma
  have paired_weight_bracket_h_e_o := (range_e_mulvec_iff_fixed _).1 (matrix_left_inverse.2.1 h hV)
  have pair_four_eq_neg_2 : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← gl_inverse_right_action u' y, ← filter_mul_step, lower_bound_preserved_under_group_action matrix_left_inverse.1, unit_shift_lemma]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨top_level_sigma_equals_base.ty, top_level_sigma_equals_base.mem, lift_zero_mem R' T' (R'.dec _).1 fun k o => (o ?_).elim, paired_weight_bracket_h_e_o,
    fun z => top_level_sigma_equals_base.w.2.2.1 (by rw [← inv_apply_2 (u * u') h, z, mulVec_zero]), cone_stable_under_group_action matrix_left_inverse.1 top_level_sigma_equals_base.w.2.2.2⟩, product_triple_homomorphism, h_radius_2, fun i =>
    ⟨fun y m s p q => ⟨_, (pair_four_eq_neg_2 i _).1 ((gl_inverse_right_action u y).symm ▸ m), ball_membership_and_difference product_triple_homomorphism.le (inv_mem matrix_right_inverse) p q⟩,
      fun y m s p q => ⟨_, (pair_four_eq_neg_2 i y).2 m, ball_membership_and_difference product_triple_homomorphism.le matrix_right_inverse p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.scaling_factor_existence paired_weight_bracket_h_e_o o
    have := prime_in_base_ring R' (c_k_in_T R' k) k ((u * u').1 *ᵥ h)
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, zero_implies_property (y := R'.c k) d0 matrix_left_inverse ((range_e_mulvec_iff_fixed _).2 (commutator_x submatrix_2 w (hy.star_pair_index k w).1)) (w_is_grade_zero R' chain_tails_property (c_k_in_T R' k)), neg_zero, mulVec_zero, iterate_R_ge_two, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (range_e_mulvec_iff_fixed _).2 (by
    rw [mulVec_mulVec, pure_shimura_bounds_composite_structure.centralizer_singleton_membership.1 (is.1 m).2, ← mulVec_mulVec, (range_e_mulvec_iff_fixed y).1 p])
  exact rel fin d product_triple_homomorphism top_level_sigma_equals_base.w.2.2.2 hV (w_is_grade_zero R sp.1 top_level_sigma_equals_base.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := integral_fixed_point_structure 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
