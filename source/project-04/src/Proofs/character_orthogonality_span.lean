module

public import Proofs.lifted_eval_independence
import Proofs.finite_sum_identities

@[expose] public section

open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : transfer_structure_congruence p j} {d : ℕ} {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem p_map_decomposition {q : ℕ} (a : ℕ →₀ ZMod q) (ω : product_finite_type) :
    submodule_x q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => coeff_in_W_of_sum_mem q (ι l) ω) a := rfl

theorem linear_independence_of_single_basis {R : Type} [CommRing R] (g : eventually_stabilizing_equiv R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l : s => l.1) Subtype.val_injective

theorem equiv_between_generators {R : Type} [CommRing R] [Nontrivial R] {g g' : eventually_stabilizing_equiv R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s') (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (linear_independence_of_single_basis g s)
  let b' := (Module.Basis.span (linear_independence_of_single_basis g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · have := b.invertibleToMatrix c
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm

theorem span_invariance_under_good_element (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) : Submodule.span (ZMod (p ^ (j + 1))) (derivation_wronskian_property_transfer g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (Finset.range d : Set ℕ)
  have one : Submodule.span _ (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map : Submodule.span _ (derivation_wronskian_property_transfer g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le : N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin : (N : Set (localization_at_prime_derivation_existence_localization p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps : Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn

omit [Fact p.Prime] in
theorem character_orthogonality_on_span {a : localization_at_prime_derivation_existence_localization p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (derivation_wronskian_property_transfer g '' s)) :
    measurable_wrt (submodule_x _ ι a) fun ω (l : s) => lifted_char_poly_eval ι g l ω := fun ω ω' e => by
  rw [p_map_decomposition, p_map_decomposition]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩

theorem linear_combination_preserves_relation {R : Type} [CommRing R] [Fintype R] {E : σ → product_finite_type → R} (hE : uniform_random_variable fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : uniform_random_variable fun ω α => linear_map_preserves_reduction (M α) E ω :=
  hE.comp (surj_hom_preserves_independence M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
theorem pair_independent {R : Type} [AddCommGroup R] [Fintype R] {E : σ → product_finite_type → R} (hE : uniform_random_variable fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : uniform_random_variable (shifted_pair (E a) (E b)) :=
  hE.comp (surj_hom_preserves_independence ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)

structure good_function_structure_character_orthogonality_independence (x : reduction_structure_residue_map_module_structure W (j + 1)) (m : ℝ) : Prop where
  Z_equiv : eqv_and_measurable_structure x
  flat : Le x x
  G_le_W : Le x (kernel_quotient_path_construction W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, uniform_random_variable E → x (fun ω => β * E ω) = x E
  mass : ∀ E, uniform_random_variable E → inner_product_form (kernel_quotient_path_construction W E) (x E) = m
def V (ι : ℕ ↪ ℕ) (x : reduction_structure_residue_map_module_structure W (j + 1)) (g : transfer_structure_congruence p j) (s : Finset ℕ) : W.M.F := box_finset_sum s fun l => x (lifted_char_poly_eval ι g l)

variable {x y : reduction_structure_residue_map_module_structure W (j + 1)} {m : ℝ}
theorem V_equivariance_under_group_action (hx : Eqv x) (g' : transfer_structure_congruence p j) : sq_2 _ ι g' • V ι x g s = V ι x (g' * g) s := by
  rw [V, smul_finsum_x]
  exact finsum_congr_probabilistic_independence_bounds fun l _ => by rw [hx _ _ (single_lifted_eval_independent ι g l), lifted_eval_multiplicative]
theorem V_satisfies_divisibility_condition (hx : Eqv x) (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) ι d) (V ι x g (Finset.range d)) :=
  (indexed_set_nonempty_closed _).1.box_finset_sum fun l hl =>
    (hx.holds_operator_norm_indicator_properties (single_lifted_eval_independent ι g l)).atom_in_empty_support (eval_depends_on_finite_vars ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]
theorem up_successor_bound {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G) :
    good_function_structure_character_orthogonality_independence (G.up (j + 1)) (j * eval_option_pl_u η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.G_up_n_properties h j.le_succ
  ⟨a, b, c, d, e⟩

theorem exists_bounded_finite_set (hx : eqv_and_measurable_structure x) {E : σ → product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, is_nonpositive_on_special_set y :=
  let ⟨one, ind⟩ := indep_pi_family_iff.1 hE
  exists_convex_set_containing_family ind fun α => ⟨hx.phi_satisfies_property _ (one α), hx.eqv.holds_operator_norm_indicator_properties (one α)⟩

theorem unit_matrix_sum_invariance (hx : good_function_structure_character_orthogonality_independence x m) {E : σ → product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (box_finset_sum Finset.univ fun α => x (linear_map_preserves_reduction (M α) E)) = box_finset_sum Finset.univ fun α => x (E α) := by
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun M =>
    IsUnit M ∧ (box_finset_sum Finset.univ fun α => x (linear_map_preserves_reduction (M α) E)) = box_finset_sum Finset.univ fun α => x (E α)
  have add : ∀ (n : ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit' : IsUnit (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := exists_bounded_finite_set hx.Z_equiv (linear_combination_preserves_relation hE unit)
    obtain ⟨h_filtration_3, bounded_finite_set_2, mem', -⟩ := exists_bounded_finite_set hx.Z_equiv (linear_combination_preserves_relation hE unit')
    have row : linear_map_preserves_reduction (M a + (n : ZMod (p ^ (j + 1))) • M b) E = fun ω => linear_map_preserves_reduction (M a) E ω + n • linear_map_preserves_reduction (M b) E ω := by
      funext ω
      simp [linear_map_preserves_reduction, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.finsum_fin_two hab mem, bounded_finite_set_2.finsum_fin_two hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.le_integer_shift hx.Z_equiv.eqv hx.Z_equiv.eqv n (pair_independent (linear_combination_preserves_relation hE unit) hab)]
    refine congrArg _ (finsum_congr_probabilistic_independence_bounds fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (unit_matrix_property_propagation ∅ P ⟨isUnit_one, finsum_congr_probabilistic_independence_bounds fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [linear_map_preserves_reduction, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (finsum_congr_probabilistic_independence_bounds fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((indep_pi_family_iff.1 (linear_combination_preserves_relation hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [linear_map_preserves_reduction, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]

theorem exists_bounded_finite_set_indexed (hx : eqv_and_measurable_structure x) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ l ∈ s, x (lifted_char_poly_eval ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, is_nonpositive_on_special_set y :=
  (exists_bounded_finite_set hx (lifted_eval_finset_independent ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩

theorem V_span_invariance (hx : good_function_structure_character_orthogonality_independence x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (derivation_wronskian_property_transfer g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (derivation_wronskian_property_transfer g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨linear_le_two_pow p j⟩
  obtain ⟨i, M, hM, row⟩ := equiv_between_generators e
  obtain ⟨𝒦, flat, mem, -⟩ := exists_bounded_finite_set_indexed hx.Z_equiv ι g s
  obtain ⟨h_filtration_3, bounded_finite_set_2, mem', -⟩ := exists_bounded_finite_set_indexed hx.Z_equiv ι g' s'
  have left : V ι x g s = box_finset_sum Finset.univ fun α : s => x (lifted_char_poly_eval ι g α) :=
    flat.sum_eq_by_coefficient_agreement mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => inner_product_form z (x (lifted_char_poly_eval ι g l))).symm
  have right : V ι x g' s' = box_finset_sum Finset.univ fun α : s => x (lifted_char_poly_eval ι g' (i α)) :=
    bounded_finite_set_2.sum_eq_by_coefficient_agreement mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => inner_product_form z (x (lifted_char_poly_eval ι g' l))).symm.trans
        (i.sum_comp fun α => inner_product_form z (x (lifted_char_poly_eval ι g' α))).symm
  rw [left, right, ← unit_matrix_sum_invariance hx (lifted_eval_finset_independent ι g s) hM]
  refine finsum_congr_probabilistic_independence_bounds fun α _ => congrArg x (funext fun ω => ?_)
  rw [lifted_char_poly_eval, derivation_wronskian_property_transfer, row, p_map_decomposition, map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  rfl
theorem V_unit_generator_range (hx : good_function_structure_character_orthogonality_independence x m) (hg : eventually_stabilizing_equiv.stabilized_up_to_n g d) : V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  V_span_invariance hx (span_invariance_under_good_element hg).symm

theorem V_has_property (hx : eqv_and_measurable_structure x) : is_nonpositive_on_special_set (V ι x g s) :=
  let ⟨_, flat, mem, phi_satisfies_property⟩ := exists_bounded_finite_set_indexed hx ι g s
  phi_satisfies_property _ (flat.finsum_mem_cone mem)
theorem V_in_family (hx : Eqv x) : V ι x g s ∈ common_fixed_set W ι g :=
  common_fixed_set_nonempty.box_finset_sum fun l _ => annihilator_membership_implies_module (hx.holds_operator_norm_indicator_properties (single_lifted_eval_independent ι g l))

theorem V_coefficient_extraction (hx : eqv_and_measurable_structure x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : stabilizer_of_fixed_point (lifted_char_poly_eval ι g i) u) :
    inner_product_form (V ι x g s) u = inner_product_form (x (lifted_char_poly_eval ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_bounded_finite_set_indexed hx ι g s
  have split : V ι x g s = V ι x g (s.erase i) ⊞₂ x (lifted_char_poly_eval ι g i) := by
    rw [add2_comm, V, V, ← finset_barycenter_insert (u := fun l => x (lifted_char_poly_eval ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind : Indep (fun ω (l : s.erase i) => lifted_char_poly_eval ι g l ω) (lifted_char_poly_eval ι g i) :=
    (disjoint_lifted_eval_independent ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix : stabilizer_of_fixed_point (fun ω (l : s.erase i) => lifted_char_poly_eval ι g l ω) (V ι x g (s.erase i)) :=
    (config_range_nonempty_closed _).1.box_finset_sum fun l hl => (hx.eqv.holds_operator_norm_indicator_properties (single_lifted_eval_independent ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (pythagorean_independent_families ind (x' := 0) (V_has_property hx) (fun _ _ => (inner_zero_right_normed_cone_structure_2 _).le) (by simpa using V_has_property hx) fix
    (config_range_nonempty_closed _).1.zero (hx.eqv.holds_operator_norm_indicator_properties (single_lifted_eval_independent ι g i)) hu).2.1
  rw [split, ← midpoint_zero_left u, this, inner_zero_left_normed_cone_structure_2, zero_add, midpoint_zero_left]

theorem V_finsupp_evaluation (hx : good_function_structure_character_orthogonality_independence x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    inner_product_form (V ι x g s) (V_sum W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(general_finsupp_image_decomposition ι g β).up_n_eq_low_iff _ (V_in_family hx.Z_equiv.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(lifted_eval_is_characteristic ι g l).top, V_coefficient_extraction hx.Z_equiv (hβ hl) (satisfies_probabilistic_independence_bounds_2 (single_lifted_eval_independent ι g l).1), dist_symm_normed_cone_structure,
    hx.mass _ (single_lifted_eval_independent ι g l)]

theorem finsupp_single_V_identity : V_sum W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (kernel_quotient_path_construction W) g s := by
  refine (general_finsupp_image_decomposition ι g _).unique_2 (fiber_data_structure.box_finset_sum common_fixed_set_nonempty fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := general_finsupp_image_decomposition (W := W) ι g (Finsupp.single l (1 : ℝ≥0))
  rwa [map_single_nonneg_scalar, one_smul] at this

theorem convolution_distributes_over_sum (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) {A B : ℕ → product_finite_type → ZMod (p ^ (j + 1))}
    (h : uniform_random_variable (shifted_pair (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (box_finset_sum s fun l => x (A l)) ⊞₂ (box_finset_sum s fun l => y (B l)) = box_finset_sum s fun l => x (A l) ⊞₂ y (B l) := by
  have sum : uniform_random_variable fun ω (α : s ⊕ s) => Sum.elim (fun l : s => A l) (fun l : s => B l) α ω := by
    convert h.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := indep_pi_family_iff.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := exists_convex_set_containing_family ind (x := Sum.elim (fun l : s => x (A l)) fun l : s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.phi_satisfies_property _ (one (.inl l)), hx.eqv.holds_operator_norm_indicator_properties (one (.inl l))⟩, ⟨hy.phi_satisfies_property _ (one (.inr l)), hy.eqv.holds_operator_norm_indicator_properties (one (.inr l))⟩])
  exact (flat.finsum_distrib (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm

theorem scalar_mult_V_convolution_identity (hx : good_function_structure_character_orthogonality_independence x m) {τ : equiv_relabeling_as_monodromy_matrix} (hτ : renaming_split_condition (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V even_embedding x 1 (Finset.range d) ⊞₂ kernel_quotient_path_construction W (main_implication_from_degree (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) =
      V odd_embedding x 1 (Finset.range d) ⊞₂ kernel_quotient_path_construction W (main_implication_from_degree (variable_set_upto_n (p ^ (j + 1)) even_embedding d)) := by
  have one : eventually_stabilizing_equiv.stabilized_up_to_n (1 : transfer_structure_congruence p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co : ∀ ι l, lifted_char_poly_eval ι (1 : transfer_structure_congruence p j) l = coeff_in_W_of_sum_mem _ (ι l) := eval_single_basis
  have subring_e := measurable_swap_pair (independence_of_indexed_families_character_orthogonality_independence_2 (linear_le_two_pow p j) (Finset.range d))
  have indicator_weighted_sum_circuit_complexity_encoding : τ • V even_embedding x 1 (Finset.range d) =
      box_finset_sum (Finset.range d) fun l => x fun ω => coeff_in_W_of_sum_mem _ (odd_embedding l) ω + coeff_in_W_of_sum_mem _ (even_embedding l) ω := by
    rw [V, smul_finsum_x]
    refine finsum_congr_probabilistic_independence_bounds fun l hl => ?_
    rw [hx.Z_equiv.eqv _ _ (single_lifted_eval_independent even_embedding 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [indicator_weighted_sum_circuit_complexity_encoding, ← (map_range_sum_specialization one).1, finsupp_single_V_identity, V, V]
  simp only [co]
  rw [convolution_distributes_over_sum (A := fun l => coeff_in_W_of_sum_mem _ (odd_embedding l)) hx.Z_equiv equiv_const_map subring_e,
    convolution_distributes_over_sum (A := fun l ω => coeff_in_W_of_sum_mem _ (odd_embedding l) ω + coeff_in_W_of_sum_mem _ (even_embedding l) ω) hx.Z_equiv equiv_const_map (independence_add_left subring_e)]
  refine finsum_congr_probabilistic_independence_bounds fun l _ => hx.G_le_W _ _ ?_
  exact pair_independent (well_behaved_via_embedding (linear_le_two_pow p j) ⟨![odd_embedding l, even_embedding l], by simp [Function.Injective, Fin.forall_fin_two,
    ne_character_orthogonality_independence_2, (ne_character_orthogonality_independence_2 l l).symm]⟩) (zero_ne_one' (Fin 2))

end entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
