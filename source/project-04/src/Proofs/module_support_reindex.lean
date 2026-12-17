module

public import Proofs.zmod_coeff_map

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace scaled_grid_lattice

theorem inverse_scaling_identity (g : transfer_structure_congruence p j) (i : ℕ) :
    loc_rename (sq_2 _ even_embedding g)⁻¹ (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) = coeff_in_W_of_sum_mem (p ^ (j + 1)) (even_embedding i) := by
  rw [← map_inv, renaming_hom_commutes_with_eval even_embedding prime_pow_ge_two, ← eval_single_basis]
  exact congrArg _ (g.1.symm_apply_apply _)

theorem module_property_holds (g : transfer_structure_congruence p j) (i : ℕ) : uniform_random_variable (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) := nonzero_a_gives_independent (eval_coeff_nonzero g i)

theorem membership_implies_support {g : transfer_structure_congruence p j} {i : ℕ} {y : W.M.F} (hy : stabilizer_of_fixed_point (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) y) : (mk_pair_via_embedding even_embedding g i).is_pull_family y :=
  hy.on (le_of_eq (truncation_is_of g i).symm)

theorem image_membership_iff_index {q i : ℕ} {s : Finset ℕ} : norm_map_2 q (even_embedding i) ∈ s.image (fun l => norm_map_2 q (even_embedding l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => norm_map_2 q (even_embedding l)) fun _ _ e => even_embedding.injective (congrArg Prod.snd e)

theorem range_membership_iff_lt {q n i : ℕ} : norm_map_2 q (even_embedding i) ∈ variable_set_upto_n q even_embedding n ↔ i < n := image_membership_iff_index.trans Finset.mem_range

theorem support_in_range_set {g : transfer_structure_congruence p j} {i n : ℕ} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g n) (hi : i < n) {y : W.M.F}
    (hy : (mk_pair_via_embedding even_embedding g i).is_pull_family y) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (j + 1)) even_embedding n) y := by
  have := (renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.mono hy (Finset.singleton_subset_iff.2 (range_membership_iff_lt.2 hi))).renaming (renaming_hom_respects_renaming even_embedding prime_pow_ge_two hg)
  rwa [mk_pair_via_embedding, smul_inv_smul] at this

theorem reindex_depends_on (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (main_implication_from_degree I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ h => funext fun n => h n n.2

variable [W.IsDense]

theorem frame_element_satisfies_relation {g : transfer_structure_congruence p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i) {y : W.M.F}
    (hy : stabilizer_of_fixed_point (fun ω α => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g (ι α)) ω) y) : (mk_pair_via_embedding even_embedding g i).exists_nonvanishing_homogeneous W y := by
  have dep : DependsOn (loc_rename (sq_2 _ even_embedding g)⁻¹ fun ω α => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => norm_map_2 (p ^ (j + 1)) (even_embedding l) : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (inverse_scaling_identity g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [coeff_in_W_of_sum_mem, coeff_in_W_of_sum_mem, e _ (Finset.mem_coe.2 (image_membership_iff_index.2 (by simp)))]
  refine ((hy.smul _).atom_in_empty_support dep).sqrt_2 ?_
  rw [mk_pair_via_embedding, Finset.disjoint_singleton_left, image_membership_iff_index]
  simpa using hι

theorem distinct_index_support_membership {g : transfer_structure_congruence p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : stabilizer_of_fixed_point (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g l)) y) :
    (mk_pair_via_embedding even_embedding g i).exists_nonvanishing_homogeneous W y :=
  frame_element_satisfies_relation (fun _ : Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem support_membership_from_agreement {g : transfer_structure_congruence p j} {i : ℕ} (hg : ∀ l < i, derivation_wronskian_property_transfer g l = single_finsupp_probabilistic_independence_bounds l) {y : W.M.F}
    (hy : stabilizer_of_fixed_point (main_implication_from_degree (variable_set_upto_n (p ^ (j + 1)) even_embedding i)) y) : (mk_pair_via_embedding even_embedding g i).exists_nonvanishing_homogeneous W y := by
  refine frame_element_satisfies_relation (fun l : Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have : Setoid.ker (fun ω (l : Fin i) => coeff_in_W_of_sum_mem (p ^ (j + 1)) (even_embedding l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, lift_to_zmod_p_pow, eval_single_basis] at this
  rw [variables_are_independent even_embedding prime_pow_ge_two i] at this
  exact this

theorem support_membership_disjoint_finset {g : transfer_structure_congruence p j} {i n : ℕ} (hg : eventually_stabilizing_equiv.stabilized_up_to_n g n) (hi : i < n) {I : Finset pair_index_type_entropy_decomposition_determinant}
    (hI : Disjoint (variable_set_upto_n (p ^ (j + 1)) even_embedding n) I) {y : W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) : (mk_pair_via_embedding even_embedding g i).exists_nonvanishing_homogeneous W y := by
  have fix : (sq_2 _ even_embedding g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (renaming_hom_respects_renaming even_embedding prime_pow_ge_two hg) hI.symm).symm
  rw [partition_block.exists_nonvanishing_homogeneous, mk_pair_via_embedding, fix]
  exact hy.sqrt_2 (hI.mono_left (Finset.singleton_subset_iff.2 (range_membership_iff_lt.2 hi)))

theorem inner_prod_shift_orthogonal {B : partition_block} {x y u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : B.is_pull_family x) (hy : B.exists_nonvanishing_homogeneous W y) (hu : B.exists_nonvanishing_homogeneous W u) :
    inner_product_form (x ⊞₂ y) u = inner_product_form y u := by
  have cone : cone_structure_probabilistic_independence_bounds (Set.range fun c : ℝ≥0 => c • x) :=
    ⟨⟨0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (midpoint_smul_add a b x).symm⟩⟩
  have := pythagorean_convex_set (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (ball_nonempty_closed B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1

theorem exists_bounded_finite_set (g : transfer_structure_congruence p j) (s : Finset ℕ) {x : ℕ → W.M.F} (hx : ∀ l, is_nonpositive_on_special_set (x l) ∧ stabilizer_of_fixed_point (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := exists_convex_set_containing_family (indep_pi_family_iff.1 (independent_family_from_embedding_probabilistic_independence_bounds_2 g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l : s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩

theorem finite_sum_decomposition_scaled_grid_lattice_2 (g : transfer_structure_congruence p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, is_nonpositive_on_special_set (x l) ∧ stabilizer_of_fixed_point (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g l)) (x l)) : box_finset_sum s x = x i ⊞₂ box_finset_sum (s.erase i) x := by
  obtain ⟨𝒦, h, h'⟩ := exists_bounded_finite_set g s hx
  rw [← finset_barycenter_insert h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]

omit [W.IsDense] in
theorem finsum_congr_probabilistic_independence_bounds {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) : box_finset_sum s x = box_finset_sum s y := by
  rw [box_finset_sum, box_finset_sum, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]

theorem exists_disjoint_index_set {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {φ : witt_vector_height_bounds p}
    (hφ : is_nonzero_vanishing_eventually p φ) {n : ℕ} (hn : vanishes_on_basis_below p n φ) :
    ∃ I, Disjoint (variable_set_upto_n (p ^ (j + 1)) even_embedding n) I ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (eventually_vanishing_lift D η l G φ) := by
  obtain ⟨m, hm⟩ := (is_nonzero_vanishing_eventually.filtration_functional_vanishes_on_single hφ).exists
  refine ⟨_, ?_, (functional_is_coefficient_and_supported h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [range_membership_iff_lt, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)

variable {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG

theorem S_G_is : eqv_and_measurable_structure (G.up (j + 1)) := (hG.G_up_n_properties h j.le_succ).1

theorem up_nonzero_nonvanishing {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) :
    is_nonpositive_on_special_set (G.up (j + 1) (lift_to_zmod_p_pow a)) ∧ stabilizer_of_fixed_point (lift_to_zmod_p_pow a) (G.up (j + 1) (lift_to_zmod_p_pow a)) :=
  ⟨(S_G_is h hG).phi_satisfies_property _ (nonzero_a_gives_independent ha), (S_G_is h hG).eqv.holds_operator_norm_indicator_properties (nonzero_a_gives_independent ha)⟩

theorem nonzero_nonvanishing_scaled_grid_lattice_2 {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : is_nonpositive_on_special_set (lift_one_plus G (lift_to_zmod_p_pow a)) ∧ stabilizer_of_fixed_point (lift_to_zmod_p_pow a) (lift_one_plus G (lift_to_zmod_p_pow a)) :=
  ⟨(hG.lifted_G_satisfies_condition h).phi_satisfies_property _ (nonzero_a_gives_independent ha), (hG.lifted_G_satisfies_condition h).eqv.holds_operator_norm_indicator_properties (nonzero_a_gives_independent ha)⟩

theorem nonzero_nonvanishing_scaled_grid_lattice_3 {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : is_nonpositive_on_special_set (computable_function_closure_3 D η l j (lift_to_zmod_p_pow a)) ∧ stabilizer_of_fixed_point (lift_to_zmod_p_pow a) (computable_function_closure_3 D η l j (lift_to_zmod_p_pow a)) :=
  ⟨(hG.D_operator_satisfies_condition h).phi_satisfies_property _ (nonzero_a_gives_independent ha), (hG.D_operator_satisfies_condition h).eqv.holds_operator_norm_indicator_properties (nonzero_a_gives_independent ha)⟩

theorem G_up_norm_squared {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : norm_from_origin (G.up (j + 1) (lift_to_zmod_p_pow a)) ^ 2 = j * eval_option_pl_u η :=
  hG.rep_norm_squared h ((nonzero_a_gives_independent ha).comp (lift_map_is_injective j.le_succ))

theorem support_membership_of_erased_sum (g : transfer_structure_congruence p j) (i : ℕ) (s : Finset ℕ) : (mk_pair_via_embedding even_embedding g i).exists_nonvanishing_homogeneous W (mf_from_group_finset G g (s.erase i)) :=
  (mk_pair_via_embedding even_embedding g i).membership_set_is_closed_and_compact.1.box_finset_sum fun k hk =>
    distinct_index_support_membership (Finset.ne_of_mem_erase hk) (up_nonzero_nonvanishing h hG (eval_coeff_nonzero g k)).2

theorem eventual_decomposition_of_G_n (g : transfer_structure_congruence p j) (i : ℕ) : ∀ᶠ n in atTop,
    mf_truncation G n = G.up (j + 1) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ mf_from_group_finset G g ((Finset.range n).erase i) := by
  filter_upwards [eventually_G_d_matches h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact finite_sum_decomposition_scaled_grid_lattice_2 g (Finset.mem_range.2 hi) fun k => up_nonzero_nonvanishing h hG (eval_coeff_nonzero g k)

theorem eventual_span_decomposition (g : transfer_structure_congruence p j) (i : ℕ) : ∀ᶠ n in atTop, choose_good_lift G (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g i)}) n =
    lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) ⊞₂ mf_from_group_finset G g ((Finset.range n).erase i) := by
  filter_upwards [eventually_stabilizing_equiv.stabilized_up_to_eventually g, eventually_gt_atTop i] with n hn hi
  rw [equals_probabilistic_independence_bounds_2 h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, selective_lift,
    finite_sum_decomposition_scaled_grid_lattice_2 g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), mf_from_group_finset]
  · exact congrArg _ (finsum_congr_probabilistic_independence_bounds fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [nonzero_nonvanishing_scaled_grid_lattice_2 h hG (eval_coeff_nonzero g k), up_nonzero_nonvanishing h hG (eval_coeff_nonzero g k)]

theorem eventual_pairing_equality {g : transfer_structure_congruence p j} {i : ℕ} {u : W.M.F} (hu : (mk_pair_via_embedding even_embedding g i).exists_nonvanishing_homogeneous W u) : ∀ᶠ n in atTop,
    inner_product_form (choose_good_lift G (Submodule.span (ZMod p) {reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g i)}) n) u = inner_product_form (mf_truncation G n) u ∧
    inner_product_form (mf_from_group_finset G g ((Finset.range n).erase i)) u = inner_product_form (mf_truncation G n) u := by
  filter_upwards [eventual_decomposition_of_G_n h hG g i, eventual_span_decomposition h hG g i] with n hV hz
  have hf := nonzero_nonvanishing_scaled_grid_lattice_2 h hG (eval_coeff_nonzero g i)
  have hG' := up_nonzero_nonvanishing h hG (eval_coeff_nonzero g i)
  rw [hV, hz, inner_prod_shift_orthogonal hf.1 (membership_implies_support hf.2) (support_membership_of_erased_sum h hG g i _) hu,
    inner_prod_shift_orthogonal hG'.1 (membership_implies_support hG'.2) (support_membership_of_erased_sum h hG g i _) hu]
  exact ⟨rfl, rfl⟩

theorem eventually_inner_eq_j_eta_for_equiv_x {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) {x : reduction_structure_residue_map_module_structure W (j + 1)} (hx : Eqv x) (hle : Le x (kernel_quotient_path_construction W))
    (hip : ∀ L, uniform_random_variable L → inner_product_form (x L) (G.up (j + 1) L) = j * eval_option_pl_u η) : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) (x (lift_to_zmod_p_pow a)) = j * eval_option_pl_u η := by
  obtain ⟨g, rfl⟩ := exists_endo_eval_zero_eq ha
  filter_upwards [single_index_box_relation h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    eventually_norm_of h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem eventually_inner_eq_j_eta_for_special_element {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) (lift_one_plus G (lift_to_zmod_p_pow a)) = j * eval_option_pl_u η :=
  eventually_inner_eq_j_eta_for_equiv_x h hG ha (hG.lifted_G_satisfies_condition h).eqv (hG.lifted_G_le_W h) fun _ hL => (hG.lifted_G_and_up_inner_products h hL).1

theorem eventually_inner_eq_j_eta_for_W_element {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) (kernel_quotient_path_construction W (lift_to_zmod_p_pow a)) = j * eval_option_pl_u η :=
  eventually_inner_eq_j_eta_for_equiv_x h hG ha gaussian_measure_finite_type_equivalence le_const_map (hG.G_up_n_properties h j.le_succ).2.2.2.2.1

theorem eventually_inner_eq_j_eta_for_up_element {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : ∀ᶠ n in atTop, inner_product_form (mf_truncation G n) (G.up (j + 1) (lift_to_zmod_p_pow a)) = j * eval_option_pl_u η :=
  (finsupp_support_eventually_bounded_scaled_grid_lattice_2 a).mono fun n hn => by rw [← bot_eq_x h hG, single_vector_formula h hG bot_le ha hn]

theorem inner_product_self_eq_n_times_j_eta (n : ℕ) : inner_product_form (mf_truncation G n) (mf_truncation G n) = n * (j * eval_option_pl_u η) := by
  rw [← bot_eq_x h hG, (pair_formula_and_meet_join h hG bot_le bot_le).1]
  simp

theorem evaluation_of_single_construction {term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)} {n : ℕ} (hB : term_index_type ≤ transitive_property_def p n) :
    inner_product_form (mf_truncation G n) (choose_good_lift G term_index_type n) = n * (j * eval_option_pl_u η) := by
  rw [← bot_eq_x h hG, (pair_formula_and_meet_join h hG bot_le hB).1]
  simp

theorem squared_norm_span_one_eq_n_j_eta_plus_log_p {d : finsupp_zmod_p p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ transitive_property_def p n) :
    norm_from_origin (choose_good_lift G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * eval_option_pl_u η) + Real.log p := by
  rw [← dist_self_eq_norm_sq, (pair_formula_and_meet_join h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp

theorem measurable_or_integrable_span_one_projection (d : finsupp_zmod_p p) : good_sequence_properties (mf_truncation G) (choose_good_lift G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (span_singleton_eventually_le_filtration d).exists
  weight_function_monomial_basis_property h hG hn

end scaled_grid_lattice

end entropy_decomposition_determinant.probabilistic_independence_bounds
