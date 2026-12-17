module

public import Proofs.ultraproduct_approximation
public import Proofs.step_norm_seminorm
import Proofs.cell_decomposition_lp_embedding
import Proofs.submodule_seminorm_lattice
import Proofs.submodule_rank_reindex
import Proofs.row_update_invariants
import Proofs.antisymmetric_measure

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift

open normed_smul_metric_space finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def is_join_element (a b : M.F) (e : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop :=
  e * e = e ∧ ∀ U, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level a b U → U.sub_map_by_endomorphism e ≤ U

def step_idempotent_structure (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, is_join_element a b e → S.sub_map_by_endomorphism e ≤ S

theorem bottom_satisfies_property_submodule_projection_idempotent : step_idempotent_structure a b (⊥ : M.Sub ι) := fun e _ => by rw [submodule_map_bot_is_bot]

theorem step_idempotent_structure.height_sup_le_bounded_arithmetic_instances_3 {S T : M.Sub ι} (hS : step_idempotent_structure a b S) (hT : step_idempotent_structure a b T) : step_idempotent_structure a b (S ⊔ T) :=
  fun e he => by rw [submodule_map_preserves_sup]; exact sup_le_sup (hS e he) (hT e he)

theorem map_submodule (v : ι → K) {U : M.Sub Unit} (hU : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level a b U) : step_idempotent_structure a b (U.vec_single_of_vanishing v) :=
  fun e he => by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing, Sub.sub_map_commutativity]; exact sub_map_mono _ (he.2 U hU)

theorem step_factorization (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b) (t : ℝ) :
    ∃ e, is_join_element a b e ∧ sub_map_by_endomorphism e ⊤ = a.step t := by
  obtain ⟨e, he, hA, hB⟩ := compl_pair_gives_idempotent (h.neg_relation_step_sup_compl t)
  refine ⟨e, ⟨he, fun U hU => ?_⟩, hA⟩
  set B' := ⨆ s ∈ Set.Ioi (-t), b.step s
  have h_support_bounded : ∀ w : Unit → M.W, (fun i => e.1 (w i)) ∈ (a.step t).1 :=
    fun w => hA ▸ ⟨w, trivial, rfl⟩
  have one_minus_e_in_b : ∀ w : Unit → M.W, (fun i => (1 - e).1 (w i)) ∈ B'.1 := fun w => hB ▸ ⟨w, trivial, rfl⟩
  have kill : ∀ w : Unit → M.W, w ∈ B'.1 → (fun i => e.1 (w i)) = 0 := fun w hw =>
      funext fun i => by
    simpa [show (1 - e).1 = 1 - e.1 from rfl] using (top_seminorm_idempotent_mem_iff
      (IsIdempotentElem.one_sub (show IsIdempotentElem e from he))).1 (hB ▸ hw) i
  have bound : ∀ r < t, a.measure_m_equals_opaque_constant {r} = 0 → theta_log_map (U ⊔ U.sub_map_by_endomorphism e) ≤ theta_log_map U +
      (theta_log_map (a.step r) - theta_log_map (a.step t)) := by
    intro r hr hr0
    have monic_root_height_bound : a.step t ≤ a.step r := a.anti hr.le
    have h_bounded_height_3n : b.step (-r) ≤ B' := le_iSup₂_of_le (-r) (neg_lt_neg hr) le_rfl
    have sub : U.sub_map_by_endomorphism e ≤ U ⊔ (a.step r ⊓ B') := by
      rintro _ ⟨u, hu, rfl⟩
      rw [(h.equality_characterization U).1 hU r hr0] at hu
      obtain ⟨u1, hu1, double_submodule_via_product, hu2, rfl⟩ := Submodule.mem_sup.1 hu
      have matrix_left_inverse := congrFun (kill double_submodule_via_product (h_bounded_height_3n hu2.2))
      have e1 : (fun i => e.1 ((u1 + double_submodule_via_product) i)) = u1 - (u1 - fun i => e.1 (u1 i)) := funext fun i => by
        have := matrix_left_inverse i; simp only [Pi.add_apply, map_add, Pi.sub_apply, Pi.zero_apply] at this ⊢
        rw [this]; abel
      show (fun i => e.1 ((u1 + double_submodule_via_product) i)) ∈ (U ⊔ a.step r ⊓ B').1
      rw [e1]
      exact Submodule.sub_mem_sup hu1.1
        ⟨Submodule.sub_mem _ hu1.2 (monic_root_height_bound (h_support_bounded u1)), by convert one_minus_e_in_b u1 using 1⟩
    have hs : a.step t ⊔ a.step r ⊓ B' = a.step r := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ monic_root_height_bound, (h.neg_relation_step_sup_compl t).sup_eq_top, top_inf_eq]
    have m := rank_modular_law_matroid_filtration_valuation (a.step t) (a.step r ⊓ B')
    rw [← inf_assoc, inf_eq_left.2 monic_root_height_bound, (h.neg_relation_step_sup_compl t).inf_eq_bot, rank_bot_zero, hs] at m
    linarith [rank_sup_le_sum U (a.step r ⊓ B'), val_strictMono_x.monotone (sup_le le_sup_left sub)]
  have normalize_coupling : ∃ᶠ r in 𝓝[<] t, a.measure_m_equals_opaque_constant {r} = 0 := Filter.frequently_iff.2 fun hV => by
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hV
    obtain ⟨r, hr, hlr, monic_root_height_bound⟩ :=
      (MeasureTheory.Measure.dense_of_ae (step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.atom_measure_vanishes_almost_everywhere a)).exists_between hl
    exact ⟨r, hsub ⟨hlr, monic_root_height_bound⟩, hr⟩
  suffices hle : theta_log_map (U ⊔ U.sub_map_by_endomorphism e) ≤ theta_log_map U from
    le_sup_right.trans (rank_antisymm_matroid_filtration_valuation_3 le_sup_left hle).symm.le
  by_contra! hlt
  have ev := ((step_function_structure_entropy_decomposition_determinant.step_val_left_continuous_dual_step_coupling_integrals a t).sub_const (val (a.step t))).eventually
    (Iio_mem_nhds (show _ < theta_log_map (U ⊔ U.sub_map_by_endomorphism e) - theta_log_map U by rw [sub_self]; exact sub_pos.2 hlt))
  obtain ⟨r, hr0, lead_neq_r, hr⟩ := (normalize_coupling.and_eventually (ev.and self_mem_nhdsWithin)).exists
  simp only [val_unfold] at lead_neq_r
  linarith [bound r hr hr0]

theorem idempotent_comorphism_inter_distributes {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (he : e * e = e)
    (image : sub_map_by_endomorphism e ⊤ = c') {S T : M.Sub ι} (hS : S.sub_map_by_endomorphism e ≤ S) (hT : T.sub_map_by_endomorphism e ≤ T) :
    interval_submodule_map h ι S ⊓ interval_submodule_map h ι T = interval_submodule_map h ι (S ⊓ T) := by
  have hE : (⊤ : M.Sub ι).sub_map_by_endomorphism e = c'.pow ι := by rw [← pow_top_eq_top_submodule_rank_relation_3, Sub.sub_pow_commutativity, image]
  have fix : ∀ x : ι → M.W, x ∈ (c'.pow ι).1 → (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((top_seminorm_idempotent_mem_iff he).1 (hE ▸ hx))
  have adjoin_containment_independence_valuation : ∀ x : ι → M.W, (fun i => e.1 (x i)) ∈ (c'.pow ι).1 := fun x => hE ▸ ⟨x, trivial, rfl⟩
  have part : ∀ X : M.Sub ι, X.sub_map_by_endomorphism e ≤ X → ∀ z : ι → M.W, z ∈ (X ⊓ c.pow ι ⊔ c'.pow ι).1 →
      (z - fun i => e.1 (z i)) ∈ (X ⊓ c.pow ι).1 := by
    intro X hX z hz
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have quadratic_form_bound_by_rank : ((s + b) - fun i => e.1 ((s + b) i)) = s - fun i => e.1 (s i) := funext fun i => by
      have hi := congrFun (fix b hb) i
      simp only [Pi.add_apply, Pi.sub_apply, map_add] at hi ⊢; rw [hi]; abel
    rw [quadratic_form_bound_by_rank]
    exact Submodule.sub_mem _ hs ⟨hX ⟨s, hs.1, rfl⟩, sub_pow_mono h (adjoin_containment_independence_valuation s)⟩
  have norm : ∀ X : M.Sub ι, interval_submodule_map h ι X = interval_submodule_map h ι (X ⊓ c.pow ι ⊔ c'.pow ι) := fun X =>
    le_antisymm ((map_le_iff_matroid_filtration_valuation h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))
      ((map_le_iff_matroid_filtration_valuation h).2 inf_le_left)
  refine le_antisymm ?_ (le_inf ((interval_submodule_map h ι).monotone inf_le_left)
      ((interval_submodule_map h ι).monotone inf_le_right))
  rw [norm S, norm T, ← map_preserves_meet_matroid_filtration_valuation h le_sup_right, map_le_iff_matroid_filtration_valuation]
  intro z hz
  have h1 := part S hS z hz.1.1
  rw [← sub_add_cancel z fun i => e.1 (z i)]
  exact Submodule.add_mem_sup ⟨⟨h1.1, (part T hT z hz.1.2).1⟩, h1.2⟩ (adjoin_containment_independence_valuation z)

theorem comorphism_inter_preserved (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b) (C : M.filtration_x)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : step_idempotent_structure a b S) (hT : step_idempotent_structure a b T) : theta_log_map (C.chain_order_hom ι S ⊓ C.chain_order_hom ι T) =
        theta_log_map (S ⊓ T) := by
  have span_power : ∀ j : Fin C.n, interval_submodule_map (C.triangle_inequality_gsm j) ι S ⊓ interval_submodule_map (C.triangle_inequality_gsm j) ι T =
      interval_submodule_map (C.triangle_inequality_gsm j) ι (S ⊓ T) := fun j => by
    rcases hC j.succ with e | e | ⟨t, e⟩
    · exact idempotent_comorphism_inter_distributes _ (mul_one 1) (by rw [Sub.sub_map_by_endomorphism_one, e]) (Sub.sub_map_by_endomorphism_one S).le
        (Sub.sub_map_by_endomorphism_one T).le
    · exact idempotent_comorphism_inter_distributes _ (mul_zero 0) (by rw [Sub.sub_map_by_endomorphism_zero, e])
        ((Sub.sub_map_by_endomorphism_zero S).trans_le bot_le) ((Sub.sub_map_by_endomorphism_zero T).trans_le bot_le)
    · obtain ⟨f, hf, im⟩ := step_factorization h t
      exact idempotent_comorphism_inter_distributes _ hf.1 (im.trans e.symm) (hS f hf) (hT f hf)
  have := C.comorphism_inter_preserved (S ⊓ T) (S ⊓ T)
  simp only [inf_idem] at this
  rw [C.comorphism_inter_preserved, Finset.sum_congr rfl fun j _ => by rw [span_power j], ← this]
  exact C.map_gen_x.length_preserved_by_graded ι (S ⊓ T)

theorem exists_preserving_sup_extension (a : M.F) :
    ∃ (N : finite_strict_complete_distance.{0} K) (d : chain_transfer_class M N) (a' : N.F), asymptotic_cone_structure d a a' ∧
    ∀ b, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), step_idempotent_structure a b S → step_idempotent_structure a b T →
      d.to_onnf_abbrev ι (S ⊔ T) = d.to_onnf_abbrev ι S ⊔ d.to_onnf_abbrev ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, to_onnf_abbrev, -⟩ := group_action_approximation_existence M a
      (group_action_on_matroid.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', to_onnf_abbrev, fun b h ι _ S T hS hT => ?_⟩
  rw [U.product_module_hom_apply, U.product_module_hom_apply, U.product_module_hom_apply, ← U.ultraproduct_map_preserves_sup]
  congr 1; funext i
  show (C i).chain_order_hom ι (S ⊔ T) = (C i).chain_order_hom ι S ⊔ (C i).chain_order_hom ι T
  have l := fun X => (C i).map_gen_x.length_preserved_by_graded ι X
  refine (rank_antisymm_matroid_filtration_valuation_3 (sup_le ((C i).chain_order_hom ι |>.mono le_sup_left)
    ((C i).chain_order_hom ι |>.mono le_sup_right)) ?_).symm
  have := rank_modular_law_matroid_filtration_valuation ((C i).chain_order_hom ι S) ((C i).chain_order_hom ι T); have := rank_modular_law_matroid_filtration_valuation S T
  have := l (S ⊔ T); have := l S; have := l T; have := comorphism_inter_preserved h (C i) (hC i) hS hT
  change theta_log_map ((C i).chain_order_hom ι (S ⊔ T)) ≤ _
  simp only [filtration_x.map_gen_x] at *
  linarith

theorem map_invariant_submodule_projection_idempotent {v : ι → K} (boolean_component_weight : v ≠ 0) (U : M.Sub Unit) : theta_log_map (M := M) (U.vec_single_of_vanishing v) = theta_log_map U := by
  refine rank_map_of_ker_trivial (bot_unique fun x hx => ?_) U
  obtain ⟨i, hi⟩ := Function.ne_iff.1 boolean_component_weight
  have h := congrFun (show multiplicative_action_instance M.W _ x = 0 from hx) i
  simp [mulVec_apply_x] at h; show x = 0; funext u; exact h.resolve_left hi

theorem comorphism_map_commute (d : chain_transfer_class M N) (v : ι → K) (U : M.Sub Unit) : d.to_onnf_abbrev ι (U.vec_single_of_vanishing v) =
    (d.to_onnf_abbrev Unit U).vec_single_of_vanishing v := by
  by_cases boolean_component_weight : v = 0
  · have h0 : ∀ {P : finite_strict_complete_distance.{0} K} (W : P.Sub Unit), W.vec_single_of_vanishing v = ⊥ := fun W => bot_unique fun x hx => by
      obtain ⟨w, -, rfl⟩ := mem_smul_map_unit.1 hx; show _ = 0; funext i; simp [boolean_component_weight]
    rw [h0, h0, d.determinant_bot_eq_bot]
  exact (rank_antisymm_matroid_filtration_valuation_3 (d.map_le _ U)
      ((le_of_eq (by rw [← vec_single_of_vanishing, ← vec_single_of_vanishing, map_invariant_submodule_projection_idempotent boolean_component_weight, d.length_preserved_by_graded, d.length_preserved_by_graded, map_invariant_submodule_projection_idempotent boolean_component_weight])))).symm

section Sum

variable {d : chain_transfer_class M N}
  (sup : ∀ S T : M.Sub ι, step_idempotent_structure a b S → step_idempotent_structure a b T → d.to_onnf_abbrev ι (S ⊔ T) = d.to_onnf_abbrev ι S ⊔ d.to_onnf_abbrev ι T)

include sup

theorem sup_map_and_comorphism {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit}
    (hU : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level a b (U i)) :
    step_idempotent_structure a b (⨆ i, (U i).vec_single_of_vanishing (v i) : M.Sub ι) ∧
      d.to_onnf_abbrev ι (⨆ i, (U i).vec_single_of_vanishing (v i)) = ⨆ i, ((d.to_onnf_abbrev Unit (U i)).vec_single_of_vanishing (v i) : N.Sub ι) := by
  classical
  have key : ∀ s : Finset κ, step_idempotent_structure a b (s.sup fun i => (U i).vec_single_of_vanishing (v i)) ∧
      d.to_onnf_abbrev ι (s.sup fun i => (U i).vec_single_of_vanishing (v i)) = s.sup fun i =>
          ((d.to_onnf_abbrev Unit (U i)).vec_single_of_vanishing (v i) : N.Sub ι) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨bottom_satisfies_property_submodule_projection_idempotent, d.determinant_bot_eq_bot⟩
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact ⟨(map_submodule _ (hU j)).height_sup_le_bounded_arithmetic_instances_3 ih.1, by rw [sup _ _ (map_submodule _ (hU j)) ih.1, ih.2, comorphism_map_commute]⟩
  simpa only [← Finset.sup_univ_eq_iSup] using key Finset.univ

end Sum

section fast_growing_structure

variable {d : chain_transfer_class M N} {a' : N.F} (to_onnf_abbrev : asymptotic_cone_structure d a a') (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b)

include to_onnf_abbrev h

theorem comorphism_sends_b_to_a_prime : d.to_module_map b = a' := by
  have h' := d.determinant_preserves_relation h (to_onnf_abbrev.lift_commute_and_matrix_identity (by
    rw [show a ⊞₂ b = 0 from h, inner_zero_right_normed_cone_structure_3, h.pairing_antisymmetry_row_update_invariants (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_point_n h)]; ring))
  exact to_onnf_abbrev.weight_inverse_exists.of_stab (to_onnf_abbrev.transitive_via b) to_onnf_abbrev.weight_inverse_exists.between_self (Eq.trans h'.symm (Eq.symm to_onnf_abbrev.weight_inverse_exists.symm))

theorem comorphism_add_compat {y : M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b y) : d.to_module_map (y ⊞₂ b) = d.to_module_map y ⊞₂ a' := by
  rw [d.equivariant_map_additive (by rw [comorphism_sends_b_to_a_prime to_onnf_abbrev h, to_onnf_abbrev.weight_inverse_exists.pairing_antisymmetry_row_update_invariants (to_onnf_abbrev.transitive_via y), to_onnf_abbrev.invariant_2, h.pairing_antisymmetry_row_update_invariants hy]),
    comorphism_sends_b_to_a_prime to_onnf_abbrev h]

end fast_growing_structure

theorem invariant_under_b_change {a b b' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b) (h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b')
    {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (x i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b' (x i))
    (hy : ∀ k, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (y k) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    theta_log_map (M := M) ((⨆ i, vec_single_of_vanishing (v i) ((x i).step (α i))) ⊔ (⨆ k, vec_single_of_vanishing (v' k) ((y k ⊞₂ b).step (β k)))) =
    theta_log_map (M := M) ((⨆ i, vec_single_of_vanishing (v i) ((x i).step (α i))) ⊔
                   (⨆ k, vec_single_of_vanishing (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', to_onnf_abbrev, sup⟩ := exists_preserving_sup_extension a
  have side : ∀ c, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a c → (∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a c (x i)) → (∀ k, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a c (y k)) →
      theta_log_map (M := M) ((⨆ i, vec_single_of_vanishing (v i) ((x i).step (α i))) ⊔
                     (⨆ k, vec_single_of_vanishing (v' k) ((y k ⊞₂ c).step (β k)))) =
      theta_log_map (M := N) ((⨆ i, vec_single_of_vanishing (v i) ((d.to_module_map (x i)).step (α i))) ⊔
        (⨆ k, vec_single_of_vanishing (v' k) ((d.to_module_map (y k) ⊞₂ a').step (β k)))) := by
    intro c hc hxc hyc
    have hX := sup_map_and_comorphism (sup c hc ρ) v (U := fun i => (x i).step (α i)) fun i => hxc i _
    have hY := sup_map_and_comorphism (sup c hc ρ) v' (U := fun k => (y k ⊞₂ c).step (β k))
      fun k => hc.between_add_closed (hyc k) hc.between_self _
    rw [← d.length_preserved_by_graded, sup c hc ρ _ _ hX.1 hY.1, hX.2, hY.2]
    congr 2; exact iSup_congr fun k => by rw [← comorphism_add_compat to_onnf_abbrev hc (hyc k), chain_transfer_class.step_eval_eq]
  rw [side b h (fun i => (hx i).1) (fun k => (hy k).1), side b' h' (fun i => (hx i).2)
      (fun k => (hy k).2)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift
